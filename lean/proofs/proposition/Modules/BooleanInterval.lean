import ReflectionChains

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def hit (q : List B) (v : W) (m : List Bool) :=
  m.length = q.length ∧
    cs.wordProd ((q.zip m).filterMap (fun p => if p.2 then some p.1 else none)) = v

lemma hit0 (a : B) (q : List B) (v : W) (m : List Bool) :
    cs.hit (a::q) v (false::m) ↔ cs.hit q v m := by simp [hit]

lemma hit1 (a : B) (q : List B) (v : W) (m : List Bool) :
    cs.hit (a::q) v (true::m) ↔ cs.hit q (cs.simple a*v) m := by
  simp only [hit,List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.filterMap_cons]
  simp only [↓reduceIte,wordProd_cons]
  apply and_congr_right
  intro _
  constructor <;> intro h
  · rw [← h, simple_mul_simple_cancel_left]
  · rw [h,simple_mul_simple_cancel_left]

lemma hit_iff (q : List B) (v : W) : (∃ m, cs.hit q v m) ↔ cs.SubP q v := by
  induction q generalizing v with
  | nil => simp [SubP,hit]
  | cons a q ih =>
    rw [cs.sub_cons,← ih,← ih]
    constructor
    · rintro ⟨_|⟨b,m⟩,h⟩
      · simp [hit] at h
      cases b
      · exact .inl ⟨m,(cs.hit0 _ _ _ _).mp h⟩
      · exact .inr ⟨m,(cs.hit1 _ _ _ _).mp h⟩
    · rintro (⟨m,h⟩|⟨m,h⟩)
      · exact ⟨_,(cs.hit0 _ _ _ _).mpr h⟩
      · exact ⟨_,(cs.hit1 _ _ _ _).mpr h⟩

lemma magic (a : B) (q : List B) (v : W) (h : ∃! m, cs.hit (a::q) v m) :
    ((∃! m, cs.hit q v m) ∧ ¬cs.SubP q (cs.simple a*v)) ∨
    ((∃! m, cs.hit q (cs.simple a*v) m) ∧ ¬cs.SubP q v) := by
  obtain ⟨_|⟨b,m⟩,he,hu⟩ := h
  · simp [hit] at he
  rw [← cs.hit_iff,← cs.hit_iff]
  cases b
  · left
    refine ⟨⟨m,(cs.hit0 _ _ _ _).mp he,fun n hn => (List.cons.inj (hu _ ((cs.hit0 _ _ _ _).mpr hn))).2⟩,?_⟩
    rintro ⟨n,hn⟩
    cases hu _ ((cs.hit1 _ _ _ _).mpr hn)
  · right
    refine ⟨⟨m,(cs.hit1 _ _ _ _).mp he,fun n hn => (List.cons.inj (hu _ ((cs.hit1 _ _ _ _).mpr hn))).2⟩,?_⟩
    rintro ⟨n,hn⟩
    cases hu _ ((cs.hit0 _ _ _ _).mpr hn)

end CoxeterSystem

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma downTrans {x y z : W} (h : cs.Fall x y) (g : cs.Fall y z) : cs.Fall x z := by
  induction g with
  | refl => exact h
  | step _ ht hl ih => exact ih.step ht hl

lemma up (i : B) (x v : W) (h : cs.length x < cs.length (cs.simple i*x)) :
    cs.Fall (cs.simple i*x) v ↔ cs.Fall x v ∨ cs.Fall x (cs.simple i*v) := by
  obtain ⟨q,hq,rfl⟩ := cs.exists_isReduced x
  have he : cs.IsReduced (i::q) := by
    rw [IsReduced,wordProd_cons,List.length_cons,←hq.eq]
    have := cs.length_simple_mul (cs.wordProd q) i
    omega
  have hh := cs.sub_iff he v
  rw [wordProd_cons,cs.sub_cons,cs.sub_iff hq,cs.sub_iff hq] at hh
  exact hh.symm

lemma rises (i : B) {w v y : W} (hn : ¬ cs.Fall w (cs.simple i*v))
    (hy : cs.Fall w y) (hv : cs.Fall y v) :
    cs.length y < cs.length (cs.simple i*y) := by
  by_contra h
  have hlt : cs.length (cs.simple i*y) < cs.length y :=
    lt_of_le_of_ne (le_of_not_gt h) (cs.length_simple_mul_ne y i)
  have hu := cs.up i (cs.simple i*y) v (by rw [simple_mul_simple_cancel_left]; exact hlt)
  rw [simple_mul_simple_cancel_left] at hu
  have hu' := cs.up i (cs.simple i*y) (cs.simple i*v) (by rw [simple_mul_simple_cancel_left]; exact hlt)
  rw [simple_mul_simple_cancel_left,simple_mul_simple_cancel_left] at hu'
  exact hn (cs.downTrans hy (hu'.mpr (hu.mp hv).symm))

lemma outside (i : B) {w v y : W} (hn : ¬ cs.Fall w (cs.simple i*v))
    (hy : cs.Fall w y) (hv : cs.Fall y v) :
    ¬ cs.Fall w (cs.simple i*y) := by
  intro hh
  exact hn (cs.downTrans hh (cs.carry i hv (cs.rises i hn hy hv)).2)

/-- The missing reflected lower endpoint forces two disjoint layers. -/
lemma splitUp (i : B) {w v z : W} (hn : ¬ cs.Fall w (cs.simple i*v))
    (hw : cs.length w < cs.length (cs.simple i*w)) (hz : cs.Fall (cs.simple i*w) z) :
    (cs.Fall z v ↔ (cs.Fall w z ∧ cs.Fall z v) ∨
      (cs.Fall w (cs.simple i*z) ∧ cs.Fall (cs.simple i*z) v)) ∧
    (cs.Fall z (cs.simple i*v) ↔ cs.Fall w (cs.simple i*z) ∧ cs.Fall (cs.simple i*z) v) := by
  rcases (cs.up i w z hw).mp hz with h|h
  · have hn' : ¬ cs.Fall z (cs.simple i*v) := fun e => hn (cs.downTrans h e)
    have ht : ¬ (cs.Fall w (cs.simple i*z) ∧ cs.Fall (cs.simple i*z) v) := by
      rintro ⟨ha,hb⟩
      apply cs.outside i hn ha hb
      rwa [simple_mul_simple_cancel_left]
    tauto
  · by_cases hu : cs.length (cs.simple i*z) < cs.length z
    · have he (a : W) := cs.up i (cs.simple i*z) a (by rw [simple_mul_simple_cancel_left]; exact hu)
      simp only [simple_mul_simple_cancel_left] at he
      have ht : ¬cs.Fall (cs.simple i*z) (cs.simple i*v) := fun e => hn (cs.downTrans h e)
      rw [he v,he (cs.simple i*v),simple_mul_simple_cancel_left]
      tauto
    · have ha : cs.length z < cs.length (cs.simple i*z) :=
        lt_of_le_of_ne (le_of_not_gt hu) (cs.length_simple_mul_ne z i).symm
      have he := cs.downTrans h (cs.carry i .refl ha).1
      have hn' : ¬ cs.Fall z (cs.simple i*v) := fun e => hn (cs.downTrans he e)
      have ht : ¬ cs.Fall (cs.simple i*z) v := fun e => hu (by simpa only [simple_mul_simple_cancel_left] using cs.rises i hn h e)
      tauto

end CoxeterSystem

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def Cube (w v : W) := ∃ (n : ℕ) (f : Set (Fin n) → W),
  (∀ z, cs.Fall w z ∧ cs.Fall z v ↔ ∃ a, f a = z) ∧
    ∀ a b, cs.Fall (f b) (f a) ↔ a ⊆ b

lemma tower (i : B) {w v : W} (hn : ¬ cs.Fall w (cs.simple i*v))
    (hw : cs.length w < cs.length (cs.simple i*w))
    (hc : cs.Cube w v) :
    cs.Cube (cs.simple i*w) (cs.simple i*v) ∧ cs.Cube (cs.simple i*w) v := by
  classical
  obtain ⟨n,f,hf,ho⟩ := hc
  have hv (a) := (hf (f a)).mpr ⟨a,rfl⟩
  have order (a b) (z : W) (hz : z = f a ∨ z = cs.simple i * f a) :
      cs.Fall (cs.simple i*f b) z ↔ a ⊆ b := by
    rw [cs.up i (f b) z (cs.rises i hn (hv b).1 (hv b).2)]
    have hno : ¬ cs.Fall (f b) (cs.simple i*f a) :=
      fun e => cs.outside i hn (hv a).1 (hv a).2 (cs.downTrans (hv b).1 e)
    rcases hz with rfl|rfl <;> simp [hno,ho,simple_mul_simple_cancel_left]
  have range1 (z : W) : cs.Fall (cs.simple i*w) z ∧ cs.Fall z (cs.simple i*v) ↔
      ∃ a, cs.simple i * f a = z := by
    constructor
    · rintro ⟨hz,h⟩
      obtain ⟨a,ha⟩ := (hf _).mp ((cs.splitUp i hn hw hz).2.mp h)
      exact ⟨a,by rw [ha,simple_mul_simple_cancel_left]⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(cs.carry i (hv a).1 hw).2,(cs.carry i (hv a).2 (cs.rises i hn (hv a).1 (hv a).2)).2⟩
  refine ⟨⟨n,fun a => cs.simple i * f a,range1,fun a b => order a b _ (.inr rfl)⟩,?_⟩
  let tail (a : Set (Fin (n+1))) : Set (Fin n) := Fin.succ ⁻¹' a
  let g (a : Set (Fin (n+1))) := if 0 ∈ a then cs.simple i*f (tail a) else f (tail a)
  have hex (a : Set (Fin n)) (b : Prop) : ∃ s, tail s = a ∧ (0 ∈ s ↔ b) := by
    refine ⟨{j | Fin.cases b (fun k => k ∈ a) j},?_,?_⟩
    · ext j; simp [tail]
    · simp
  refine ⟨n+1,g,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨hz,h⟩
      rcases (cs.splitUp i hn hw hz).1.mp h with h1|h1
      · obtain ⟨a,rfl⟩ := (hf _).mp h1
        obtain ⟨s,hs,hb⟩ := hex a False
        exact ⟨s,by simp [g,hs,hb]⟩
      · obtain ⟨a,ha⟩ := (hf _).mp h1
        obtain ⟨s,hs,hb⟩ := hex a True
        exact ⟨s,by simp [g,hs,hb,ha,simple_mul_simple_cancel_left]⟩
    · rintro ⟨a,rfl⟩
      unfold g
      split
      · exact ⟨(cs.carry i (hv _).1 hw).2,(cs.carry i (hv _).2 (cs.rises i hn (hv _).1 (hv _).2)).1⟩
      · exact ⟨(cs.carry i (hv _).1 hw).1,(hv _).2⟩
  · intro a b
    have hsub : a ⊆ b ↔ (0 ∈ a → 0 ∈ b) ∧ tail a ⊆ tail b := by
      constructor
      · exact fun h => ⟨fun ha => h ha, fun _ ha => h ha⟩
      · rintro ⟨h0,h1⟩ j
        cases j using Fin.cases with
        | zero => exact h0
        | succ j => exact fun h => h1 (show j ∈ tail a from h)
    rw [hsub]
    unfold g
    have hno : ¬ cs.Fall (f (tail b)) (cs.simple i*f (tail a)) :=
      fun e => cs.outside i hn (hv _).1 (hv _).2 (cs.downTrans (hv _).1 e)
    by_cases hb : 0 ∈ b
    · rw [ite_eq_left hb,order (tail a) (tail b) _ (by split; exact .inr rfl; exact .inl rfl)]
      simp [hb]
    · by_cases ha : 0 ∈ a <;> simp [ha,hb,hno,ho]

end CoxeterSystem

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma magicCube {q : List B} (hq : cs.IsReduced q) (v : W)
    (hm : ∃! m, cs.hit q v m) : cs.Cube (cs.wordProd q) v := by
  induction q generalizing v with
  | nil =>
    have hv := (cs.hit_iff [] v).mp hm.exists
    have he : cs.wordProd [] = v := by simpa [SubP] using hv
    subst v
    refine ⟨0,fun _ => cs.wordProd [],?_,?_⟩
    · intro z
      constructor
      · rintro ⟨hz,_⟩
        exact ⟨∅,by simpa [SubP] using (cs.sub_iff hq _).mpr hz⟩
      · rintro ⟨_,rfl⟩
        exact ⟨.refl,.refl⟩
    · exact fun _ _ => ⟨fun _ j _ => Fin.elim0 j,fun _ => .refl⟩
  | cons i q ih =>
    have ht : cs.IsReduced q := hq.drop 1
    have he := hq.eq
    rw [cs.wordProd_cons,List.length_cons,← ht.eq] at he
    have hw : cs.length (cs.wordProd q) < cs.length (cs.simple i * cs.wordProd q) := by omega
    rw [cs.wordProd_cons]
    rcases cs.magic i q v hm with ⟨h,hn⟩|⟨h,hn⟩
    · exact (cs.tower i (fun e => hn ((cs.sub_iff ht _).mpr e)) hw (ih ht _ h)).2
    · have hh := (cs.tower i (v := cs.simple i*v) (by
        rw [simple_mul_simple_cancel_left,← cs.sub_iff ht]; exact hn) hw (ih ht _ h)).1
      rwa [simple_mul_simple_cancel_left] at hh

def below (v w : W) := ∃ q, cs.IsReduced q ∧ cs.wordProd q = w ∧ ∃ m, cs.hit q v m

lemma below_iff (v w : W) : cs.below v w ↔ cs.Fall w v := by
  constructor
  · rintro ⟨q,hq,rfl,hm⟩
    exact (cs.sub_iff hq v).mp ((cs.hit_iff _ _).mp hm)
  · intro h
    obtain ⟨q,hq,rfl⟩ := cs.exists_isReduced w
    exact ⟨q,hq,rfl,(cs.hit_iff _ _).mpr ((cs.sub_iff hq v).mpr h)⟩

theorem magicResult (v w : W) (_h : cs.below v w)
    (hm : ∃ q, cs.IsReduced q ∧ cs.wordProd q = w ∧ ∃! m, cs.hit q v m) :
    ∃ n : ℕ, ∃ f : {u : W // cs.below v u ∧ cs.below u w} ≃ Finset (Fin n),
      ∀ x y, cs.below x.val y.val ↔ f x ⊆ f y := by
  classical
  obtain ⟨q,hq,rfl,h⟩ := hm
  obtain ⟨n,f,hf,ho⟩ := cs.magicCube hq v h
  let I := {u : W // cs.below v u ∧ cs.below u (cs.wordProd q)}
  let F : Set (Fin n) → I := fun a => ⟨f a,by
    rw [below_iff,below_iff,and_comm,hf]
    exact ⟨a,rfl⟩⟩
  have hi : Function.Injective F := by
    intro a b he
    have hh : f a = f b := congrArg Subtype.val he
    exact Set.Subset.antisymm ((ho a b).mp (by rw [hh]; exact .refl))
      ((ho b a).mp (by rw [hh]; exact .refl))
  have hs : Function.Surjective F := by
    rintro ⟨z,hz⟩
    rw [below_iff,below_iff,and_comm,hf] at hz
    obtain ⟨a,rfl⟩ := hz
    exact ⟨a,rfl⟩
  let e := Equiv.ofBijective F ⟨hi,hs⟩
  refine ⟨n,e.symm.trans Fintype.finsetEquivSet.symm,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  rw [below_iff]
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  change cs.Fall (f b) (f a) ↔ _
  rw [ho]
  simp

end CoxeterSystem
