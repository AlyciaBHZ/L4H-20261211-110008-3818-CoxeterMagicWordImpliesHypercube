import Mathlib

/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnathon Kyle Armstrong
-/
-- Adapted from mathlib4 PR 46496 f0c3a774cd5a6f8de4bcf547d449b1959a1b85f6.
-- Use pinned Mathlib and expose parity lemmas.
namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

section ParityAction

noncomputable def parityStep (cs : CoxeterSystem M W) [DecidableEq W] (i : B) :
    Equiv.Perm (W × Bool) where
  toFun p := (cs.simple i * p.1 * cs.simple i, if p.1 = cs.simple i then !p.2 else p.2)
  invFun p := (cs.simple i * p.1 * cs.simple i, if p.1 = cs.simple i then !p.2 else p.2)
  left_inv p := by
    rcases p with ⟨t, b⟩
    have hconj : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
      calc cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i
          = (cs.simple i * cs.simple i) * t * (cs.simple i * cs.simple i) := by group
        _ = t := by simp [cs.simple_mul_simple_self]
    have hiff : cs.simple i * t * cs.simple i = cs.simple i ↔ t = cs.simple i := by
      constructor
      · intro h
        calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := hconj.symm
          _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
          _ = cs.simple i := by simp [cs.simple_mul_simple_self]
      · intro h
        subst h
        simp [cs.simple_mul_simple_self]
    ext <;> simp [hconj, hiff]
    split_ifs <;> simp
  right_inv p := by
    rcases p with ⟨t, b⟩
    have hconj : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
      calc cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i
          = (cs.simple i * cs.simple i) * t * (cs.simple i * cs.simple i) := by group
        _ = t := by simp [cs.simple_mul_simple_self]
    have hiff : cs.simple i * t * cs.simple i = cs.simple i ↔ t = cs.simple i := by
      constructor
      · intro h
        calc t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := hconj.symm
          _ = cs.simple i * cs.simple i * cs.simple i := by rw [h]
          _ = cs.simple i := by simp [cs.simple_mul_simple_self]
      · intro h
        subst h
        simp [cs.simple_mul_simple_self]
    ext <;> simp [hconj, hiff]
    split_ifs <;> simp

noncomputable def parityWord (cs : CoxeterSystem M W) [DecidableEq W] (ω : List B) :
    Equiv.Perm (W × Bool) :=
  (ω.map (parityStep cs)).prod

lemma parityWord_cons (cs : CoxeterSystem M W) [DecidableEq W] (i : B) (ω : List B) :
    parityWord cs (i :: ω) = parityStep cs i * parityWord cs ω := by
  simp [parityWord]

lemma parityWord_fst (cs : CoxeterSystem M W) [DecidableEq W]
    (ω : List B) (t : W) (b : Bool) :
    (parityWord cs ω (t, b)).1 = cs.wordProd ω * t * (cs.wordProd ω)⁻¹ := by
  induction ω with
  | nil => simp [parityWord]
  | cons i ω ih =>
    rw [parityWord_cons, Equiv.Perm.mul_apply, cs.wordProd_cons]
    simp only [parityStep, Equiv.coe_fn_mk, ih]
    rw [mul_inv_rev, cs.inv_simple]
    group

lemma parityWord_snd (cs : CoxeterSystem M W) [DecidableEq W]
    (ω : List B) (t : W) (b : Bool) :
    (parityWord cs ω (t, b)).2 =
      xor (decide (Odd ((cs.rightInvSeq ω).count t))) b := by
  induction ω with
  | nil => simp [parityWord, CoxeterSystem.rightInvSeq]
  | cons i ω ih =>
    rw [parityWord_cons, Equiv.Perm.mul_apply]
    simp only [parityStep, Equiv.coe_fn_mk, parityWord_fst, ih, CoxeterSystem.rightInvSeq]
    have hEq :
        (cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i) ↔
          (t = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω) := by
      constructor
      · intro h
        calc t = (cs.wordProd ω)⁻¹ * (cs.wordProd ω * t * (cs.wordProd ω)⁻¹) * cs.wordProd ω := by
              group
          _ = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω := by rw [h]
      · intro h
        rw [h]
        group
    by_cases ht : t = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω
    · have ht' : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i := hEq.mpr ht
      simp only [ht', ite_true]
      subst ht
      by_cases hodd : Odd ((cs.rightInvSeq ω).count
          ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω))
      · have heven : Even ((cs.rightInvSeq ω).count
            ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω) + 1) := by
          simpa [Nat.even_add_one] using hodd
        simp [hodd, Nat.not_odd_iff_even.mpr heven]
      · have hodd1 : Odd ((cs.rightInvSeq ω).count
            ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω) + 1) := by
          simpa [Nat.odd_add_one] using hodd
        simp [hodd, hodd1]
    · have ht' : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ ≠ cs.simple i := fun h => ht (hEq.mp h)
      simp only [ht', ite_false]
      simp [Ne.symm ht]

lemma alternatingWord_even_succ (i j : B) (k : ℕ) :
    CoxeterSystem.alternatingWord i j (2 * (k + 1)) =
      CoxeterSystem.alternatingWord i j (2 * k) ++ [i, j] := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
  simp [List.concat_eq_append, List.append_assoc]

lemma alternatingWord_even_cons (i j : B) (k : ℕ) :
    CoxeterSystem.alternatingWord i j (2 * (k + 1)) =
      i :: j :: CoxeterSystem.alternatingWord i j (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
  simp [show ¬Even (2 * k + 1) from by rw [Nat.even_iff]; omega,
    show Even (2 * k) from by rw [Nat.even_iff]; omega]

lemma alternatingWord_odd_add_even (i j : B) (m k : ℕ) :
    CoxeterSystem.alternatingWord i j (2 * m + (2 * k + 1)) =
      CoxeterSystem.alternatingWord j i (2 * m) ++
        CoxeterSystem.alternatingWord i j (2 * k + 1) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [show 2 * (m + 1) + (2 * k + 1) = (2 * m + (2 * k + 1)) + 1 + 1 by omega,
        CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    have hodd : ¬Even (2 * m + (2 * k + 1)) := by rw [Nat.even_iff]; omega
    have heven : Even (2 * m + (2 * k + 1) + 1) := by rw [Nat.even_iff]; omega
    simp only [hodd, heven, ite_true, ite_false]
    rw [ih, alternatingWord_even_cons, List.cons_append, List.cons_append]

lemma reverse_alternatingWord_even (i j : B) (k : ℕ) :
    (CoxeterSystem.alternatingWord i j (2 * k)).reverse =
      CoxeterSystem.alternatingWord j i (2 * k) := by
  induction k with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ k ih =>
    rw [alternatingWord_even_succ, List.reverse_append, ih, alternatingWord_even_cons]
    simp

lemma wordProd_alternatingWord_two_mul (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    cs.wordProd (alternatingWord i j (2 * k)) = (cs.simple i * cs.simple j) ^ k := by
  induction k with
  | zero => simp [alternatingWord]
  | succ k ih =>
    rw [alternatingWord_even_succ, cs.wordProd_append, ih,
      cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_nil, mul_one, pow_succ]

lemma parityWord_alternatingWord_two_mul (cs : CoxeterSystem M W) [DecidableEq W]
    (i j : B) (k : ℕ) :
    parityWord cs (alternatingWord i j (2 * k)) =
      (parityStep cs i * parityStep cs j) ^ k := by
  induction k with
  | zero => simp [alternatingWord, parityWord]
  | succ k ih =>
    rw [alternatingWord_even_succ, parityWord, List.map_append, List.prod_append]
    change parityWord cs (alternatingWord i j (2 * k)) *
        (parityStep cs i * (parityStep cs j * 1)) = _
    rw [ih, mul_one, pow_succ]

lemma even_count_of_half_periodic {α : Type*} [DecidableEq α]
    (L : List α) (m : ℕ) (hlen : L.length = 2 * m)
    (hper : ∀ k (hk : k < m), L[k + m]'(by omega) = L[k]'(by omega)) (x : α) :
    Even (L.count x) := by
  have hsplit : L = L.take m ++ L.take m := by
    apply List.ext_getElem
    · simp [hlen]
      omega
    · intro idx h1 h2
      by_cases hlt : idx < m
      · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
      · have hge : m ≤ idx := by omega
        have hk : idx - m < m := by omega
        have htake : (L.take m).length = m := by simp [hlen]; omega
        rw [List.getElem_append_right (by omega)]
        have hidx : idx - (L.take m).length = idx - m := by rw [htake]
        simp only [hidx, List.getElem_take]
        have hidx' : idx - m + m = idx := by omega
        simpa [hidx'] using hper (idx - m) hk
  rw [hsplit, List.count_append, ← two_mul]
  exact ⟨(L.take m).count x, by omega⟩

lemma parityStep_isLiftable (cs : CoxeterSystem M W) [DecidableEq W] :
    CoxeterMatrix.IsLiftable M (parityStep cs) := by
  intro i j
  by_cases hm : M i j = 0
  · simp [hm]
  · rw [← parityWord_alternatingWord_two_mul cs i j (M i j)]
    ext ⟨t, b⟩
    · simp only [parityWord_fst, Equiv.Perm.coe_one, id_eq]
      rw [wordProd_alternatingWord_two_mul, cs.simple_mul_simple_pow, one_mul, inv_one, mul_one]
    · simp only [parityWord_snd, Equiv.Perm.coe_one, id_eq]
      have hcount :
          (cs.rightInvSeq (alternatingWord i j (2 * M i j))).count t =
            (cs.leftInvSeq (alternatingWord j i (2 * M i j))).count t := by
        rw [← reverse_alternatingWord_even j i (M i j), cs.rightInvSeq_reverse, List.count_reverse]
      rw [hcount]
      have heven : Even ((cs.leftInvSeq (alternatingWord j i (2 * M i j))).count t) := by
        refine even_count_of_half_periodic _ (M i j) ?_ ?_ t
        · rw [cs.length_leftInvSeq, length_alternatingWord]
        · intro k hk
          rw [cs.getElem_leftInvSeq_alternatingWord j i (M i j) k (by omega),
              cs.getElem_leftInvSeq_alternatingWord j i (M i j) (k + M i j) (by omega)]
          rw [show 2 * (k + M i j) + 1 = 2 * M i j + (2 * k + 1) by omega,
              alternatingWord_odd_add_even, cs.wordProd_append,
              wordProd_alternatingWord_two_mul, cs.simple_mul_simple_pow', one_mul]
      simp [Nat.not_odd_iff_even.mpr heven]

noncomputable def parityLift (cs : CoxeterSystem M W) [DecidableEq W] :
    W →* Equiv.Perm (W × Bool) :=
  cs.lift ⟨parityStep cs, parityStep_isLiftable cs⟩

lemma parityLift_wordProd (cs : CoxeterSystem M W) [DecidableEq W] (ω : List B) :
    parityLift cs (cs.wordProd ω) = parityWord cs ω := by
  induction ω with
  | nil => simp [parityLift, parityWord]
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, parityWord_cons, ih]
    congr 1
    exact cs.lift_apply_simple (parityStep_isLiftable cs) i

end ParityAction

end CoxeterSystem

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma flip_self [DecidableEq W] {t : W} (ht : cs.IsReflection t) (b : Bool) :
    cs.parityLift t (t,b) = (t,!b) := by
  obtain ⟨w,i,rfl⟩ := ht
  obtain ⟨q,_,rfl⟩ := cs.exists_isReduced w
  let a := cs.wordProd q
  have he (c : Bool) : cs.parityLift (a * cs.simple i * a⁻¹) (cs.parityLift a (cs.simple i,c)) =
      cs.parityLift a (cs.simple i,!c) := by
    rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply (cs.parityLift a)⁻¹ (cs.parityLift a), inv_mul_cancel, Equiv.Perm.one_apply,
      Equiv.Perm.mul_apply,show cs.parityLift (cs.simple i) = cs.parityStep i from
        cs.lift_apply_simple (cs.parityStep_isLiftable) i]
    simp [parityStep]
  have hv (c : Bool) : cs.parityLift a (cs.simple i,c) =
      (a * cs.simple i * a⁻¹, xor (decide (Odd ((cs.rightInvSeq q).count (cs.simple i)))) c) := by
    apply Prod.ext <;> simp [a,parityLift_wordProd,parityWord_fst,parityWord_snd]
  specialize he (xor (decide (Odd ((cs.rightInvSeq q).count (cs.simple i)))) b)
  rw [hv,hv] at he
  cases b <;> cases hbit : decide (Odd ((cs.rightInvSeq q).count (cs.simple i))) <;>
    rw [hbit] at he <;> exact he

/-- If right multiplication by a reflection shortens the product, delete one position even in a nonreduced word. -/
lemma strong {q : List B} {t : W} (ht : cs.IsReflection t)
    (hlt : cs.length (cs.wordProd q * t) < cs.length (cs.wordProd q)) :
    ∃ j < q.length, cs.wordProd (q.eraseIdx j) = cs.wordProd q * t := by
  classical
  obtain ⟨r,hr,he⟩ := cs.exists_isReduced (cs.wordProd q * t)
  have hn : t ∉ cs.rightInvSeq r := by
    intro hm
    have hh := (cs.isRightInversion_of_mem_rightInvSeq hr hm).2
    rw [← he,mul_assoc,ht.mul_self,mul_one] at hh
    exact (not_lt.mpr hlt.le) hh
  have hm : t ∈ cs.rightInvSeq q := by
    by_contra hq
    have h := congrArg (fun e : Equiv.Perm (W × Bool) => (e (t,false)).2)
      (congrArg cs.parityLift he)
    simp only [map_mul, Equiv.Perm.mul_apply,cs.flip_self ht, parityLift_wordProd,
      parityWord_snd,List.count_eq_zero_of_not_mem hn,List.count_eq_zero_of_not_mem hq] at h
    simp at h
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp hm
  have ha := cs.wordProd_mul_getD_rightInvSeq q j
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,hget] at ha
  exact ⟨j,by simpa using hj,ha.symm⟩

end CoxeterSystem

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

inductive Fall (cs : CoxeterSystem M W) (w : W) : W → Prop
  | refl : Fall cs w w
  | step {x t : W} : Fall cs w x → cs.IsReflection t → cs.length (x*t) < cs.length x →
      Fall cs w (x*t)

/-- Lift a decreasing reflection chain across a left ascent. The only reversal is a crossing of the simple edge itself. -/
lemma carry (i : B) {w x : W}
    (h : cs.Fall w x) (hw : cs.length w < cs.length (cs.simple i*w)) :
    cs.Fall (cs.simple i*w) x ∧ cs.Fall (cs.simple i*w) (cs.simple i*x) := by
  induction h with
  | refl =>
    refine ⟨?_,.refl⟩
    have hr := (cs.isReflection_simple i).conj w⁻¹
    have he : cs.simple i*w * (w⁻¹ * cs.simple i * (w⁻¹)⁻¹) = w := by
      rw [inv_inv,← mul_assoc,← mul_assoc,mul_assoc (cs.simple i) w,mul_inv_cancel,mul_one,
        cs.simple_mul_simple_self,one_mul]
    have hv := Fall.step (.refl : cs.Fall (cs.simple i*w) _) hr (by rw [he]; exact hw)
    rwa [he] at hv
  | @step x t _ ht hlt ih =>
    refine ⟨ih.1.step ht hlt,?_⟩
    by_cases h : cs.length (cs.simple i*x*t) < cs.length (cs.simple i*x)
    · rw [← mul_assoc]
      exact ih.2.step ht h
    have hne := ht.length_mul_left_ne (cs.simple i*x)
    rw [mul_assoc] at h hne
    have lx := cs.length_simple_mul x i
    have ly := cs.length_simple_mul (x*t) i
    have hdx : cs.length (cs.simple i*x)+1 = cs.length x := by omega
    obtain ⟨q,hq,he⟩ := cs.exists_isReduced (cs.simple i*x)
    have heq : cs.wordProd (i::q) = x := by
      rw [cs.wordProd_cons,← he,cs.simple_mul_simple_cancel_left]
    obtain ⟨j,hj,hj'⟩ := cs.strong (q := i::q) ht (by rw [heq]; exact hlt)
    rw [heq] at hj'
    cases j with
    | zero =>
      change cs.wordProd q = x*t at hj'
      rw [← hj',← he,cs.simple_mul_simple_cancel_left]
      exact ih.1
    | succ j =>
      change cs.wordProd (i :: q.eraseIdx j) = x*t at hj'
      rw [cs.wordProd_cons] at hj'
      have ha := cs.length_wordProd_le (q.eraseIdx j)
      rw [List.length_eraseIdx_of_lt (by simpa using hj)] at ha
      have hb : cs.simple i*(x*t) = cs.wordProd (q.eraseIdx j) := by
        rw [← hj',cs.simple_mul_simple_cancel_left]
      rw [← hb] at ha
      rw [he,hq] at hdx
      rw [he,hq] at h hne
      omega

end CoxeterSystem

namespace CoxeterSystem
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def SubP (q : List B) (x : W) := ∃ r : List B, r.Sublist q ∧ cs.wordProd r = x

lemma sub_iff {q : List B} (hq : cs.IsReduced q) (x : W) :
    cs.SubP q x ↔ cs.Fall (cs.wordProd q) x := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    induction hr with
    | slnil => exact .refl
    | @cons r q a h ih =>
      have ht : cs.IsReduced q := hq.drop 1
      have hu := hq.eq
      rw [wordProd_cons,List.length_cons,← ht.eq] at hu
      rw [wordProd_cons]
      exact (cs.carry a (ih ht) (by omega)).1
    | @cons_cons r q a h ih =>
      have ht : cs.IsReduced q := hq.drop 1
      have hu := hq.eq
      rw [wordProd_cons,List.length_cons,← ht.eq] at hu
      rw [wordProd_cons,wordProd_cons]
      exact (cs.carry a (ih ht) (by omega)).2
  · intro hf
    induction hf with
    | refl => exact ⟨q,List.Sublist.refl _,rfl⟩
    | @step y t _ ht hlt ih =>
      obtain ⟨r,hr,rfl⟩ := ih
      obtain ⟨j,_,he⟩ := cs.strong ht hlt
      exact ⟨_,(List.eraseIdx_sublist r j).trans hr,he⟩

lemma sub_cons (i : B) (q : List B) (x : W) :
    cs.SubP (i::q) x ↔ cs.SubP q x ∨ cs.SubP q (cs.simple i*x) := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    cases hr with
    | cons _ h => exact Or.inl ⟨_,h,rfl⟩
    | cons_cons _ h =>
      rw [cs.wordProd_cons,cs.simple_mul_simple_cancel_left]
      exact Or.inr ⟨_,h,rfl⟩
  · rintro (⟨r,h,e⟩|⟨r,h,e⟩)
    · exact ⟨r,h.cons _,e⟩
    · exact ⟨i::r,h.cons_cons _,by rw [wordProd_cons,e,simple_mul_simple_cancel_left]⟩

end CoxeterSystem
