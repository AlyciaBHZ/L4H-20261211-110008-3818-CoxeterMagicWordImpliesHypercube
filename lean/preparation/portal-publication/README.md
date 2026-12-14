# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do magic words force hypercubes in Coxeter groups?

## Original statement

    Let $(W,S)$ be any Coxeter system and let $v,w\in W$ satisfy $v\le w$ in the strong Bruhat order. A positional subword of a reduced expression $Q=(q_1,\ldots,q_\ell)$ for $w$ is a sequence $(r_1,\ldots,r_\ell)$ obtained by choosing $r_j\in\{e,q_j\}$ independently at each position, where $e$ is the identity. Suppose there exists a reduced expression $Q$ for $w$ with exactly one such sequence having product $r_1\cdots r_\ell=v$.
    
    Must the full Bruhat interval $[v,w]$ then be a hypercube, meaning order-isomorphic to the subsets of a finite set ordered by inclusion? If so, Elek asks for a Coxeter-theoretic proof.

## Source or original work

    Balázs Elek, Hypercube Richardson varieties from magic words, arXiv:2610.22730v1 (2026). Remark Three dot Four in the first subsection of Section Three, printed page eight.

## Definitions and assumptions

    The Coxeter system may have infinite rank or an infinite group. The endpoints may coincide. Uniqueness counts all position choices, including those whose retained letters form a nonreduced word.

## Source attribution

Authors: Balázs Elek

Location: Remark Three dot Four in the first subsection of Section Three, printed page eight.

Balázs Elek proved the implication for Weyl groups in Corollary Three dot Two using a geometric argument. In Remark Three dot Four, he asks about the extension to Coxeter groups and seeks a Coxeter-theoretic proof if the extension holds.

Previous manuscript commit: `7798a0e3f96a7e3db65bb885d64bd8d87f21dcc6`

## 中文题名

任意 Coxeter 群中，魔法词是否蕴含超立方体？

## 中文题面

设 $(W,S)$ 为任意 Coxeter 系统，且 $v,w\in W$ 在强 Bruhat 序中满足 $v\le w$。给定 $w$ 的一个约化表达式 $Q=(q_1,\ldots,q_\ell)$，在每个位置独立选取 $r_j\in\{e,q_j\}$，所得序列 $(r_1,\ldots,r_\ell)$ 称为一个位置子词，其中 $e$ 是单位元。假设 $w$ 存在一个约化表达式 $Q$，恰有一个位置子词满足 $r_1\cdots r_\ell=v$。

整个 Bruhat 区间 $[v,w]$ 是否必为超立方体，即与某个有限集合的全体子集按包含关系构成的偏序集序同构？若结论成立，Elek 希望找到一个 Coxeter 理论证明。
