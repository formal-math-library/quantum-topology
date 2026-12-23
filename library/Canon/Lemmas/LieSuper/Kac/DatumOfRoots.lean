/-
Chevalley generators of a simple metrized Lie superalgebra from its roots.
-/
import Canon.Lemmas.LieSuper.Kac.BracketNeZero
import Canon.Lemmas.LieSuper.Kac.ExceptionalBase
import Canon.Lemmas.LieSuper.Kac.RootDatumBaseD
import Canon.Lemmas.LieSuper.Kac.RootDatumOddSum
import Canon.Lemmas.LieSuper.Kac.RootLaws

/-!
# Chevalley generators from the roots

Let `g` be a finite-dimensional simple metrized Lie superalgebra over a field of characteristic
zero, with a Cartan subspace `H` whose root spaces are lines.  Brackets of root vectors do not
vanish when the sum of the roots is a root and not all three roots are odd, so that a system of
simple roots, given only through the roots and their pairings, yields Chevalley generators of `g`
when the sum of two odd roots is never an odd root.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isBase`: Chevalley generators from a
  base of the root datum.
* `LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isType`: Chevalley generators with
  one of the Gram matrices `gramA`, …, `gramF` when the roots are those of `sl(a + 1 | b + 1)`
  with `a ≠ b`, `osp(2m + 1 | 2n)`, `osp(2m | 2n)`, `G(3)` or `F(4)`.
* `LieSuperalgebraB.IsCartanSubspace.rootSet_one_nonempty`: a Lie superalgebra with a non-zero
  odd part has an odd root.
-/

namespace LieSuperalgebraB

namespace IsCartanSubspace

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- A Lie superalgebra with a non-zero odd part has an odd root with respect to any Cartan
subspace. -/
theorem rootSet_one_nonempty (hH : g.IsCartanSubspace H) (hodd : g.part 1 ≠ ⊥) :
    (g.rootSet H 1).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h1 : ∀ a : Module.Dual K H, g.weightSpace H a ≤ g.part 0 := by
    intro a
    by_cases ha : a = 0
    · rw [ha, hH.weightSpace_zero]
      exact hH.le_part_zero
    · have h2 : g.weightSpace H a ⊓ g.part 1 = ⊥ := by
        by_contra h2
        exact (Set.eq_empty_iff_forall_notMem.mp hne a) ⟨ha, h2⟩
      have h3 := weightSpace_le_inf_part_sup_inf_part hH.le_part_zero a
      rw [h2, sup_bot_eq] at h3
      exact h3.trans inf_le_right
  have h4 : g.part 0 = ⊤ := top_le_iff.mp (hH.iSup_weightSpace ▸ iSup_le h1)
  refine hodd (le_bot_iff.mp ?_)
  have h5 := g.isCompl.inf_eq_bot
  rw [h4, top_inf_eq] at h5
  exact h5.le

variable [CharZero K] [FiniteDimensional K L]

/-- **Chevalley generators from a base of the root datum.**  Let the root spaces of a simple
metrized Lie superalgebra be lines, and let no sum of two odd roots be an odd root.  A base of the
root datum with Gram matrix a multiple of an invertible matrix `G` and with parities `p` gives
Chevalley generators with matrix `G` up to rescaling of the rows and parities `p`. -/
theorem exists_cartanDatum_of_isBase (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hs : g.IsSimple)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    (hodd : ∀ a ∈ g.rootSet H 1, ∀ b ∈ g.rootSet H 1, a + b ∉ g.rootSet H 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Module.Dual K H} {G : Matrix ι ι K}
    {p : ι → ZMod 2} (hG : G.det ≠ 0) (hα : (hH.rootDatum h hs hone).IsBase α G p) :
    ∃ d : g.CartanDatum ι, d.HasGram G p := by
  have hz : ∀ x : L, g.bracket x = 0 → x = 0 := fun _ =>
    ComparisonTheorems.BasicClassical.eq_zero_of_bracket_eq_zero hs
  have hadd : ∀ a b : Module.Dual K H, g.weightSpace H a ⊓ g.part 1 ≠ ⊥ →
      g.weightSpace H b ⊓ g.part 1 ≠ ⊥ → g.weightSpace H (a + b) ⊓ g.part 1 = ⊥ := by
    intro a b ha hb
    by_contra hab
    exact hodd a ⟨hH.ne_zero_of_inf_part_one_ne_bot ha, ha⟩ b
      ⟨hH.ne_zero_of_inf_part_one_ne_bot hb, hb⟩ ⟨hH.ne_zero_of_inf_part_one_ne_bot hab, hab⟩
  obtain ⟨s, hs0, hgram⟩ := hα.gram
  have hΔ : g.rootSet H 0 ∪ g.rootSet H 1 = {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} :=
    Set.ext fun a => hH.mem_rootSet_union_iff
  have hreach := hα.isReached
  rw [rootDatum_even, rootDatum_odd, hΔ] at hreach
  refine hH.exists_cartanDatum_of_isReached_of_gram h hz hone
    (hH.bracket_ne_zero_of_weightSpace_add_ne_bot h hz hone
      (fun a ha => hH.weightSpace_le_part_zero_or_le_part_one h hz ha) hadd)
    α p (fun i => ?_) hs0 hG hgram fun β hβ hβ' => hreach β ⟨hβ, hβ'⟩
  rcases ZMod.two_eq_zero_or_one (p i) with hp | hp
  · rw [hp]
    exact (hα.mem_even i hp).2
  · rw [hp]
    exact (hα.mem_odd i hp).2

/-- **Chevalley generators from the shape of the roots.**  If the root spaces of a simple metrized
Lie superalgebra are lines and the roots are, in suitable coordinates, those of
`sl(a + 1 | b + 1)` with `a ≠ b`, of `osp(2m + 1 | 2n)` with `n ≥ 1`, of `osp(2m | 2n)` with
`m, n ≥ 1`, of `G(3)` or of `F(4)`, then it has Chevalley generators whose matrix is, up to
rescaling of its rows, the corresponding Gram matrix `gramA`, `gramB`, `gramC` (for `m = 1`),
`gramD` (for `m ≥ 2`), `gramG`, `gramF` of the distinguished simple roots, with the
corresponding odd node. -/
theorem exists_cartanDatum_of_isType (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hs : g.IsSimple)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    (htype : (∃ a b ε δ t, a ≠ b ∧ (hH.rootDatum h hs hone).IsTypeA a b ε δ t) ∨
      (∃ m n ε δ t, 0 < n ∧ (hH.rootDatum h hs hone).IsTypeB m n ε δ t) ∨
      (∃ m n ε δ t, 0 < m ∧ 0 < n ∧ (hH.rootDatum h hs hone).IsTypeD m n ε δ t) ∨
      (∃ d x y t, (hH.rootDatum h hs hone).IsTypeG d x y t) ∨
      ∃ d e t, (hH.rootDatum h hs hone).IsTypeF d e t) :
    (∃ a b : ℕ, a ≠ b ∧ ∃ d : g.CartanDatum (Fin (a + b + 1)),
      d.HasGram (gramA K a b) (parityAt (a + b + 1) a)) ∨
    (∃ m n : ℕ, 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + m)),
      d.HasGram (gramB K m n) (parityAt (n + m) (n - 1))) ∨
    (∃ n : ℕ, 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + 1)),
      d.HasGram (gramC K n) (parityAt (n + 1) 0)) ∨
    (∃ m n : ℕ, 2 ≤ m ∧ 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + m)),
      d.HasGram (gramD K m n) (parityAt (n + m) (n - 1))) ∨
    (∃ d : g.CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0)) ∨
    ∃ d : g.CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0) := by
  rcases htype with ⟨a, b, ε, δ, t, hab, hA⟩ | ⟨m, n, ε, δ, t, hn, hB⟩ |
    ⟨m, n, ε, δ, t, hm, hn, hD⟩ | ⟨d, x, y, t, hG⟩ | ⟨d, e, t, hF⟩
  · obtain ⟨α, hα⟩ := hA.exists_isBase hab
    exact Or.inl ⟨a, b, hab,
      hH.exists_cartanDatum_of_isBase h hs hone (hA.add_notMem_odd hab) (det_gramA_ne_zero hab) hα⟩
  · obtain ⟨α, hα⟩ := hB.exists_isBase hn
    exact Or.inr (Or.inl ⟨m, n, hn,
      hH.exists_cartanDatum_of_isBase h hs hone hB.add_notMem_odd (det_gramB_ne_zero K m hn) hα⟩)
  · rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · obtain rfl : m = 1 := by omega
      obtain ⟨α, hα⟩ := hD.exists_isBase_one hn
      exact Or.inr (Or.inr (Or.inl ⟨n, hn,
        hH.exists_cartanDatum_of_isBase h hs hone hD.add_notMem_odd (det_gramC_ne_zero K hn) hα⟩))
    · obtain ⟨α, hα⟩ := hD.exists_isBase hm2 hn
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, hm2, hn,
        hH.exists_cartanDatum_of_isBase h hs hone hD.add_notMem_odd
          (det_gramD_ne_zero K hm2 hn) hα⟩)))
  · obtain ⟨α, hα⟩ := hG.exists_isBase
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (hH.exists_cartanDatum_of_isBase h hs hone hG.add_notMem_odd (det_gramG_ne_zero K) hα)))))
  · obtain ⟨α, hα⟩ := hF.exists_isBase
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hH.exists_cartanDatum_of_isBase h hs hone hF.add_notMem_odd (det_gramF_ne_zero K) hα)))))

end IsCartanSubspace

end LieSuperalgebraB
