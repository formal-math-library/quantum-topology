/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.RationalForm.Basic
import Mathlib.LinearAlgebra.DFinsupp

/-!
# The rational form is a form: independence over the ring of scalars

A relation `∑ l, a l • x l = 0` in `g` between elements `x l` of the rational form, with
coefficients `a l` in `k` that are linearly independent over `ℚ`, forces every `x l` to vanish.
This says that the natural map `k ⊗[ℚ] g₀ → g` is injective.

The proof treats first the families `x` in one eigenspace of `ad ρ`, by induction on the
eigenvalue, and then splits a general relation into its parts in the eigenspaces.
-/

namespace LieAlgebra.Basis

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [LieAlgebra ℚ g] [IsScalarTower ℚ k g]
  {H : LieSubalgebra k g}

omit [CommRing k] [Algebra ℚ k] [LieAlgebra k g] [IsScalarTower ℚ k g] [Finite I] in
/-- The bracket with an eigenvector of `ad ρ` for the integer `c` maps the eigenspace for `d`
into the eigenspace for `c + d`. -/
private theorem lie_mem_principalGrade {ρ y x : g} {c d : ℤ} (hy : ⁅ρ, y⁆ = (c : ℚ) • y)
    (hx : x ∈ principalGrade ρ d) : ⁅y, x⁆ ∈ principalGrade ρ (c + d) := by
  rw [mem_principalGrade_iff] at hx ⊢
  rw [leibniz_lie, hy, hx, smul_lie, lie_smul, ← add_smul, Int.cast_add]

/-- The case of a family in one eigenspace of `ad ρ`: a relation with coefficients independent
over `ℚ` between elements of the rational form in the eigenspace for the integer `d` is
trivial. -/
private theorem eq_zero_of_sum_smul_eq_zero_of_mem_principalGrade (b : Basis I H) (ρ : g)
    (hρe : ∀ i, ⁅ρ, b.e i⁆ = b.e i) (hρf : ∀ i, ⁅ρ, b.f i⁆ = -b.f i)
    (hzero : b.ratForm.toSubmodule ⊓ principalGrade ρ 0 ≤ Submodule.span ℚ (Set.range b.h))
    (hpos : ∀ d : ℤ, 0 < d → ∀ x ∈ principalGrade ρ d, (∀ i, ⁅b.f i, x⁆ = 0) → x = 0)
    (hneg : ∀ d : ℤ, d < 0 → ∀ x ∈ principalGrade ρ d, (∀ i, ⁅b.e i, x⁆ = 0) → x = 0)
    {m : ℕ} (a : Fin m → k) (ha : LinearIndependent ℚ a) (d : ℤ) :
    ∀ x : Fin m → g, (∀ l, x l ∈ b.ratForm) → (∀ l, x l ∈ principalGrade ρ d) →
      ∑ l, a l • x l = 0 → ∀ l, x l = 0 := by
  induction d using Int.induction_on with
  | zero =>
    intro x hx hx0 h l
    cases nonempty_fintype I
    have hspan : ∀ l, ∃ q : I → ℚ, ∑ j, q j • b.h j = x l := fun l =>
      (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hzero ⟨hx l, hx0 l⟩)
    choose q hq using hspan
    have hrel : ∑ j, (∑ l, q l j • a l) • b.h j = 0 := by
      rw [← h]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hq l, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_assoc (q l j) (a l) (b.h j), smul_algebra_smul_comm (q l j) (a l) (b.h j)]
    have hcoef := Fintype.linearIndependent_iff.1 b.linInd _ hrel
    have hq0 : ∀ j l, q l j = 0 := fun j =>
      Fintype.linearIndependent_iff.1 ha (fun l => q l j) (hcoef j)
    rw [← hq l]
    exact Finset.sum_eq_zero fun j _ => by rw [hq0 j l, zero_smul]
  | succ n ih =>
    intro x hx hxd h l
    refine hpos (n + 1) (by omega) (x l) (hxd l) fun i => ?_
    refine ih (fun l => ⁅b.f i, x l⁆) (fun l => b.ratForm.lie_mem (b.f_mem_ratForm i) (hx l))
      (fun l => ?_) ?_ l
    · have hf : ⁅ρ, b.f i⁆ = ((-1 : ℤ) : ℚ) • b.f i := by
        rw [hρf i, Int.cast_neg, Int.cast_one, neg_one_smul]
      have := lie_mem_principalGrade hf (hxd l)
      rwa [show (-1 : ℤ) + (n + 1) = n by ring] at this
    · simp_rw [← lie_smul]
      rw [← lie_sum, h, lie_zero]
  | pred n ih =>
    intro x hx hxd h l
    refine hneg (-n - 1) (by omega) (x l) (hxd l) fun i => ?_
    refine ih (fun l => ⁅b.e i, x l⁆) (fun l => b.ratForm.lie_mem (b.e_mem_ratForm i) (hx l))
      (fun l => ?_) ?_ l
    · have he : ⁅ρ, b.e i⁆ = ((1 : ℤ) : ℚ) • b.e i := by
        rw [hρe i, Int.cast_one, one_smul]
      have := lie_mem_principalGrade he (hxd l)
      rwa [show (1 : ℤ) + (-n - 1) = -n by ring] at this
    · simp_rw [← lie_smul]
      rw [← lie_sum, h, lie_zero]

/-- **Independence over the ring of scalars.**  Let `ρ` act on the generators `e i` and `f i`
with the eigenvalues `1` and `-1`.  Assume that the rational form is the sum of its parts in the
eigenspaces of `ad ρ` for the integers, that its part for `0` lies in the rational span of the
`h i`, and that an element of a positive (negative) eigenspace which commutes with all `f i`
(with all `e i`) vanishes.  Then a relation `∑ l, a l • x l = 0` between elements `x l` of the
rational form, with coefficients `a l` linearly independent over `ℚ`, is trivial. -/
theorem eq_zero_of_sum_smul_eq_zero (b : Basis I H) (ρ : g)
    (hρe : ∀ i, ⁅ρ, b.e i⁆ = b.e i) (hρf : ∀ i, ⁅ρ, b.f i⁆ = -b.f i)
    (hdec : b.ratForm.toSubmodule ≤ ⨆ d : ℤ, b.ratForm.toSubmodule ⊓ principalGrade ρ d)
    (hzero : b.ratForm.toSubmodule ⊓ principalGrade ρ 0 ≤ Submodule.span ℚ (Set.range b.h))
    (hpos : ∀ d : ℤ, 0 < d → ∀ x ∈ principalGrade ρ d, (∀ i, ⁅b.f i, x⁆ = 0) → x = 0)
    (hneg : ∀ d : ℤ, d < 0 → ∀ x ∈ principalGrade ρ d, (∀ i, ⁅b.e i, x⁆ = 0) → x = 0)
    {m : ℕ} (a : Fin m → k) (ha : LinearIndependent ℚ a) (x : Fin m → g)
    (hx : ∀ l, x l ∈ b.ratForm) (h : ∑ l, a l • x l = 0) : ∀ l, x l = 0 := by
  classical
  intro l
  -- the eigenspaces of `ad ρ` for the integers are independent
  have hind : iSupIndep fun d : ℤ => principalGrade ρ d :=
    (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad ℚ g ρ)).comp
      (f := fun d : ℤ => (d : ℚ)) Int.cast_injective
  -- the parts of the `x l` in the eigenspaces
  have hF : ∀ l, ∃ F : ℤ →₀ g, (∀ d, F d ∈ b.ratForm.toSubmodule ⊓ principalGrade ρ d) ∧
      (F.sum fun _ xi => xi) = x l := fun l =>
    (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hdec (hx l))
  choose F hF hFx using hF
  let s : Finset ℤ := Finset.univ.biUnion fun l => (F l).support
  have hsum : ∀ l, x l = ∑ d ∈ s, F l d := fun l => by
    rw [← hFx l]
    exact Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun l => (F l).support) (Finset.mem_univ l)) _
      (fun _ _ => rfl)
  -- the parts of the relation are relations
  have hrel : ∑ d ∈ s, ∑ l, a l • F l d = 0 := by
    rw [Finset.sum_comm, ← h]
    exact Finset.sum_congr rfl fun l _ => by rw [hsum l, Finset.smul_sum]
  have hmem : ∀ d ∈ s, ∑ l, a l • F l d ∈ principalGrade ρ d := fun d _ => by
    rw [mem_principalGrade_iff, lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lie_smul, mem_principalGrade_iff.1 (hF l d).2, smul_algebra_smul_comm]
  have hpart := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind s
    (fun d => ∑ l, a l • F l d) hmem hrel
  have hFz : ∀ d ∈ s, ∀ l, F l d = 0 := fun d hd =>
    eq_zero_of_sum_smul_eq_zero_of_mem_principalGrade b ρ hρe hρf hzero hpos hneg a ha d
      (fun l => F l d) (fun l => (hF l d).1) (fun l => (hF l d).2) (hpart d hd)
  rw [hsum l]
  exact Finset.sum_eq_zero fun d hd => hFz d hd l

end LieAlgebra.Basis
