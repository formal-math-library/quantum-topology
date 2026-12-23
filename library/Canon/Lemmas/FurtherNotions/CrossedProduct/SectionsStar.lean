/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Norm
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The `C^*`-algebra of sections of a twisting

The sections vanishing at infinity of a bundle of algebras of compact operators form a
`C^*`-algebra, with the adjoints of the values as involution, and the group acts on it by
automorphisms that respect the involution.

## Main results

* `FurtherNotions.CrossedProduct.isCompactOperator_star`: the adjoint of a compact operator is compact.
-/

open KTheory KTheory.CompactOperatorBundle

noncomputable section

namespace FurtherNotions.CrossedProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The adjoint of a compact operator is compact.** -/
theorem isCompactOperator_star {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    IsCompactOperator (star K : H →L[ℂ] H) := by
  have hS : TotallyBounded ((K * star K : H →L[ℂ] H) '' Metric.closedBall 0 1) := by
    have h : IsCompactOperator (K * star K : H →L[ℂ] H) := hK.comp_clm (star K)
    obtain ⟨C, hC, hsub⟩ := h.image_closedBall_subset_compact 1
    exact hC.totallyBounded.subset hsub
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    ((star K : H →L[ℂ] H) : H →ₗ[ℂ] H) one_pos).2 (TotallyBounded.isCompact_of_isClosed
      (Metric.totallyBounded_iff.2 fun ε hε => ?_).closure isClosed_closure)
  obtain ⟨t, ht, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hS (ε ^ 2 / 4)
    (by positivity)
  choose! x hx hxt using fun y (hy : y ∈ t) => ht hy
  refine ⟨(fun y => (star K : H →L[ℂ] H) (x y)) '' t, hfin.image _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.1 (hcov ⟨v, hv, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hvy ⊢
  rw [← hxt y hy, ← map_sub] at hvy
  change ‖(star K : H →L[ℂ] H) v - (star K : H →L[ℂ] H) (x y)‖ < ε
  rw [← map_sub]
  have hn : ‖v - x y‖ ≤ 2 := (norm_sub_le _ _).trans (by
    have h₁ := mem_closedBall_zero_iff.1 hv
    have h₂ := mem_closedBall_zero_iff.1 (hx y hy)
    linarith)
  have h : ‖(star K : H →L[ℂ] H) (v - x y)‖ ^ 2 =
      RCLike.re (inner ℂ ((K * star K : H →L[ℂ] H) (v - x y)) (v - x y)) := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h ▸ ((RCLike.re_le_norm _).trans
    (norm_inner_le_norm _ _)).trans_lt ?_)
  calc ‖(K * star K : H →L[ℂ] H) (v - x y)‖ * ‖v - x y‖
      ≤ ε ^ 2 / 4 * 2 := mul_le_mul hvy.le hn (norm_nonneg _) (by positivity)
    _ < ε ^ 2 := by linarith [pow_pos hε 2]

end FurtherNotions.CrossedProduct

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- The adjoints of the values of a section form a section. -/
theorem IsSection.star {f : P → H →L[ℂ] H} (h : τ.IsSection f) : τ.IsSection fun p => star (f p) :=
  ⟨h.1.star, fun p => FurtherNotions.CrossedProduct.isCompactOperator_star (h.2.1 p),
    fun p u => (congrArg Star.star (h.2.2.1 p u)).trans (by
      rw [star_mul, star_mul, star_star, mul_assoc]),
    fun ε hε => (h.2.2.2 ε hε).imp fun K hK => ⟨hK.1, fun p hp =>
      (norm_star (f p)).trans_lt (hK.2 p hp)⟩⟩

instance : StarRing τ.Sections where
  star f := Sections.mk (fun p => star (f p)) f.isSection.star
  star_involutive f := Sections.ext fun p => star_star (f p)
  star_mul f g := Sections.ext fun p => star_mul (f p) (g p)
  star_add f g := Sections.ext fun p => star_add (f p) (g p)

instance : StarModule ℂ τ.Sections where
  star_smul c f := Sections.ext fun p => star_smul c (f p)

instance : CStarRing τ.Sections where
  norm_mul_self_le f := by
    have h : ‖f‖ ≤ √‖star f * f‖ := (Sections.norm_le (Real.sqrt_nonneg _)).2 fun p =>
      Real.le_sqrt_of_sq_le (by
        rw [pow_two, ← CStarRing.norm_star_mul_self]
        exact (star f * f).norm_apply_le p)
    exact (mul_self_le_mul_self (norm_nonneg f) h).trans_eq (Real.mul_self_sqrt (norm_nonneg _))

instance : NonUnitalCStarAlgebra τ.Sections where

end KTheory.CompactOperatorBundle
