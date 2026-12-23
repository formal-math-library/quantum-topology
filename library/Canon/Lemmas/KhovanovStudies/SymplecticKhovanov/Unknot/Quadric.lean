/-
Quadrics of a Hermitian space with a conjugation.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadrics of a Hermitian space with a conjugation

A conjugation `J` of a Hermitian space gives the complex bilinear form `⟪J v, w⟫`, with the
quadrics `⟪J y, y⟫ = r`.  For `r ≠ 0` they are regular fibres, whose tangent space at `y` is the
complement of the conjugate point `J y`.

## Main results

* `KhovanovStudies.SymplecticKhovanov.IsConjugation.isRegularFibre_quadric`.
* `KhovanovStudies.SymplecticKhovanov.IsConjugation.mem_tangent_quadric_iff`.
-/

open Set EmbeddedKahler
open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An antiunitary involution. -/
structure IsConjugation (J : E →L[ℝ] E) : Prop where
  apply_apply : ∀ v, J (J v) = v
  map_smul : ∀ (c : ℂ) v, J (c • v) = conj c • J v
  inner_map : ∀ v w, ⟪J v, J w⟫_ℂ = ⟪w, v⟫_ℂ

variable {J : E →L[ℝ] E}

/-- The quadratic form of a conjugation. -/
def quad (J : E →L[ℝ] E) (y : E) : ℂ :=
  ⟪J y, y⟫_ℂ

/-- The quadric of the value `r`. -/
def quadric (J : E →L[ℝ] E) (r : ℂ) : Set E :=
  {y | quad J y = r}

theorem inner_self_eq (y : E) : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

namespace IsConjugation

variable (hJ : IsConjugation J)
include hJ

theorem norm_map (v : E) : ‖J v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hJ.inner_map]

/-- The bilinear form of a conjugation is symmetric. -/
theorem inner_comm (v w : E) : ⟪J v, w⟫_ℂ = ⟪J w, v⟫_ℂ := by
  conv_lhs => rw [← hJ.apply_apply w]
  rw [hJ.inner_map]

theorem norm_quad_le (y : E) : ‖quad J y‖ ≤ ‖y‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hJ.norm_map]; ring_nf; rfl

theorem quad_smul (c : ℂ) (y : E) : quad J (c • y) = c ^ 2 * quad J y := by
  rw [quad, quad, hJ.map_smul, inner_smul_left, inner_smul_right, starRingEnd_self_apply]; ring

/-- The quadratic form of a conjugation is holomorphic. -/
theorem hasFDerivAt_quad (y : E) : HasFDerivAt (quad J) ((2 : ℂ) • innerSL ℂ (J y)) y :=
  hasFDerivAt_of_restrictScalars ℝ ((J.hasFDerivAt (x := y)).inner ℂ (hasFDerivAt_id y))
    (ContinuousLinearMap.ext fun v => by simp [hJ.inner_comm v y, two_mul])

theorem hasDerivWithinAt_quad {u : ℝ → E} {V : E} {I : Set ℝ} {s : ℝ}
    (hu : HasDerivWithinAt u V I s) :
    HasDerivWithinAt (fun r => quad J (u r)) (2 * ⟪J (u s), V⟫_ℂ) I s :=
  ((hJ.hasFDerivAt_quad (u s)).restrictScalars ℝ).comp_hasDerivWithinAt s hu

/-- The quadrics of nonzero values are regular fibres of the quadratic form. -/
theorem isRegularFibre_quadric {r : ℂ} (hr : r ≠ 0) :
    SeidelSmith.IsRegularFibre (fun y => quad J y - r) (quadric J r) where
  contDiff := (J.contDiff.inner ℂ contDiff_id).sub contDiff_const
  differentiable y := ((hJ.hasFDerivAt_quad y).sub_const r).differentiableAt
  surjective y hy z := by
    have hy0 : ⟪J y, J y⟫_ℂ ≠ 0 := fun h => hr (by
      rw [← show quad J y = r from hy, quad, inner_self_eq_zero.1 h, inner_zero_left])
    refine ⟨(z / (2 * ⟪J y, J y⟫_ℂ)) • J y, ?_⟩
    rw [((hJ.hasFDerivAt_quad y).sub_const r).fderiv]
    change 2 * ⟪J y, (z / (2 * ⟪J y, J y⟫_ℂ)) • J y⟫_ℂ = z
    rw [inner_smul_right]
    field_simp
  mem_iff y := sub_eq_zero.symm

/-- The tangent space of a quadric is the complement of the conjugate point. -/
theorem mem_tangent_quadric_iff [FiniteDimensional ℂ E] {r : ℂ} (hr : r ≠ 0) {y : E}
    (hy : y ∈ quadric J r) {w : E} : w ∈ tangent (quadric J r) y ↔ ⟪J y, w⟫_ℂ = 0 := by
  rw [(hJ.isRegularFibre_quadric hr).mem_tangent_iff hy,
    ((hJ.hasFDerivAt_quad y).sub_const r).fderiv]
  simp

end IsConjugation

end KhovanovStudies.SymplecticKhovanov
