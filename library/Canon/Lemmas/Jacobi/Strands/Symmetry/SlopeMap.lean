/-
Affine changes of configurations that act linearly on the slopes.
-/
import Canon.Lemmas.Jacobi.Strands.SlopeSystem
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Changes of configurations

An affine change of the configurations of two slope systems that acts linearly on the slopes
carries the configuration with given slopes to that with the changed slopes, and multiplies the
sign of the determinant of the system by the sign of the two determinants of the change.  The
latter is read off from the derivatives of the slopes, so no matrix is computed.

## Main definitions

* `Jacobi.Strands.SlopeSystem.SlopeMap`: the changes.
* `Jacobi.Strands.SlopeSystem.Generic`: slopes with one configuration.

## Main results

* `Jacobi.Strands.SlopeSystem.SlopeMap.generic`, `Jacobi.Strands.SlopeSystem.SlopeMap.solve_eq`
* `Jacobi.Strands.SlopeSystem.SlopeMap.sign_det`
* `Jacobi.Strands.SlopeSystem.SlopeMap.measurePreserving`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace Jacobi.Strands.SlopeSystem

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The sign of a product. -/
theorem sign_mul_eq (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, *]

/-- The slopes at which the system has one configuration, and that configuration is regular. -/
def Generic (S : SlopeSystem H) (u : H → ℝ) : Prop :=
  (S.matrix u).det ≠ 0 ∧ S.Regular (S.solve u)

/-- An affine change of configurations that acts linearly on the slopes. -/
structure SlopeMap (S S' : SlopeSystem H) where
  /-- The change of configurations. -/
  map : (H → ℝ) ≃ᵃ[ℝ] (H → ℝ)
  /-- The change of slopes. -/
  slopeMap : (H → ℝ) ≃ₗ[ℝ] (H → ℝ)
  regular_map : ∀ x, S'.Regular (map x) ↔ S.Regular x
  slope_map : ∀ x, S.Regular x → S'.slope (map x) = slopeMap (S.slope x)

namespace SlopeMap

variable {S S' : SlopeSystem H} (M : SlopeMap S S')

omit [Fintype H] [DecidableEq H] in
/-- The change back. -/
def symm : SlopeMap S' S where
  map := M.map.symm
  slopeMap := M.slopeMap.symm
  regular_map x := by
    have h := M.regular_map (M.map.symm x)
    rw [AffineEquiv.apply_symm_apply] at h
    exact h.symm
  slope_map x hx := by
    have h := M.regular_map (M.map.symm x)
    rw [AffineEquiv.apply_symm_apply] at h
    have e := M.slope_map (M.map.symm x) (h.1 hx)
    rw [AffineEquiv.apply_symm_apply] at e
    rw [e, LinearEquiv.symm_apply_apply]

/-- The determinant of the change of slopes. -/
def detSlope : ℝ := LinearMap.det (M.slopeMap : (H → ℝ) →ₗ[ℝ] (H → ℝ))

/-- The determinant of the change of configurations. -/
def detMap : ℝ := LinearMap.det (M.map.linear : (H → ℝ) →ₗ[ℝ] (H → ℝ))

omit [Fintype H] [DecidableEq H] in
theorem detSlope_ne_zero : M.detSlope ≠ 0 := (LinearEquiv.isUnit_det' M.slopeMap).ne_zero

omit [Fintype H] [DecidableEq H] in
theorem detMap_ne_zero : M.detMap ≠ 0 := (LinearEquiv.isUnit_det' M.map.linear).ne_zero

omit [DecidableEq H] in
/-- The derivatives of the slopes on the two sides. -/
theorem det_slopeDeriv_map {x : H → ℝ} (hx : S.Regular x) :
    (S'.slopeDeriv (M.map x)).det * M.detMap = M.detSlope * (S.slopeDeriv x).det := by
  set L : (H → ℝ) →L[ℝ] (H → ℝ) :=
    LinearMap.toContinuousLinearMap (M.map.linear : (H → ℝ) →ₗ[ℝ] (H → ℝ))
  set G : (H → ℝ) →L[ℝ] (H → ℝ) :=
    LinearMap.toContinuousLinearMap (M.slopeMap : (H → ℝ) →ₗ[ℝ] (H → ℝ))
  have hmap : HasFDerivAt M.map L x := by
    have e : (M.map : (H → ℝ) → (H → ℝ)) = fun y => L y + M.map 0 :=
      funext fun y => congrFun (AffineMap.decomp (M.map : (H → ℝ) →ᵃ[ℝ] (H → ℝ))) y
    rw [e]
    exact L.hasFDerivAt.add_const _
  have h₁ := (S'.hasFDerivAt_slope ((M.regular_map x).2 hx)).comp x hmap
  have h₂ := (G.hasFDerivAt.comp x (S.hasFDerivAt_slope hx)).congr_of_eventuallyEq
    (f₁ := S'.slope ∘ M.map) (by
      filter_upwards [S.isOpen_regular.mem_nhds hx] with y hy
      exact M.slope_map y hy)
  have e := congrArg
    (fun f : (H → ℝ) →L[ℝ] (H → ℝ) => LinearMap.det (f : (H → ℝ) →ₗ[ℝ] (H → ℝ))) (h₁.unique h₂)
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at e
  exact e

/-- The slopes with one regular configuration correspond. -/
theorem generic {u : H → ℝ} (hu : S.Generic u) :
    S'.Generic (M.slopeMap u) ∧ S'.solve (M.slopeMap u) = M.map (S.solve u) := by
  have hs := S.slope_solve hu.1 hu.2
  have hx' : S'.Regular (M.map (S.solve u)) := (M.regular_map _).2 hu.2
  have hslope : S'.slope (M.map (S.solve u)) = M.slopeMap u := by rw [M.slope_map _ hu.2, hs]
  have hdet : (S'.matrix (M.slopeMap u)).det ≠ 0 := by
    have h := M.det_slopeDeriv_map hu.2
    intro h0
    rw [det_slopeDeriv, det_slopeDeriv, hslope, h0, hs, mul_zero, zero_mul] at h
    exact mul_ne_zero M.detSlope_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.2 fun h _ => inv_ne_zero (hu.2 h)) hu.1) h.symm
  have e := S'.eq_solve hdet hx' hslope
  exact ⟨⟨hdet, e ▸ hx'⟩, e.symm⟩

theorem solve_eq {u : H → ℝ} (hu : S.Generic u) :
    S'.solve (M.slopeMap u) = M.map (S.solve u) := (M.generic hu).2

/-- The sign of the determinant of the system. -/
theorem sign_det (hS : ∀ x, S.Regular x → 0 < ∏ h, (S.den h x)⁻¹)
    (hS' : ∀ x, S'.Regular x → 0 < ∏ h, (S'.den h x)⁻¹) {u : H → ℝ} (hu : S.Generic u) :
    Real.sign (S'.matrix (M.slopeMap u)).det =
      Real.sign M.detMap * Real.sign M.detSlope * Real.sign (S.matrix u).det := by
  have hx' := (M.regular_map _).2 hu.2
  have h := congrArg Real.sign (M.det_slopeDeriv_map hu.2)
  rw [det_slopeDeriv, det_slopeDeriv, M.slope_map _ hu.2, S.slope_solve hu.1 hu.2,
    sign_mul_eq, sign_mul_eq, sign_mul_eq, sign_mul_eq, Real.sign_of_pos (hS' _ hx'),
    Real.sign_of_pos (hS _ hu.2), one_mul, one_mul] at h
  rcases Real.sign_apply_eq_of_ne_zero _ M.detMap_ne_zero with e | e <;> rw [e] at h ⊢ <;>
    linarith

omit [DecidableEq H] in
/-- A change of slopes of determinant `± 1` keeps the volume. -/
theorem measurePreserving (hG : |M.detSlope| = 1) :
    MeasurePreserving M.slopeMap (volume : Measure (H → ℝ)) volume := by
  refine ⟨(M.slopeMap : (H → ℝ) →ₗ[ℝ] (H → ℝ)).continuous_of_finiteDimensional.measurable, ?_⟩
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := (M.slopeMap : (H → ℝ) →ₗ[ℝ] (H → ℝ))) M.detSlope_ne_zero
  rw [← detSlope, abs_inv, hG, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

end SlopeMap

end Jacobi.Strands.SlopeSystem

end
