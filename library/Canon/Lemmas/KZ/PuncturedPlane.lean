/-
The form `dz / z` on open subsets of the complex plane without the origin.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The form `dz / z`

An open subset of the complex plane is a real manifold.  This file compares the differential of
a function on such a manifold with the derivative of a function on the plane, and records that on
the plane without the origin the form `dz / z` is locally the differential of a branch of the
logarithm, but is not the differential of any function.

## Main results

* `KZ.hasMFDerivAt_comp_subtype_val`: the differential of the restriction of a function to an
  open subset of a manifold.
* `KZ.hasFDerivAt_of_hasMFDerivAt_opens`: from the differential on an open subset of a normed
  space to the derivative.
* `KZ.hasMFDerivAt_log_div`: the differential of `log (z / z₀)` is `dz / z`.
* `KZ.not_exists_hasMFDerivAt_inv`: on the punctured plane `dz / z` is not a differential.
* `KZ.preconnectedSpace_puncturedPlane`, `KZ.preconnectedSpace_slitPlane`: the punctured plane
  and the cut plane are connected.
-/

namespace KZ

open scoped Manifold ContDiff Topology

section Restriction

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The restriction of a function to an open subset of a manifold has, at a point of the subset,
the differential of the function. -/
theorem hasMFDerivAt_comp_subtype_val (U : TopologicalSpace.Opens X) {f : X → N} {x : U}
    {L : TangentSpace I (x : X) →L[ℝ] TangentSpace J (f x)} (h : HasMFDerivAt I J f (x : X) L) :
    HasMFDerivAt I J (fun y : U => f y) x L := by
  have hval : HasMFDerivAt I I (Subtype.val : U → X) x (ContinuousLinearMap.id ℝ E) := by
    have h0 := ((contMDiff_subtype_val (I := I) (n := 1) (U := U)).mdifferentiableAt
      one_ne_zero (x := x)).hasMFDerivAt
    rwa [Manifold.mfderiv_opens_subtype_val] at h0
  exact h.comp x hval

end Restriction

section Opens

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- If a function on an open subset of a normed space has the differential `L` at a point, then
every function on the space that restricts to it has the derivative `L` there. -/
theorem hasFDerivAt_of_hasMFDerivAt_opens (U : TopologicalSpace.Opens E) {g : U → V} {x : U}
    {L : E →L[ℝ] V} (h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) g x L) {g' : E → V}
    (hg' : ∀ y : U, g' y = g y) : HasFDerivAt g' L (x : E) := by
  have h1 := h.2
  have hp : extChartAt 𝓘(ℝ, E) x x = (x : E) := rfl
  rw [hp] at h1
  simp only [modelWithCornersSelf_coe, Set.range_id] at h1
  refine (hasFDerivWithinAt_univ.1 h1).congr_of_eventuallyEq ?_
  have h2 := Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓘(ℝ, E)) U x
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_symm] at h2
  filter_upwards [h2] with q hq
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  rw [← hg', hq]

end Opens

section Log

/-- The derivative of `log (z / z₀)`, as a real linear map, is multiplication by `z⁻¹`. -/
theorem hasFDerivAt_log_div {z z₀ : ℂ} (h : z / z₀ ∈ Complex.slitPlane) :
    HasFDerivAt (fun w : ℂ => Complex.log (w / z₀)) (ContinuousLinearMap.mul ℝ ℂ z⁻¹) z := by
  have hz₀ : z₀ ≠ 0 := by
    rintro rfl
    rw [div_zero] at h
    exact Complex.slitPlane_ne_zero h rfl
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_div] at h
    exact Complex.slitPlane_ne_zero h rfl
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (w / z₀)) ((z / z₀)⁻¹ * z₀⁻¹) z := by
    have h2 : HasDerivAt (fun w : ℂ => w / z₀) z₀⁻¹ z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const z₀⁻¹
    exact (Complex.hasStrictDerivAt_log h).hasDerivAt.comp z h2
  have h3 : (z / z₀)⁻¹ * z₀⁻¹ = z⁻¹ := by
    field_simp
  rw [h3] at h1
  have h4 := h1.hasFDerivAt.restrictScalars ℝ
  refine h4.congr_fderiv ?_
  ext w
  simp [mul_comm]

/-- On an open subset of the plane, the differential of `log (z / z₀)` is `dz / z`. -/
theorem hasMFDerivAt_log_div (U : TopologicalSpace.Opens ℂ) (z₀ : ℂ) {z : U}
    (h : (z : ℂ) / z₀ ∈ Complex.slitPlane) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : U => Complex.log (w / z₀)) z
      (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) :=
  hasMFDerivAt_comp_subtype_val U (f := fun w : ℂ => Complex.log (w / z₀))
    (hasFDerivAt_log_div h).hasMFDerivAt

/-- On an open subset of the plane, the function `log (z / z₀)` is smooth where `z / z₀` is not
a negative real number or zero. -/
theorem contMDiffOn_log_div (U : TopologicalSpace.Opens ℂ) (z₀ : ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : U => Complex.log (w / z₀))
      {w : U | (w : ℂ) / z₀ ∈ Complex.slitPlane} := by
  intro w hw
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / z₀)) (w : ℂ) :=
    ((Complex.contDiffAt_log hw).restrict_scalars ℝ).comp (w : ℂ)
      (contDiffAt_id.div_const z₀)
  exact (h1.contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt

/-- The set of points `w` of an open subset of the plane with `w / z₀` off the negative real
half-line is open. -/
theorem isOpen_setOf_div_mem_slitPlane (U : TopologicalSpace.Opens ℂ) (z₀ : ℂ) :
    IsOpen {w : U | (w : ℂ) / z₀ ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (continuous_subtype_val.div_const z₀)

end Log

section Punctured

/-- On the plane without the origin, the form `dz / z` is not the differential of a function. -/
theorem not_exists_hasMFDerivAt_inv :
    ¬ ∃ f : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) → ℂ,
      ∀ z, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) := by
  classical
  rintro ⟨f, hf⟩
  have hder : ∀ z : ℂ, z ≠ 0 →
      HasDerivAt (fun w : ℂ => if hw : w ≠ 0 then f ⟨w, hw⟩ else 0) z⁻¹ z := by
    intro z hz
    have h1 := hasFDerivAt_of_hasMFDerivAt_opens _ (hf ⟨z, hz⟩)
      (g' := fun w : ℂ => if hw : w ≠ 0 then f ⟨w, hw⟩ else 0) fun y =>
        dif_pos (show (y : ℂ) ≠ 0 from y.2)
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hasFDerivAt_of_restrictScalars ℝ h1 ?_
    ext w
    simp [mul_comm]
  have h0 : (∮ z in C((0 : ℂ), 1), z⁻¹) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt' fun z hz =>
      (hder z (by
        rintro rfl
        simp at hz)).hasDerivWithinAt
  have h2 := circleIntegral.integral_sub_center_inv (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [sub_zero] at h2
  rw [h0] at h2
  have h3 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  exact h3 h2.symm

/-- The plane without the origin is connected. -/
theorem preconnectedSpace_puncturedPlane :
    PreconnectedSpace (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) :=
  isPreconnected_iff_preconnectedSpace.1
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ)).isPreconnected

/-- The plane cut along the negative real half-line is connected. -/
theorem preconnectedSpace_slitPlane :
    PreconnectedSpace (⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩ : TopologicalSpace.Opens ℂ) :=
  isPreconnected_iff_preconnectedSpace.1
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected

end Punctured

end KZ
