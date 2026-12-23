/-
Smoothness of maps into a complete space isometrically embedded in another one.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Smoothness into an isometrically embedded space

A map from a finite-dimensional space to a Banach space `G` is smooth as soon as its composite
with a linear isometry of `G` into another space is: the derivatives of the composite are limits
of difference quotients, so they lie in the closed image.

## Main results

* `FurtherTheory.Faithful.fderiv_mem_of_eventually_mem`: derivatives stay in closed subspaces.
* `FurtherTheory.Faithful.contDiffOn_of_linearIsometry_comp`: smoothness.
* `FurtherTheory.Faithful.contDiffOn_clm_of_linearIsometry_comp`: smoothness of operators.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a map into a closed subspace has values in the subspace. -/
theorem fderiv_mem_of_eventually_mem {p : Submodule ℝ E} (hp : IsClosed (p : Set E)) {f : Y → E}
    {y : Y} (hf : ∀ᶠ z in 𝓝 y, f z ∈ p) (v : Y) : fderiv ℝ f y v ∈ p := by
  by_cases hd : DifferentiableAt ℝ f y
  · have hl : HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have h2 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => y + t • v := by fun_prop
      simpa using this.tendsto 0
    refine hp.mem_of_tendsto hl.tendsto_slope ?_
    filter_upwards [nhdsWithin_le_nhds (ht.eventually hf)] with t h
    rw [slope_def_module]
    refine p.smul_mem _ (p.sub_mem h ?_)
    simpa using hf.self_of_nhds
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- A map into a complete space is smooth when its composite with a linear isometry is. -/
theorem contDiffOn_of_linearIsometry_comp [FiniteDimensional ℝ Y] {O : Set Y} (hO : IsOpen O)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (ι : G →ₗᵢ[ℝ] E)
    {f : Y → G} (hf : ContDiffOn ℝ ∞ (fun y => ι (f y)) O) : ContDiffOn ℝ ∞ f O := by
  have hp : IsClosed (LinearMap.range ι.toLinearMap : Set E) := by
    rw [LinearMap.coe_range]
    exact ι.isometry.isClosedEmbedding.isClosed_range
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing f with
  | zero =>
    exact contDiffOn_zero.2 (ι.isometry.isEmbedding.continuousOn_iff.2 hf.continuousOn)
  | succ n ih =>
    set b := Module.finBasis ℝ Y
    choose d hd using fun (i : Fin (Module.finrank ℝ Y)) (y : Y) =>
      fderiv_mem_of_eventually_mem hp (f := fun y => ι (f y)) (y := y)
        (Eventually.of_forall fun z => ⟨f z, rfl⟩) (b i)
    have hds : ∀ i, ContDiffOn ℝ n (d i) O := fun i => ih (by
      simp only [show ∀ y, ι (d i y) = fderiv ℝ (fun y => ι (f y)) y (b i) from hd i]
      exact (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const)
    let D : Y → Y →L[ℝ] G := fun y => ∑ i,
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (d i y)
    have hD : ∀ y v, ι (D y v) = fderiv ℝ (fun y => ι (f y)) y v := fun y v => by
      have h : fderiv ℝ (fun y => ι (f y)) y v =
          ∑ i, b.repr v i • fderiv ℝ (fun y => ι (f y)) y (b i) := by
        conv_lhs => rw [← b.sum_repr v, map_sum]
        simp only [map_smul]
      rw [h]
      simp [D, ← hd]
    have hder : ∀ y ∈ O, HasFDerivAt f (D y) y := fun y hy => by
      have h := ((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO] at h ⊢
      refine Asymptotics.IsLittleO.of_norm_left (h.norm_left.congr_left fun z => ?_)
      rw [← hD, ← map_sub, ← map_sub, ι.norm_map]
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hO]
    exact ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt, by simp,
      (ContDiffOn.sum fun i _ => (contDiffOn_const (c := LinearMap.toContinuousLinearMap
        (b.coord i))).smulRight (hds i)).congr fun y hy => (hder y hy).fderiv⟩

/-- A family of operators into a complete space is smooth when its composite with a linear
isometry is. -/
theorem contDiffOn_clm_of_linearIsometry_comp [FiniteDimensional ℝ Y] {O : Set Y} (hO : IsOpen O)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (ι : G →ₗᵢ[ℝ] E)
    {f : Y → F →L[ℝ] G} (hf : ContDiffOn ℝ ∞ (fun y => ι.toContinuousLinearMap ∘L f y) O) :
    ContDiffOn ℝ ∞ f O :=
  contDiffOn_of_linearIsometry_comp hO
    (ι.postcomp : (F →L[ℝ] G) →ₗᵢ[ℝ] F →L[ℝ] E) hf

end FurtherTheory.Faithful

end
