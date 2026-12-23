/-
The reflection of the half space in a hyperplane orthogonal to the boundary, as a chart.
-/
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A negatively oriented chart of the half space

The reflection `x⁰ ↦ -x⁰` keeps the half space; as a chart it is oriented for the orientation
opposite to that of `(∂₀, ∂₁, ∂₂, ∂_y)` of the standard chart.

## Main definitions

* `KapustinWitten.HalfSpace.reflectionChart`: that chart.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace KapustinWitten.HalfSpace

/-- The reflection in the second coordinate of the model space. -/
def reflection : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).trans
    ((ContinuousLinearEquiv.piCongrRight fun i : Fin 4 =>
      if i = 1 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ).trans
        (EuclideanSpace.equiv (Fin 4) ℝ).symm)

/-- The coordinates of a reflected vector. -/
theorem reflection_apply (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    reflection v i = if i = 1 then -v i else v i := by
  show (if i = 1 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (v i) = _
  split_ifs <;> simp

/-- The reflection is its own inverse. -/
theorem reflection_reflection (v : EuclideanSpace ℝ (Fin 4)) : reflection (reflection v) = v := by
  ext i
  simp only [reflection_apply]
  split_ifs <;> simp

/-- The reflection of the half space. -/
def reflect (x : Half) : Half :=
  ⟨reflection x.1, by rw [reflection_apply, if_neg (by decide)]; exact x.2⟩

/-- The reflection is smooth. -/
theorem contMDiff_reflect : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ reflect := by
  have h : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x : Half => reflection x.1 :=
    reflection.contDiff.contMDiff.comp (𝓡∂ 4).contMDiff
  refine (contMDiffOn_univ.1 (((𝓡∂ 4).contMDiffOn_symm).comp h.contMDiffOn (s := univ)
    fun x _ => ⟨reflect x, rfl⟩)).congr fun x => ?_
  exact Subtype.ext ((𝓡∂ 4).right_inv ⟨reflect x, rfl⟩).symm

/-- The reflection as a chart. -/
def reflectionChart : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) :=
  (Homeomorph.mk ⟨reflect, reflect, fun x => Subtype.ext (reflection_reflection x.1),
      fun x => Subtype.ext (reflection_reflection x.1)⟩
    contMDiff_reflect.continuous contMDiff_reflect.continuous).toOpenPartialHomeomorph

/-- It belongs to the maximal atlas. -/
theorem reflectionChart_mem :
    reflectionChart ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half :=
  (IsManifold.mem_maximalAtlas_iff_contMDiffOn reflectionChart).2
    ⟨contMDiff_reflect.contMDiffOn, contMDiff_reflect.contMDiffOn⟩

/-- Every point with `0 ≤ y` is a coordinate point. -/
theorem mem_domain_reflectionChart {z : Coord} (hz : 0 ≤ z 3) : z ∈ domain reflectionChart := by
  simp only [domain, mem_preimage, OpenPartialHomeomorph.extend_target,
    range_modelWithCornersEuclideanHalfSpace, reflectionChart,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, univ_inter, mem_ofPred_eq,
    reorder_apply_zero, hz]

/-- The point of given coordinates. -/
theorem coe_param_reflectionChart {z : Coord} (hz : 0 ≤ z 3) :
    (param reflectionChart z).1 = reflection (reorder z) := by
  show reflection ((𝓡∂ 4).symm (reorder z)).1 = _
  refine congrArg reflection ((𝓡∂ 4).right_inv ?_)
  rw [range_modelWithCornersEuclideanHalfSpace]
  simpa [reorder_apply_zero] using hz

/-- The coordinate vectors of the chart. -/
theorem frame_reflectionChart {z : Coord} (hz : 0 ≤ z 3) (μ : Fin 4) :
    (frame reflectionChart z μ : EuclideanSpace ℝ (Fin 4)) =
      reflection (reorder (Pi.single μ 1)) := by
  have hD : z ∈ domain reflectionChart := mem_domain_reflectionChart hz
  have hd := ((contMDiffOn_param reflectionChart_mem) z hD).mdifferentiableWithinAt (by simp)
  have h : HasMFDerivWithinAt 𝓘(ℝ, Coord) (𝓡∂ 4) (param reflectionChart) (domain reflectionChart) z
      ((reorder.trans reflection : Coord ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :
        Coord →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine ⟨hd.continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact (reorder.trans reflection).hasFDerivWithinAt.congr
      (fun w hw => coe_param_reflectionChart (nonneg_of_mem_domain (by simpa using hw)))
      (coe_param_reflectionChart hz)
  rw [frame, h.mfderivWithin ((uniqueDiffOn_domain reflectionChart z hD).uniqueMDiffWithinAt)]
  rfl

/-- The chart is oriented by the reversed orientation. -/
theorem isOrientedChart_reflectionChart : IsOrientedChart (-orientation) reflectionChart := by
  refine ⟨reflectionChart_mem, fun z hz => ⟨basis.map reflection.toLinearEquiv, fun μ => ?_, ?_⟩⟩
  · refine Eq.trans (α := EuclideanSpace ℝ (Fin 4)) ?_
      (frame_reflectionChart (nonneg_of_mem_domain hz) _).symm
    exact congrArg reflection (basis_apply μ)
  · change (basis.map reflection.toLinearEquiv).orientation = -basis.orientation
    suffices h : basis.orientation ≠ (basis.map reflection.toLinearEquiv).orientation by
      rw [((basis.map reflection.toLinearEquiv).orientation_ne_iff_eq_neg basis.orientation).1 h]
      exact (neg_involutive (basis.map reflection.toLinearEquiv).orientation).symm
    intro h
    have hpos := (Basis.orientation_eq_iff_det_pos basis _).1 h
    rw [Basis.coe_map] at hpos
    have hc := basis.det_comp_basis basis (reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    replace hpos := hc ▸ hpos
    have hdet : LinearMap.det (reflection.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4)) = -1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
      have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (reflection.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
          Matrix.diagonal ![1, -1, 1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, reflection_apply]
      rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
      simp
    rw [Basis.equiv_refl, LinearEquiv.refl_toLinearMap, LinearMap.comp_id, hdet] at hpos
    norm_num at hpos

end KapustinWitten.HalfSpace

end
