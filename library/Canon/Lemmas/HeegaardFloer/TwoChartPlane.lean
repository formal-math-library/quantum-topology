/-
The plane with the two charts `z` and `z̄`: a manifold whose preferred charts change from point
to point.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic

/-!
# The plane with two charts

The complex plane with the atlas of the two charts `z` and `z̄`, the preferred chart at a point
being `z̄` when the imaginary part of the point is irrational.  The tangent spaces at two points
are then identified with the model through different charts, and the coefficients of a smooth
tensor field in the preferred charts are in general nowhere continuous.  The derivatives of the
charts are the coordinate changes between the preferred charts.
-/

namespace HeegaardFloer

open scoped Manifold Topology ContDiff

/-- The complex plane with the two charts `z` and `z̄`: the preferred chart at a point is `z̄`
when the imaginary part of the point is irrational, and `z` otherwise. -/
def TwoChartPlane : Type := ℂ

namespace TwoChartPlane

/-- The plane with two charts carries the topology of the complex plane. -/
instance : TopologicalSpace TwoChartPlane := inferInstanceAs (TopologicalSpace ℂ)

/-- The identity map of the plane, the chart `z`. -/
noncomputable def toComplex : TwoChartPlane ≃ₜ ℂ := Homeomorph.refl ℂ

open scoped Classical in
/-- The coordinate change from the chart `z` to the preferred chart at the point `x`: the complex
conjugation when the imaginary part of `x` is irrational, and the identity otherwise. -/
noncomputable def coord (x : TwoChartPlane) : ℂ ≃L[ℝ] ℂ :=
  if Irrational (toComplex x).im then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

/-- The charts of the plane with two charts: the preferred chart at `x` is the chart `z` followed by
the coordinate change `coord x`. -/
noncomputable instance : ChartedSpace ℂ TwoChartPlane where
  atlas := Set.range fun x : TwoChartPlane =>
    (toComplex.trans (coord x).toHomeomorph).toOpenPartialHomeomorph
  chartAt x := (toComplex.trans (coord x).toHomeomorph).toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := Set.mem_range_self x

/-- The two charts `z` and `z̄` are smoothly compatible, their coordinate changes being real
linear: the plane with two charts is a smooth manifold. -/
instance : IsManifold 𝓘(ℝ, ℂ) ∞ TwoChartPlane := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ TwoChartPlane fun e e' he he' => ?_
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  exact ((coord y).contDiff.comp (coord x).symm.contDiff).contDiffOn

/-- The preferred chart at `x` sends a point `y` to `coord x (toComplex y)`. -/
theorem extChartAt_apply (x y : TwoChartPlane) :
    extChartAt 𝓘(ℝ, ℂ) x y = coord x (toComplex y) := rfl

/-- The inverse of the preferred chart at `x` sends `z` to the point `toComplex.symm ((coord x).symm
z)`. -/
theorem extChartAt_symm_apply (x : TwoChartPlane) (z : ℂ) :
    (extChartAt 𝓘(ℝ, ℂ) x).symm z = toComplex.symm ((coord x).symm z) := rfl

/-- The target of the preferred chart at a point is the whole plane. -/
theorem extChartAt_target (x : TwoChartPlane) : (extChartAt 𝓘(ℝ, ℂ) x).target = Set.univ := by
  have h : chartAt ℂ x = (toComplex.trans (coord x).toHomeomorph).toOpenPartialHomeomorph := rfl
  simp [extChartAt, h]

/-- The derivative of the chart at `x₀`, at the point `y`: the coordinate change from the
preferred chart at `y` to the chart at `x₀`. -/
theorem mfderiv_extChartAt (x₀ y : TwoChartPlane) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀) y =
      (coord x₀ : ℂ →L[ℝ] ℂ).comp ((coord y).symm : ℂ →L[ℝ] ℂ) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨((coord x₀).continuous.comp toComplex.continuous).continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) y (extChartAt 𝓘(ℝ, ℂ) x₀) =
      ⇑((coord x₀ : ℂ →L[ℝ] ℂ).comp ((coord y).symm : ℂ →L[ℝ] ℂ)) := by
    funext z
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq, extChartAt_apply, extChartAt_symm_apply]
    rfl
  rw [h]
  exact ContinuousLinearMap.hasFDerivWithinAt _

/-- The derivative of the inverse of the chart at `x₀`, at the point `z` of the model: the
coordinate change from the chart at `x₀` to the preferred chart at the point of coordinate
`z`. -/
theorem mfderiv_extChartAt_symm (x₀ : TwoChartPlane) (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm z =
      (coord ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) : ℂ →L[ℝ] ℂ).comp
        ((coord x₀).symm : ℂ →L[ℝ] ℂ) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨(toComplex.symm.continuous.comp (coord x₀).symm.continuous).continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (extChartAt 𝓘(ℝ, ℂ) x₀).symm =
      ⇑((coord ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) : ℂ →L[ℝ] ℂ).comp
        ((coord x₀).symm : ℂ →L[ℝ] ℂ)) := by
    funext w
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq, extChartAt_apply, extChartAt_symm_apply]
    rfl
  rw [h]
  exact ContinuousLinearMap.hasFDerivWithinAt _

/-- Multiplication by `i`, as a real linear endomorphism of the plane. -/
noncomputable def timesI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

/-- The map `timesI` sends `v` to `Complex.I * v`. -/
theorem timesI_apply (v : ℂ) : timesI v = Complex.I * v := rfl

/-- At a point `x` with irrational imaginary part, the coordinate change `coord x` is the complex
conjugation. -/
theorem coord_of_irrational {x : TwoChartPlane} (h : Irrational (toComplex x).im) :
    coord x = Complex.conjCLE := if_pos h

/-- At a point `x` whose imaginary part is not irrational, the coordinate change `coord x` is the
identity. -/
theorem coord_of_not_irrational {x : TwoChartPlane} (h : ¬ Irrational (toComplex x).im) :
    coord x = ContinuousLinearEquiv.refl ℝ ℂ := if_neg h

/-- The endomorphism that is the multiplication by `i` in the chart `z`, written in the
preferred chart at a point where this chart is `z̄`: the multiplication by `-i`. -/
theorem coord_comp_timesI_of_irrational {x : TwoChartPlane} (h : Irrational (toComplex x).im) :
    (coord x : ℂ →L[ℝ] ℂ).comp (timesI.comp ((coord x).symm : ℂ →L[ℝ] ℂ)) = -timesI := by
  rw [coord_of_irrational h]
  ext v
  have hv : Complex.conjCLE.symm v = (starRingEnd ℂ) v :=
    Complex.conjCLE.symm_apply_eq.mpr (by simp)
  simp [timesI_apply, hv]

/-- The endomorphism that is the multiplication by `i` in the chart `z`, written in the
preferred chart at a point where this chart is `z`: the multiplication by `i`. -/
theorem coord_comp_timesI_of_not_irrational {x : TwoChartPlane}
    (h : ¬ Irrational (toComplex x).im) :
    (coord x : ℂ →L[ℝ] ℂ).comp (timesI.comp ((coord x).symm : ℂ →L[ℝ] ℂ)) = timesI := by
  rw [coord_of_not_irrational h]
  ext v
  simp

/-- The family of endomorphisms of the tangent spaces of the plane with two charts that is
`((1 + s^(n + 1)) / (n + 1)) · i` in the chart `z`, written at every point in the preferred
chart of the point. -/
noncomputable def powI (n : ℕ) (s : ℝ) (x : TwoChartPlane) : ℂ →L[ℝ] ℂ :=
  ((1 + s ^ (n + 1)) / ((n : ℝ) + 1)) •
    (coord x : ℂ →L[ℝ] ℂ).comp (timesI.comp ((coord x).symm : ℂ →L[ℝ] ℂ))

/-- At a point whose preferred chart is `z̄`, the endomorphism `powI n s` is
`-((1 + s^(n + 1)) / (n + 1)) · i`. -/
theorem powI_of_irrational (n : ℕ) (s : ℝ) {x : TwoChartPlane} (h : Irrational (toComplex x).im) :
    powI n s x = ((1 + s ^ (n + 1)) / ((n : ℝ) + 1)) • (-timesI) := by
  unfold powI
  rw [coord_comp_timesI_of_irrational h]

/-- At a point whose preferred chart is `z`, the endomorphism `powI n s` is
`((1 + s^(n + 1)) / (n + 1)) · i`. -/
theorem powI_of_not_irrational (n : ℕ) (s : ℝ) {x : TwoChartPlane}
    (h : ¬ Irrational (toComplex x).im) :
    powI n s x = ((1 + s ^ (n + 1)) / ((n : ℝ) + 1)) • timesI := by
  unfold powI
  rw [coord_comp_timesI_of_not_irrational h]

/-- The preferred chart at the point of coordinate `w` in the chart at `x₀` is `z̄` exactly when
the imaginary part of `w` is irrational. -/
theorem irrational_im_coord_symm (x₀ : TwoChartPlane) (w : ℂ) :
    Irrational (toComplex (toComplex.symm ((coord x₀).symm w))).im ↔ Irrational w.im := by
  rw [Homeomorph.apply_symm_apply]
  by_cases h : Irrational (toComplex x₀).im
  · rw [coord_of_irrational h]
    have hw : Complex.conjCLE.symm w = (starRingEnd ℂ) w :=
      Complex.conjCLE.symm_apply_eq.mpr (by simp)
    rw [hw, Complex.conj_im, irrational_neg_iff]
  · rw [coord_of_not_irrational h]
    rfl

end TwoChartPlane
end HeegaardFloer
