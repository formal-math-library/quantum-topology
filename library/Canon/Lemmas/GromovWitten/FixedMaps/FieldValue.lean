/-
The values and the weights of vector fields at points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CurveAction
import Canon.Lemmas.GromovWitten.FixedMaps.TensorMap
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic

/-!
# Values of vector fields

A vector field has a value in the tangent line of a point.  At a zero it has a weight, its
derivative.  Both go along with holomorphic maps.

## Main definitions

* `RiemannSurface.fieldValue`: the value of a vector field at a point.

## Main results

* `RiemannSurface.fieldValue_tensorMap`: the value of the image of a vector field.
* `RiemannSurface.zeroWeight_tensorMap`: the weight of the image of a vector field.
-/

open Filter Set StableMappingClass.Moduli
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold Topology

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {k : ℤ} {t v : atlas ℂ X → ℂ → ℂ}
  {E : OpenPartialHomeomorph X Y} {x : X}

/-- The value of a vector field at the point `x`, in the chart there. -/
def fieldValue (x : X) : (atlas ℂ X → ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of a tensor along a map, at a given point. -/
theorem tensorAlong_of_eq {J : ℂ → X} {z : ℂ} (h : J z = x) : tensorAlong k J t z =
    t ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) * deriv (chartAt ℂ x ∘ J) z ^ k := by
  subst h
  rfl

/-- The inverse of `E` in the charts at `E x` and `x`. -/
def chartInverse (E : OpenPartialHomeomorph X Y) (x : X) : ℂ → ℂ :=
  chartAt ℂ x ∘ E.symm ∘ (chartAt ℂ (E x)).symm

/-- The image of a tensor at the image of a point. -/
theorem tensorMap_apply_chartAt (hx : x ∈ E.source) (t : atlas ℂ X → ℂ → ℂ) :
    tensorMap k E t ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩ (chartAt ℂ (E x) (E x)) =
      t ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) *
        deriv (chartInverse E x) (chartAt ℂ (E x) (E x)) ^ k := by
  have h1 : (chartAt ℂ (E x)).symm (chartAt ℂ (E x) (E x)) = E x :=
    (chartAt ℂ (E x)).left_inv (mem_chart_source ℂ _)
  rw [tensorMap, indicator_of_mem]
  · exact tensorAlong_of_eq (by rw [Function.comp_apply, h1, E.left_inv hx])
  · exact ⟨mem_chart_target ℂ _, by rw [mem_preimage, h1]; exact E.map_source hx⟩

variable [RiemannSurface X] [RiemannSurface Y]

/-- It is holomorphic, with nonzero derivative. -/
theorem analyticAt_chartInverse (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hx : x ∈ E.source) : AnalyticAt ℂ (chartInverse E x) (chartAt ℂ (E x) (E x)) ∧
      deriv (chartInverse E x) (chartAt ℂ (E x) (E x)) ≠ 0 ∧
        chartInverse E x (chartAt ℂ (E x) (E x)) = chartAt ℂ x x := by
  set f : atlas ℂ Y := ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩
  set χ : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hf : E x ∈ f.1.source := mem_chart_source ℂ _
  have h1 : (E.symm ∘ f.1.symm) (f.1 (E x)) = x := by
    rw [Function.comp_apply, f.1.left_inv hf, E.left_inv hx]
  have hz : f.1 (E x) ∈ f.1.target ∩ f.1.symm ⁻¹' E.target :=
    ⟨f.1.map_source hf, by rw [mem_preimage, f.1.left_inv hf]; exact E.map_source hx⟩
  have hU := isOpen_tensorMap_domain (f := f) (E := E)
  have hJ := fun w hw => mdifferentiableAt_tensorMap_domain (f := f) (z := w) hE hw
  have hi : InjOn (E.symm ∘ f.1.symm) (f.1.target ∩ f.1.symm ⁻¹' E.target) := fun w hw w' hw' h =>
    f.1.symm.injOn hw.1 hw'.1 (E.symm.injOn hw.2 hw'.2 h)
  have hχ : (E.symm ∘ f.1.symm) (f.1 (E x)) ∈ χ.1.source := h1.symm ▸ mem_chart_source ℂ x
  exact ⟨analyticAt_chart_comp (eventually_of_mem (hU.mem_nhds hz) hJ) hχ,
    deriv_chart_comp_ne_zero hU hz hJ hi hχ, congrArg χ.1 h1⟩

/-- The differential of `E` is the inverse of this derivative. -/
theorem curveDeriv_eq_mul_inv (hE : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E x)
    (hE' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target) (hx : x ∈ E.source) (w : ℂ) :
    curveDeriv E x w = w * (deriv (chartInverse E x) (chartAt ℂ (E x) (E x)))⁻¹ := by
  obtain ⟨ha, -, -⟩ := analyticAt_chartInverse hE' hx
  have hinv : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  set φ := chartAt ℂ (E x) ∘ E ∘ (chartAt ℂ x).symm with hφ
  have h0 : φ (chartAt ℂ x x) = chartAt ℂ (E x) (E x) := congrArg (chartAt ℂ (E x) ∘ E) hinv
  have h1 : DifferentiableAt ℂ φ (chartAt ℂ x x) := differentiableAt_chart_comp
    (J := E ∘ (chartAt ℂ x).symm) (e := ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩)
    (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ (by rwa [hinv]) (mdifferentiableAt_atlas_symm
      (chart_mem_atlas ℂ x) (mem_chart_target ℂ x)))
    (by rw [Function.comp_apply, hinv]; exact mem_chart_source ℂ (E x))
  have h2 : chartInverse E x ∘ φ =ᶠ[𝓝 (chartAt ℂ x x)] id := by
    have hc := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    rw [ContinuousAt, hinv] at hc
    filter_upwards [hc.eventually ((E.continuousAt hx).eventually_mem
        ((chartAt ℂ (E x)).open_source.mem_nhds (mem_chart_source ℂ (E x)))),
      hc.eventually_mem (E.open_source.mem_nhds hx),
      (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw hw' hw''
    simp only [chartInverse, hφ, Function.comp_apply, id]
    rw [(chartAt ℂ (E x)).left_inv hw, E.left_inv hw', (chartAt ℂ x).right_inv hw'']
  have h3 := deriv_comp (h₂ := chartInverse E x) (chartAt ℂ x x)
    (by rw [h0]; exact ha.differentiableAt) h1
  rw [h2.deriv_eq, deriv_id, h0] at h3
  rw [← eq_inv_of_mul_eq_one_right h3.symm, curveDeriv, hE.mfderiv]
  simp [writtenInExtChartAt, extChartAt, fderivWithin_univ, fderiv_eq_smul_deriv, hφ,
    Function.comp_def]

/-- **The value of the image** of a vector field is the image of its value. -/
theorem fieldValue_tensorMap (hE : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E x)
    (hE' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target) (hx : x ∈ E.source)
    (v : atlas ℂ X → ℂ → ℂ) :
    fieldValue (E x) (tensorMap (-1) E v) = curveDeriv E x (fieldValue x v) := by
  rw [curveDeriv_eq_mul_inv hE hE' hx, ← zpow_neg_one]
  exact tensorMap_apply_chartAt hx v

/-- The weight of a vector field at a zero goes along with holomorphic maps. -/
theorem zeroWeight_tensorMap (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hx : x ∈ E.source) (hv : v ∈ vectorFields X) (h0 : fieldValue x v = 0) :
    zeroWeight (tensorMap (-1) E v) (E x) = zeroWeight v x := by
  obtain ⟨ha, hne, hval⟩ := analyticAt_chartInverse hE hx
  have h1 : tensorMap (-1) E v ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩ =ᶠ[𝓝 (chartAt ℂ (E x)
      (E x))] fun w => v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartInverse E x w) *
        deriv (chartInverse E x) w ^ (-1 : ℤ) := by
    have hf : (chartAt ℂ (E x)).symm (chartAt ℂ (E x) (E x)) = E x :=
      (chartAt ℂ (E x)).left_inv (mem_chart_source ℂ _)
    have hz : chartAt ℂ (E x) (E x) ∈ (chartAt ℂ (E x)).target ∩ (chartAt ℂ (E x)).symm
        ⁻¹' E.target :=
      ⟨mem_chart_target ℂ _, by rw [mem_preimage, hf]; exact E.map_source hx⟩
    have hU := (isOpen_tensorMap_domain (f := ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩)
      (E := E)).mem_nhds hz
    have hJ := fun w hw => mdifferentiableAt_tensorMap_domain
      (f := ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩) (z := w) hE hw
    refine EventuallyEq.trans (eventually_of_mem hU fun w hw => indicator_of_mem hw _)
      (tensorAlong_eventuallyEq (e := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩)
        (Eventually.of_forall (isTensorAt_of_mem_vectorFields hv)) (eventually_of_mem hU hJ) ?_)
    rw [Function.comp_apply, hf, E.left_inv hx]
    exact mem_chart_source ℂ x
  have hvd := differentiableAt_of_mem_vectorFields hv (e := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩)
    (mem_chart_source ℂ x)
  rw [← hval] at hvd
  have h2 := (hvd.hasDerivAt.comp _ ha.differentiableAt.hasDerivAt).mul
    ((hasDerivAt_zpow (-1) _ (Or.inl hne)).comp _ ha.deriv.differentiableAt.hasDerivAt)
  have h3 : v ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartInverse E x (chartAt ℂ (E x) (E x))) =
      0 := by
    rw [hval]
    exact h0
  rw [zeroWeight, h1.deriv_eq]
  refine h2.deriv.trans ?_
  simp only [Function.comp_apply, h3, zero_mul, add_zero, zpow_neg_one]
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one, hval]
  rfl

end RiemannSurface
