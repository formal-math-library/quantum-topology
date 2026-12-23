/-
Smooth maps of a Riemann surface into a sphere with injective derivative, read in charts.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.CliffordSurface
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth maps of a Riemann surface into a sphere, read in charts

A map `ι` of a Riemann surface `S` into the unit sphere of a Euclidean space is smooth with
injective derivative as soon as, read in the chart of `S` at each point, its coordinates are a
smooth map `G` of the plane, and the chart is the restriction to the image of a differentiable map
`P` of the Euclidean space: then `P ∘ G` is the identity near the point, so that the derivative of
`G` is injective.

## Main results

* `HeegaardFloer.SmoothEmbedding.isManifold_real`: a complex manifold of dimension one is a
  smooth real manifold.
* `HeegaardFloer.SmoothEmbedding.contMDiff_and_injective_mfderiv`: the criterion above.
* `HeegaardFloer.SmoothEmbedding.mfderiv_comp_ne_zero_of_injective`,
  `HeegaardFloer.SmoothEmbedding.deriv_chartAt_eq_zero_of_mfderiv_eq_zero`,
  `HeegaardFloer.SmoothEmbedding.mfderiv_eq_zero_of_fderiv_coe_eq_zero`: a map with injective
  derivative stops no curve, with the velocity of a closed curve read in a chart and the
  derivative of a curve on a sphere read in the ambient space.
* `HeegaardFloer.AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq`,
  `HeegaardFloer.AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq_turn`: the maps
  `(u, v) ↦ (u, v) / √2` and `(u, v) ↦ (v, u⁻¹) / √2` of the torus of two angles into the unit
  sphere of `ℝ⁴` are smooth with injective derivative.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter

namespace HeegaardFloer

namespace SmoothEmbedding

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map of a Riemann surface into a normed space which, read in the chart at the point `x`, is
a smooth map of the plane near the image of `x`, is smooth at `x`. -/
theorem contMDiffAt_of_eventuallyEq {f : S → E} {x : S} {G : ℂ → E} (hf : ContinuousAt f x)
    (hG : ContDiffAt ℝ ∞ G (chartAt ℂ x x))
    (h : ∀ᶠ z in 𝓝 (chartAt ℂ x x), f ((chartAt ℂ x).symm z) = G z) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨hf, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  exact hG.congr_of_eventuallyEq h

/-- The derivative at the point `x` of a map of a Riemann surface into a normed space which,
read in the chart at `x`, is a map `G` of the plane near the image of `x`, is the derivative of
`G` there. -/
theorem hasMFDerivAt_of_eventuallyEq {f : S → E} {x : S} {G : ℂ → E} {G' : ℂ →L[ℝ] E}
    (hf : ContinuousAt f x) (hG : HasFDerivAt G G' (chartAt ℂ x x))
    (h : ∀ᶠ z in 𝓝 (chartAt ℂ x x), f ((chartAt ℂ x).symm z) = G z) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f x G' := by
  refine ⟨hf, ?_⟩
  have h' : HasFDerivAt (f ∘ (chartAt ℂ x).symm) G' (chartAt ℂ x x) :=
    hG.congr_of_eventuallyEq h
  exact h'.hasFDerivWithinAt

/-- A differentiable map of the plane with a differentiable left inverse near a point has an
injective derivative there. -/
theorem injective_fderiv_of_leftInverse {G : ℂ → E} {P : E → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℝ G z) (hP : DifferentiableAt ℝ P (G z))
    (h : ∀ᶠ w in 𝓝 z, P (G w) = w) : Function.Injective (fderiv ℝ G z) := by
  have h1 : HasFDerivAt (P ∘ G) ((fderiv ℝ P (G z)).comp (fderiv ℝ G z)) z :=
    hP.hasFDerivAt.comp z hG.hasFDerivAt
  have h2 : HasFDerivAt (P ∘ G) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq h
  have h3 := h1.unique h2
  intro v v' hv
  have hv1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h3
  have hv2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v') h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv1 hv2
  rw [← hv1, ← hv2, hv]

/-- If the derivative of the curve `θ ↦ c (exp (i θ))` of a Riemann surface vanishes at `θ₀`,
then the velocity of the closed curve `c` at the parameter `exp (i θ₀)`, in the chart at its
point, is zero. -/
theorem deriv_chartAt_eq_zero_of_mfderiv_eq_zero {c : Circle → S} {θ₀ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (Circle.exp θ)) θ₀)
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (Circle.exp θ)) θ₀ = 0) :
    deriv (fun θ : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp θ₀ * Circle.exp θ))) 0 =
      0 := by
  have h1 : (fun θ : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp θ₀ * Circle.exp θ))) =
      fun θ : ℝ => (fun t : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp t))) (θ₀ + θ) :=
    funext fun θ => congrArg (fun u => chartAt ℂ (c (Circle.exp θ₀)) (c u))
      (Circle.exp_add θ₀ θ).symm
  have h2 : fderiv ℝ (fun t : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp t))) θ₀ = 0 := by
    have h3 := hc.mfderiv.symm.trans h
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, id] at h3
    exact h3
  have h4 := deriv_comp_const_add
    (fun t : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp t))) θ₀ 0
  rw [h1, h4, add_zero, ← fderiv_apply_one_eq_deriv, h2]
  rfl

/-- A map of a Riemann surface into a manifold, differentiable with injective derivative at a
point of a curve, sends the curve to a curve with non-zero derivative there when the curve has a
non-zero derivative. -/
theorem mfderiv_comp_ne_zero_of_injective {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : S → M} {γ : ℝ → S} {θ : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f (γ θ)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ θ)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I f (γ θ)))
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ θ ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I (f ∘ γ) θ ≠ 0 := by
  intro h0
  rw [mfderiv_comp θ hf hγ] at h0
  refine h (ContinuousLinearMap.ext fun v => hinj ?_)
  have h1 := congrArg (fun L => L v) h0
  simpa using h1

/-- A complex manifold of dimension one is a smooth real manifold of dimension two. -/
theorem isManifold_real (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] : IsManifold 𝓘(ℝ, ℂ) ∞ S := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ S fun e e' he he' => ?_
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible he he'
  exact (ContDiffOn.restrict_scalars ℝ (mem_groupoid_of_pregroupoid.1 h).1).of_le le_top

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fact (finrank ℝ F = n + 1)]

/-- A map into the unit sphere which is smooth as a map into the ambient space is smooth. -/
theorem contMDiff_sphere [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → sphere (0 : F) 1}
    (h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ fun p => (ι p : F)) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 n) ∞ ι :=
  h.codRestrict_sphere fun p => (ι p).2

/-- A differentiable map into the unit sphere whose derivative as a map into the ambient space
is injective has an injective derivative. -/
theorem injective_mfderiv_sphere {ι : S → sphere (0 : F) 1} {x : S}
    (hι : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 n) ι x)
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (fun p => (ι p : F)) x)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 n) ι x) := by
  have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) ((↑) : sphere (0 : F) 1 → F) (ι x) :=
    (contMDiff_coe_sphere (m := ∞) (ι x)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hc hι
  have h2 : (fun p => (ι p : F)) = ((↑) : sphere (0 : F) 1 → F) ∘ ι := rfl
  rw [h2, h1] at h
  exact Function.Injective.of_comp h

/-- **A smooth map with injective derivative, read in charts.** Let `ι` be a continuous map of a
Riemann surface `S` into the unit sphere of `F`. If, for every point `x` of `S`, the map `ι` read
in the chart at `x` is a smooth map `G x` of the plane near the image of `x`, and the chart at
`x` is, near `x`, the map `ι` followed by a map `P x` of `F` which is differentiable at `ι x`,
then `ι` is smooth and its derivative is injective at every point. -/
theorem contMDiff_and_injective_mfderiv [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → sphere (0 : F) 1}
    (hι : Continuous ι) (G : S → ℂ → F) (P : S → F → ℂ)
    (hG : ∀ x, ContDiffAt ℝ ∞ (G x) (chartAt ℂ x x))
    (hGι : ∀ x, ∀ᶠ z in 𝓝 (chartAt ℂ x x), (ι ((chartAt ℂ x).symm z) : F) = G x z)
    (hP : ∀ x, DifferentiableAt ℝ (P x) (ι x))
    (hPι : ∀ x, ∀ᶠ y in 𝓝 x, P x (ι y) = chartAt ℂ x y) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 n) ∞ ι ∧ ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 n) ι x) := by
  have hcoe : Continuous fun p => (ι p : F) := continuous_subtype_val.comp hι
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 n) ∞ ι := contMDiff_sphere fun x =>
    contMDiffAt_of_eventuallyEq hcoe.continuousAt (hG x) (hGι x)
  refine ⟨hs, fun x => injective_mfderiv_sphere ((hs x).mdifferentiableAt (by simp)) ?_⟩
  have hd : DifferentiableAt ℝ (G x) (chartAt ℂ x x) := (hG x).differentiableAt (by simp)
  have hx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hGx : G x (chartAt ℂ x x) = ι x := by
    rw [← (hGι x).self_of_nhds, hx]
  have hc : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    have h := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    rw [ContinuousAt, hx] at h
    exact h
  have key : Function.Injective (fderiv ℝ (G x) (chartAt ℂ x x)) := by
    refine injective_fderiv_of_leftInverse hd (by rw [hGx]; exact hP x) ?_
    filter_upwards [hGι x, hc.eventually (hPι x), (chartAt ℂ x).eventually_right_inverse
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z h1 h2 h3
    rw [← h1, h2, h3]
  rw [(hasMFDerivAt_of_eventuallyEq hcoe.continuousAt hd.hasFDerivAt (hGι x)).mfderiv]
  exact key

/-- A curve into the unit sphere whose derivative as a curve of the ambient space vanishes at a
parameter has derivative zero there. -/
theorem mfderiv_eq_zero_of_fderiv_coe_eq_zero {κ : ℝ → sphere (0 : F) 1} {θ : ℝ}
    (h : fderiv ℝ (fun t => (κ t : F)) θ = 0) : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) κ θ = 0 := by
  by_cases hκ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) κ θ
  · have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) ((↑) : sphere (0 : F) 1 → F) (κ θ) :=
      (contMDiff_coe_sphere (m := ∞) (κ θ)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp θ hc hκ
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (((↑) : sphere (0 : F) 1 → F) ∘ κ) θ = 0 := by
      rw [mfderiv_eq_fderiv]
      exact h
    rw [h2] at h1
    have hinj : Function.Injective
        (mfderiv (𝓡 n) 𝓘(ℝ, F) ((↑) : sphere (0 : F) 1 → F) (κ θ)) := by
      have h3 := injective_mvfderiv_subtypeVal_sphere (n := n) (κ θ)
      rw [mvfderiv, ContinuousLinearMap.coe_comp] at h3
      exact Function.Injective.of_comp h3
    refine ContinuousLinearMap.ext fun v => hinj ?_
    have h4 := congrArg (fun L => L v) h1
    simpa using h4.symm
  · exact mfderiv_zero_of_not_mdifferentiableAt hκ

/-- A vector of `ℝ⁴` whose four coordinates are smooth functions is a smooth function. -/
theorem contDiff_vec4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ fun x => (!₂[f₀ x, f₁ x, f₂ x, f₃ x] : EuclideanSpace ℝ (Fin 4)) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- Each coordinate of `ℝ⁴` is a differentiable function. -/
theorem differentiable_coord (i : Fin 4) :
    Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) => e i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiable

/-- The complex number with differentiable real and imaginary parts is differentiable. -/
theorem differentiable_ofReal_add_ofReal_mul_I {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b : X → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    Differentiable ℝ fun e => ((a e : ℝ) : ℂ) + ((b e : ℝ) : ℂ) * Complex.I :=
  (Complex.ofRealCLM.differentiable.comp ha).add
    ((Complex.ofRealCLM.differentiable.comp hb).mul_const _)

end SmoothEmbedding

namespace AngleTorus

/-- A continuous map `ι` of the torus of two angles into the unit sphere of `ℝ⁴` which sends the
point of angles `u`, `v` to `L (u, v)`, for a smooth map `L` of `ℂ²` with a differentiable left
inverse `L'` on the pairs of unit complex numbers, is smooth with injective derivative. -/
theorem contMDiff_and_injective_mfderiv
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hι : Continuous ι)
    {L : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {L' : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ}
    (hL : ContDiff ℝ ∞ L) (hL' : Differentiable ℝ L')
    (hιL : ∀ u v : Circle, (ι (mk u v) : EuclideanSpace ℝ (Fin 4)) = L ((u : ℂ), (v : ℂ)))
    (hLL' : ∀ u v : Circle, L' (L ((u : ℂ), (v : ℂ))) = ((u : ℂ), (v : ℂ))) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι ∧ ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x) := by
  have := SmoothEmbedding.isManifold_real AngleTorus
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hL'ι : ∀ y : AngleTorus, L' (ι y) = ((y.1 : ℂ), (y.2 : ℂ)) := fun y => by
    have h := hLL' y.1 y.2
    rw [← hιL] at h
    exact h
  refine SmoothEmbedding.contMDiff_and_injective_mfderiv hι
    (fun p z => L ((p.1 : ℂ) * Complex.exp ((z.re : ℂ) * Complex.I),
      (p.2 : ℂ) * Complex.exp ((z.im : ℂ) * Complex.I)))
    (fun p e => ((Complex.log ((L' e).1 / (p.1 : ℂ))).im : ℂ) +
      ((Complex.log ((L' e).2 / (p.2 : ℂ))).im : ℂ) * Complex.I)
    (fun p => ?_) (fun p => Eventually.of_forall fun z => ?_) (fun p => ?_)
    (fun p => Eventually.of_forall fun y => ?_)
  · have hre : ContDiff ℝ ∞ fun z : ℂ => ((z.re : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ fun z : ℂ => ((z.im : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
    exact (hL.comp ((contDiff_const.mul (Complex.contDiff_exp.comp (hre.mul contDiff_const))).prodMk
      (contDiff_const.mul (Complex.contDiff_exp.comp (him.mul contDiff_const))))).contDiffAt
  · change (ι (mk (p.1 * Circle.exp z.re) (p.2 * Circle.exp z.im)) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [hιL, Circle.coe_mul, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
  · have h1 : ((L' (ι p)).1 / (p.1 : ℂ)) ∈ Complex.slitPlane := by
      rw [hL'ι, div_self (Circle.coe_ne_zero _)]
      exact Complex.one_mem_slitPlane
    have h2 : ((L' (ι p)).2 / (p.2 : ℂ)) ∈ Complex.slitPlane := by
      rw [hL'ι, div_self (Circle.coe_ne_zero _)]
      exact Complex.one_mem_slitPlane
    have d1 : DifferentiableAt ℝ (fun e => (L' e).1 / (p.1 : ℂ)) (ι p) := by fun_prop
    have d2 : DifferentiableAt ℝ (fun e => (L' e).2 / (p.2 : ℂ)) (ι p) := by fun_prop
    have l1 : DifferentiableAt ℝ (fun e => Complex.log ((L' e).1 / (p.1 : ℂ))) (ι p) :=
      DifferentiableAt.comp (g := Complex.log) (f := fun e => (L' e).1 / (p.1 : ℂ)) _
        (Complex.hasStrictFDerivAt_log_real h1).differentiableAt d1
    have l2 : DifferentiableAt ℝ (fun e => Complex.log ((L' e).2 / (p.2 : ℂ))) (ι p) :=
      DifferentiableAt.comp (g := Complex.log) (f := fun e => (L' e).2 / (p.2 : ℂ)) _
        (Complex.hasStrictFDerivAt_log_real h2).differentiableAt d2
    exact (Complex.ofRealCLM.differentiableAt.comp _
      (Complex.imCLM.differentiableAt.comp _ l1)).add
      ((Complex.ofRealCLM.differentiableAt.comp _
        (Complex.imCLM.differentiableAt.comp _ l2)).mul_const _)
  · change _ = chart p y
    rw [hL'ι, chart_apply, angleChart_apply, angleChart_apply, Complex.log_im, Complex.log_im,
      Circle.coe_div, Circle.coe_div]

/-- The map `(u, v) ↦ (u, v) / √2` of the torus of two angles into the unit sphere of `ℝ⁴` is
smooth, and its derivative is injective at every point. -/
theorem contMDiff_and_injective_mfderiv_of_coe_eq
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι ∧ ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x) := by
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine contMDiff_and_injective_mfderiv (isEmbedding_and_range_of_coe_eq hι).1.continuous
    (L := fun q => !₂[q.1.re / √2, q.1.im / √2, q.2.re / √2, q.2.im / √2])
    (L' := fun e => (((√2 * e 0 : ℝ) : ℂ) + ((√2 * e 1 : ℝ) : ℂ) * Complex.I,
      ((√2 * e 2 : ℝ) : ℂ) + ((√2 * e 3 : ℝ) : ℂ) * Complex.I))
    (SmoothEmbedding.contDiff_vec4 ((Complex.reCLM.contDiff.comp contDiff_fst).div_const _)
      ((Complex.imCLM.contDiff.comp contDiff_fst).div_const _)
      ((Complex.reCLM.contDiff.comp contDiff_snd).div_const _)
      ((Complex.imCLM.contDiff.comp contDiff_snd).div_const _))
    ((SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I
        ((SmoothEmbedding.differentiable_coord 0).const_mul _)
        ((SmoothEmbedding.differentiable_coord 1).const_mul _)).prodMk
      (SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I
        ((SmoothEmbedding.differentiable_coord 2).const_mul _)
        ((SmoothEmbedding.differentiable_coord 3).const_mul _)))
    hι fun u v => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_div_cancel₀ _ h2, Complex.re_add_im]

/-- The map `(u, v) ↦ (v, u⁻¹) / √2` of the torus of two angles into the unit sphere of `ℝ⁴`,
the standard map after a quarter turn of the torus, is smooth, and its derivative is injective
at every point. -/
theorem contMDiff_and_injective_mfderiv_of_coe_eq_turn
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(v : ℂ).re / √2, (v : ℂ).im / √2, (u : ℂ).re / √2, -(u : ℂ).im / √2]) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι ∧ ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x) := by
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine contMDiff_and_injective_mfderiv (isEmbedding_and_range_of_coe_eq_turn hι).1.continuous
    (L := fun q => !₂[q.2.re / √2, q.2.im / √2, q.1.re / √2, -q.1.im / √2])
    (L' := fun e => (((√2 * e 2 : ℝ) : ℂ) + ((-(√2 * e 3) : ℝ) : ℂ) * Complex.I,
      ((√2 * e 0 : ℝ) : ℂ) + ((√2 * e 1 : ℝ) : ℂ) * Complex.I))
    (SmoothEmbedding.contDiff_vec4 ((Complex.reCLM.contDiff.comp contDiff_snd).div_const _)
      ((Complex.imCLM.contDiff.comp contDiff_snd).div_const _)
      ((Complex.reCLM.contDiff.comp contDiff_fst).div_const _)
      ((Complex.imCLM.contDiff.comp contDiff_fst).neg.div_const _))
    ((SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I
        ((SmoothEmbedding.differentiable_coord 2).const_mul _)
        ((SmoothEmbedding.differentiable_coord 3).const_mul _).neg).prodMk
      (SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I
        ((SmoothEmbedding.differentiable_coord 0).const_mul _)
        ((SmoothEmbedding.differentiable_coord 1).const_mul _)))
    hι fun u v => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_div_cancel₀ _ h2, mul_neg, neg_div, neg_neg, Complex.re_add_im]

end AngleTorus

end HeegaardFloer
