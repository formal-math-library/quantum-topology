/-
Tensors on Riemann surfaces in coordinates and under holomorphic maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.VectorField
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Tensors under holomorphic maps

A tensor of degree `k` on a Riemann surface has coefficients in the charts of the atlas, which are
multiplied by the `k`-th power of the derivative of a change of charts: functions have the degree
`0`, differentials `1`, quadratic differentials `2` and vector fields `-1`.  It has a coefficient
along every holomorphic map of the plane to the surface, and a holomorphic homeomorphism of open
sets carries it to another surface.  The Lie derivative goes along.

## Main definitions

* `RiemannSurface.IsTensorAt`: coefficients in the charts are those of a tensor.
* `RiemannSurface.tensorAlong`: the coefficient of a tensor along a map of the plane.
* `RiemannSurface.tensorMap`: the image of a tensor.

## Main results

* `RiemannSurface.tensorAlong_lieDerivative`: the Lie derivative in a coordinate.
* `RiemannSurface.tensorMap_mem_vectorFields`: the image of a vector field, extended by zero.
* `RiemannSurface.tensorMap_lieDerivative`: the image of a Lie derivative.
-/

open Filter Set StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The family `t` of coefficients in the charts of the atlas is a tensor of degree `k` at `x`. -/
def IsTensorAt (k : ℤ) (t : atlas ℂ X → ℂ → ℂ) (x : X) : Prop :=
  ∀ e e' : atlas ℂ X, x ∈ e.1.source → x ∈ e'.1.source →
    t e' (e'.1 x) = t e (e.1 x) * deriv (e.1 ∘ e'.1.symm) (e'.1 x) ^ k

/-- The **coefficient** at `z` of the tensor `t` of degree `k`, pulled back by the map `J` of the
plane to the surface. -/
def tensorAlong (k : ℤ) (J : ℂ → X) (t : atlas ℂ X → ℂ → ℂ) (z : ℂ) : ℂ :=
  t ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩ (chartAt ℂ (J z) (J z)) *
    deriv (chartAt ℂ (J z) ∘ J) z ^ k

variable {k : ℤ} {J : ℂ → X} {t v : atlas ℂ X → ℂ → ℂ} {z : ℂ} {e e' : atlas ℂ X} {x : X}

/-- The change of charts is defined where both charts are. -/
theorem mem_source_transition (he : x ∈ e.1.source) (he' : x ∈ e'.1.source) :
    e'.1 x ∈ (e'.1.symm.trans e.1).source := by
  simp [e'.1.map_source he', e'.1.left_inv he', he]

/-- A vector field is a tensor of degree `-1`. -/
theorem isTensorAt_of_mem_vectorFields [RiemannSurface X] (hv : v ∈ vectorFields X) (x : X) :
    IsTensorAt (-1) v x := fun e e' he he' => by
  have hz := mem_source_transition he he'
  have h := (hv e e').2.2 _ hz
  have h0 := deriv_transition_ne_zero e e' hz
  rw [OpenPartialHomeomorph.coe_trans] at h h0
  rw [zpow_neg_one, ← div_eq_mul_inv, eq_div_iff h0, ← h, Function.comp_apply, e'.1.left_inv he']

/-- A vector field is holomorphic in every chart. -/
theorem differentiableAt_of_mem_vectorFields (hv : v ∈ vectorFields X) (hx : x ∈ e.1.source) :
    DifferentiableAt ℂ (v e) (e.1 x) :=
  (hv e e).1.differentiableAt (e.1.open_target.mem_nhds (e.1.map_source hx))

variable [RiemannSurface X]

/-- A holomorphic map is holomorphic in every chart. -/
theorem differentiableAt_chart_comp (hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z)
    (he : J z ∈ e.1.source) : DifferentiableAt ℂ (e.1 ∘ J) z :=
  ((mdifferentiableAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas e.2) he).comp z
    hJ).differentiableAt

/-- The derivatives of a map in two charts. -/
theorem deriv_chart_comp (hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z) (he : J z ∈ e.1.source)
    (he' : J z ∈ e'.1.source) :
    deriv (e.1 ∘ J) z = deriv (e.1 ∘ e'.1.symm) (e'.1 (J z)) * deriv (e'.1 ∘ J) z := by
  have hz := mem_source_transition he he'
  have h := deriv_comp (h₂ := e.1 ∘ e'.1.symm) z (differentiableAt_transition e e' hz)
    (differentiableAt_chart_comp hJ he')
  rw [Function.comp_apply] at h
  rw [← h]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hJ.continuousAt.preimage_mem_nhds (e'.1.open_source.mem_nhds he')] with w hw
  simp only [Function.comp_apply, e'.1.left_inv hw]

/-- The coefficient can be computed in any chart of the atlas. -/
theorem tensorAlong_eq (ht : IsTensorAt k t (J z))
    (hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z) (he : J z ∈ e.1.source) :
    tensorAlong k J t z = t e (e.1 (J z)) * deriv (e.1 ∘ J) z ^ k := by
  have hx : J z ∈ (chartAt ℂ (J z)).source := mem_chart_source ℂ (J z)
  rw [tensorAlong, ht e ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩ he hx,
    deriv_chart_comp (e' := ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩) hJ he hx, mul_zpow,
    mul_assoc]

/-- The coefficient near a point, in one chart. -/
theorem tensorAlong_eventuallyEq (ht : ∀ᶠ x in 𝓝 (J z), IsTensorAt k t x)
    (hJ : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w) (he : J z ∈ e.1.source) :
    tensorAlong k J t =ᶠ[𝓝 z] fun w => t e (e.1 (J w)) * deriv (e.1 ∘ J) w ^ k := by
  have hc := hJ.self_of_nhds.continuousAt
  filter_upwards [hJ, hc.eventually ht, hc.eventually (e.1.open_source.mem_nhds he)] with w h1 h2 h3
  exact tensorAlong_eq h2 h1 h3

/-- The derivative of an injective map in a chart does not vanish. -/
theorem deriv_chart_comp_ne_zero {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hJ : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w) (hi : InjOn J U) (he : J z ∈ e.1.source) :
    deriv (e.1 ∘ J) z ≠ 0 := by
  have hc : ContinuousOn J U := fun w hw => (hJ w hw).continuousAt.continuousWithinAt
  refine deriv_ne_zero_of_injOn (hc.isOpen_inter_preimage hU e.1.open_source)
    (fun w hw => (differentiableAt_chart_comp (hJ w hw.1) hw.2).differentiableWithinAt)
    (fun w hw w' hw' h => hi hw.1 hw'.1 (e.1.injOn hw.2 hw'.2 h)) ⟨hz, he⟩

/-- A holomorphic map read in a chart is analytic. -/
theorem analyticAt_chart_comp (hJ : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w)
    (he : J z ∈ e.1.source) : AnalyticAt ℂ (e.1 ∘ J) z := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hJ, hJ.self_of_nhds.continuousAt.eventually (e.1.open_source.mem_nhds he)]
    with w h1 h2
  exact differentiableAt_chart_comp h1 h2

/-- The coefficient of a holomorphic tensor is holomorphic. -/
theorem differentiableAt_tensorAlong (ht : ∀ᶠ x in 𝓝 (J z), IsTensorAt k t x)
    (hJ : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w) (he : J z ∈ e.1.source)
    (h0 : deriv (e.1 ∘ J) z ≠ 0) (htd : DifferentiableAt ℂ (t e) (e.1 (J z))) :
    DifferentiableAt ℂ (tensorAlong k J t) z := by
  have ha := analyticAt_chart_comp hJ he
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (tensorAlong_eventuallyEq ht hJ he)
  exact (htd.comp z ha.differentiableAt).mul (ha.deriv.differentiableAt.zpow (Or.inl h0))

/-- **The Lie derivative in a coordinate.** -/
theorem tensorAlong_lieDerivative (hv : v ∈ vectorFields X)
    (ht : ∀ᶠ x in 𝓝 (J z), IsTensorAt k t x)
    (hJ : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w)
    (h0 : deriv (chartAt ℂ (J z) ∘ J) z ≠ 0)
    (htd : DifferentiableAt ℂ (t ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩)
      (chartAt ℂ (J z) (J z))) :
    tensorAlong k J (lieDerivative k v t) z =
      tensorAlong (-1) J v z * deriv (tensorAlong k J t) z +
        k * deriv (tensorAlong (-1) J v) z * tensorAlong k J t z := by
  obtain ⟨e, he⟩ : ∃ e : atlas ℂ X, ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩ = e := ⟨_, rfl⟩
  have he' : chartAt ℂ (J z) = e.1 := congrArg Subtype.val he
  rw [he'] at h0
  rw [he, he'] at htd
  have hx : J z ∈ e.1.source := he' ▸ mem_chart_source ℂ (J z)
  have hv' : ∀ᶠ x in 𝓝 (J z), IsTensorAt (-1) v x :=
    Eventually.of_forall (isTensorAt_of_mem_vectorFields hv)
  have ha := analyticAt_chart_comp (e := e) hJ hx
  have hvd : DifferentiableAt ℂ (v e) (e.1 (J z)) :=
    (hv e e).1.differentiableAt (e.1.open_target.mem_nhds (e.1.map_source hx))
  have h1 := (htd.hasDerivAt.comp z ha.differentiableAt.hasDerivAt).mul
    ((hasDerivAt_zpow k _ (Or.inl h0)).comp z ha.deriv.differentiableAt.hasDerivAt)
  have h2 := (hvd.hasDerivAt.comp z ha.differentiableAt.hasDerivAt).mul
    ((hasDerivAt_zpow (-1) _ (Or.inl h0)).comp z ha.deriv.differentiableAt.hasDerivAt)
  have h3 := (tensorAlong_eventuallyEq (e := e) ht hJ hx)
  have h4 := (tensorAlong_eventuallyEq (e := e) hv' hJ hx)
  rw [h3.deriv_eq, h4.deriv_eq, h3.self_of_nhds, h4.self_of_nhds]
  rw [show deriv (fun w => t e (e.1 (J w)) * deriv (e.1 ∘ J) w ^ k) z = _ from h1.deriv,
    show deriv (fun w => v e (e.1 (J w)) * deriv (e.1 ∘ J) w ^ (-1 : ℤ)) z = _ from h2.deriv]
  simp only [tensorAlong, lieDerivative, he', Function.comp_apply]
  rw [zpow_sub_one₀ h0, zpow_sub_one₀ h0, zpow_neg_one]
  push_cast
  field_simp
  ring

/-- **Change of the coordinate.** -/
theorem tensorAlong_comp {J' : ℂ → X} {h : ℂ → ℂ} (ht : IsTensorAt k t (J (h z)))
    (hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J (h z)) (hh : DifferentiableAt ℂ h z)
    (hJ' : J' =ᶠ[𝓝 z] J ∘ h) :
    tensorAlong k J' t z = tensorAlong k J t (h z) * deriv h z ^ k := by
  have h1 : J' z = J (h z) := hJ'.self_of_nhds
  obtain ⟨e, he⟩ : ∃ e : atlas ℂ X, J (h z) ∈ e.1.source :=
    ⟨⟨chartAt ℂ (J (h z)), chart_mem_atlas ℂ _⟩, mem_chart_source ℂ _⟩
  have h2 : deriv (e.1 ∘ J') z = deriv (e.1 ∘ J) (h z) * deriv h z := by
    rw [← deriv_comp z (differentiableAt_chart_comp hJ he) hh]
    exact EventuallyEq.deriv_eq (hJ'.mono fun w hw => congrArg e.1 hw)
  have hJd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J' z :=
    (hJ.comp z hh.mdifferentiableAt).congr_of_eventuallyEq hJ'
  rw [tensorAlong_eq (h1 ▸ ht) hJd (h1 ▸ he), tensorAlong_eq ht hJ he, h1, h2, mul_zpow, mul_assoc]

section Map

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The tensor of degree `k` on `Y` that the partial homeomorphism `E` makes of a tensor on `X`.  It
is set to `0` off the target of `E`. -/
def tensorMap (k : ℤ) (E : OpenPartialHomeomorph X Y) (t : atlas ℂ X → ℂ → ℂ) :
    atlas ℂ Y → ℂ → ℂ :=
  fun e => (e.1.target ∩ e.1.symm ⁻¹' E.target).indicator (tensorAlong k (E.symm ∘ e.1.symm) t)

variable {E : OpenPartialHomeomorph X Y} {f f' : atlas ℂ Y}

omit [RiemannSurface X] in
/-- The image of a sum. -/
theorem tensorMap_add (s t : atlas ℂ X → ℂ → ℂ) :
    tensorMap k E (s + t) = tensorMap k E s + tensorMap k E t :=
  funext fun _ => (congrArg (indicator _) (funext fun _ => add_mul ..)).trans (indicator_add ..)

omit [RiemannSurface X] in
/-- The image of a multiple. -/
theorem tensorMap_smul (c : ℂ) (t : atlas ℂ X → ℂ → ℂ) :
    tensorMap k E (c • t) = c • tensorMap k E t :=
  funext fun e => (congrArg (indicator _) (funext fun _ => mul_assoc ..)).trans
    (indicator_const_smul _ c (tensorAlong k (E.symm ∘ e.1.symm) t))

omit [RiemannSurface X] [ChartedSpace ℂ X] in
/-- The part of a chart where the image of a tensor is not set to `0` is open. -/
theorem isOpen_tensorMap_domain : IsOpen (f.1.target ∩ f.1.symm ⁻¹' E.target) :=
  f.1.symm.isOpen_inter_preimage E.open_target

variable [RiemannSurface Y]

omit [RiemannSurface X] in
/-- There the inverse of the chart, followed by the inverse of `E`, is holomorphic. -/
theorem mdifferentiableAt_tensorMap_domain (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hz : z ∈ f.1.target ∩ f.1.symm ⁻¹' E.target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.symm ∘ f.1.symm) z :=
  (hE.mdifferentiableAt (E.open_target.mem_nhds hz.2)).comp z
    (mdifferentiableAt_atlas_symm f.2 hz.1)

/-- The image of a tensor is a tensor. -/
theorem tensorMap_transition (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hz : z ∈ (f'.1.symm.trans f.1).source)
    (ht : f'.1.symm z ∈ E.target → IsTensorAt k t (E.symm (f'.1.symm z))) :
    tensorMap k E t f' z = tensorMap k E t f ((f'.1.symm.trans f.1) z) *
      deriv (f'.1.symm.trans f.1) z ^ k := by
  have h1 : f.1.symm ((f'.1.symm.trans f.1) z) = f'.1.symm z := symm_transition f f' hz
  have h2 : (f'.1.symm.trans f.1) z ∈ f.1.target := ((f'.1.symm.trans f.1).map_source hz).1
  by_cases h : f'.1.symm z ∈ E.target
  · have h3 : (f'.1.symm.trans f.1) z ∈ f.1.target ∩ f.1.symm ⁻¹' E.target :=
      ⟨h2, by rwa [mem_preimage, h1]⟩
    have h4 : z ∈ f'.1.target ∩ f'.1.symm ⁻¹' E.target := ⟨hz.1, h⟩
    rw [tensorMap, tensorMap, indicator_of_mem h4, indicator_of_mem h3]
    refine tensorAlong_comp ?_ (mdifferentiableAt_tensorMap_domain hE h3)
      (differentiableAt_transition f f' hz) ?_
    · rw [Function.comp_apply, h1]
      exact ht h
    · filter_upwards [(f'.1.symm.trans f.1).open_source.mem_nhds hz] with w hw
      exact congrArg E.symm (symm_transition f f' hw).symm
  · rw [tensorMap, tensorMap, indicator_of_notMem fun h' => h h'.2, indicator_of_notMem fun h' => h
      (h1 ▸ h'.2), zero_mul]

/-- The image of a holomorphic tensor is holomorphic. -/
theorem differentiableAt_tensorMap (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hz : z ∈ f.1.target ∩ f.1.symm ⁻¹' E.target)
    (ht : ∀ᶠ x in 𝓝 (E.symm (f.1.symm z)), IsTensorAt k t x) (he : E.symm (f.1.symm z) ∈ e.1.source)
    (htd : DifferentiableAt ℂ (t e) (e.1 (E.symm (f.1.symm z)))) :
    DifferentiableAt ℂ (tensorMap k E t f) z := by
  have hU := isOpen_tensorMap_domain (f := f) (E := E)
  have hJ := fun w hw => mdifferentiableAt_tensorMap_domain (f := f) (z := w) hE hw
  have hi : InjOn (E.symm ∘ f.1.symm) (f.1.target ∩ f.1.symm ⁻¹' E.target) := fun w hw w' hw' h =>
    f.1.symm.injOn hw.1 hw'.1 (E.symm.injOn hw.2 hw'.2 h)
  refine (differentiableAt_tensorAlong ht (eventually_of_mem (hU.mem_nhds hz) hJ) he
    (deriv_chart_comp_ne_zero hU hz hJ hi he) htd).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  exact indicator_of_mem hw _

/-- **The image of a vector field** under an open embedding with closed image. -/
theorem tensorMap_mem_vectorFields (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hc : IsClosed E.target) (hv : ∀ e : atlas ℂ X, ∀ x ∈ E.source, x ∈ e.1.source →
      DifferentiableAt ℂ (v e) (e.1 x))
    (hvt : ∀ x ∈ E.source, IsTensorAt (-1) v x) :
    tensorMap (-1) E v ∈ vectorFields Y := by
  intro f f'
  refine ⟨fun z hz => ?_, fun z hz => indicator_of_notMem (fun h => hz h.1) _, fun z hz => ?_⟩
  · by_cases h : f.1.symm z ∈ E.target
    · have hx : E.symm (f.1.symm z) ∈ E.source := E.map_target h
      exact (differentiableAt_tensorMap (e := ⟨chartAt ℂ _, chart_mem_atlas ℂ _⟩) hE ⟨hz, h⟩
        (eventually_of_mem (E.open_source.mem_nhds hx) hvt) (mem_chart_source ℂ _)
        (hv _ _ hx (mem_chart_source ℂ _))).differentiableWithinAt
    · refine DifferentiableAt.differentiableWithinAt ?_
      refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(f.1.continuousAt_symm hz).preimage_mem_nhds (hc.isOpen_compl.mem_nhds h)]
        with w hw
      exact indicator_of_notMem (fun h' => hw h'.2) _
  · have h0 := deriv_transition_ne_zero f f' hz
    rw [tensorMap_transition hE hz fun h => hvt _ (E.map_target h), zpow_neg_one,
      inv_mul_cancel_right₀ h0]

/-- The coefficient of the image of a tensor. -/
theorem tensorAlong_tensorMap {J : ℂ → Y} (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z) (hz : J z ∈ E.target)
    (ht : IsTensorAt k t (E.symm (J z))) :
    tensorAlong k J (tensorMap k E t) z = tensorAlong k (E.symm ∘ J) t z := by
  set f : atlas ℂ Y := ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩
  have hf : J z ∈ f.1.source := mem_chart_source ℂ _
  have h1 : f.1.symm (f.1 (J z)) = J z := f.1.left_inv hf
  have h2 : f.1 (J z) ∈ f.1.target ∩ f.1.symm ⁻¹' E.target :=
    ⟨f.1.map_source hf, by rwa [mem_preimage, h1]⟩
  have h3 := tensorAlong_comp (k := k) (t := t) (J := E.symm ∘ f.1.symm) (J' := E.symm ∘ J)
    (h := f.1 ∘ J) (z := z) (by simpa only [Function.comp_apply, h1] using ht)
    (mdifferentiableAt_tensorMap_domain hE h2) (differentiableAt_chart_comp hJ hf) (by
      filter_upwards [hJ.continuousAt.preimage_mem_nhds (f.1.open_source.mem_nhds hf)] with w hw
      simp only [Function.comp_apply, f.1.left_inv hw])
  rw [h3, tensorAlong, tensorMap, indicator_of_mem h2]
  rfl

/-- **The image of a Lie derivative.** -/
theorem tensorMap_lieDerivative (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hv : v ∈ vectorFields X) (hz : z ∈ f.1.target ∩ f.1.symm ⁻¹' E.target)
    (ht : ∀ᶠ x in 𝓝 (E.symm (f.1.symm z)), IsTensorAt k t x)
    (htd : DifferentiableAt ℂ (t ⟨chartAt ℂ (E.symm (f.1.symm z)), chart_mem_atlas ℂ _⟩)
      (chartAt ℂ (E.symm (f.1.symm z)) (E.symm (f.1.symm z)))) :
    tensorMap k E (lieDerivative k v t) f z =
      lieDerivative k (tensorMap (-1) E v) (tensorMap k E t) f z := by
  have hU := (isOpen_tensorMap_domain (f := f) (E := E)).mem_nhds hz
  have h1 (k : ℤ) (t : atlas ℂ X → ℂ → ℂ) :
      tensorMap k E t f =ᶠ[𝓝 z] tensorAlong k (E.symm ∘ f.1.symm) t :=
    eventually_of_mem hU fun w hw => indicator_of_mem hw _
  have hJ := fun w hw => mdifferentiableAt_tensorMap_domain (f := f) (z := w) hE hw
  have hi : InjOn (E.symm ∘ f.1.symm) (f.1.target ∩ f.1.symm ⁻¹' E.target) := fun w hw w' hw' h =>
    f.1.symm.injOn hw.1 hw'.1 (E.symm.injOn hw.2 hw'.2 h)
  rw [(h1 _ _).self_of_nhds, lieDerivative, (h1 _ _).self_of_nhds, (h1 _ _).self_of_nhds,
    (h1 _ _).deriv_eq, (h1 _ _).deriv_eq]
  exact tensorAlong_lieDerivative hv ht (eventually_of_mem hU hJ)
    (deriv_chart_comp_ne_zero (e := ⟨_, chart_mem_atlas ℂ _⟩) isOpen_tensorMap_domain hz hJ hi
      (mem_chart_source ℂ _)) htd

omit [RiemannSurface Y] in
/-- A tensor has its own coefficients in the charts of the atlas. -/
theorem tensorAlong_symm (hz : z ∈ e.1.target) (ht : IsTensorAt k t (e.1.symm z)) :
    tensorAlong k e.1.symm t z = t e z := by
  have h1 : e.1 ∘ e.1.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.1.open_target.mem_nhds hz] with w hw
    exact e.1.right_inv hw
  rw [tensorAlong_eq ht (mdifferentiableAt_atlas_symm e.2 hz) (e.1.map_target hz), h1.deriv_eq,
    deriv_id, one_zpow, mul_one, e.1.right_inv hz]

/-- **There and back.** -/
theorem tensorMap_symm_tensorMap (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source)
    (hE' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target) (hz : z ∈ e.1.target)
    (hzE : e.1.symm z ∈ E.source) (ht : IsTensorAt k t (e.1.symm z)) :
    tensorMap k E.symm (tensorMap k E t) e z = t e z := by
  have h1 : z ∈ e.1.target ∩ e.1.symm ⁻¹' E.symm.target := ⟨hz, hzE⟩
  have h2 : E.symm (E (e.1.symm z)) = e.1.symm z := E.left_inv hzE
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E ∘ e.1.symm) z :=
    mdifferentiableAt_tensorMap_domain (E := E.symm) hE h1
  have h4 := tensorAlong_tensorMap (k := k) (t := t) hE' h3 (E.map_source hzE)
    (by simpa only [Function.comp_apply, h2] using ht)
  rw [tensorMap, indicator_of_mem h1]
  refine h4.trans (Eq.trans ?_ (tensorAlong_symm hz ht))
  have h5 := tensorAlong_comp (k := k) (t := t) (J := e.1.symm) (J' := E.symm ∘ E ∘ e.1.symm)
    (h := id) (z := z) ht (mdifferentiableAt_atlas_symm e.2 hz) differentiableAt_id (by
      filter_upwards [(isOpen_tensorMap_domain (f := e) (E := E.symm)).mem_nhds h1] with w hw
      exact E.left_inv hw.2)
  rw [deriv_id, one_zpow, mul_one] at h5
  exact h5

end Map

end RiemannSurface
