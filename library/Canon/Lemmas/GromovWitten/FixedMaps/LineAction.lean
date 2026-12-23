/-
The torus acts on the cohomology of line bundles on nodal curves with a fixed map to the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineCohomology
import Canon.Lemmas.GromovWitten.FixedMaps.VectorField
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The torus on the cohomology of pulled back line bundles

A torus turns the sphere and acts on the line bundle `O(l)`.  At a point of its Lie algebra we write
`t` for the weight of the tangent line of the sphere at `0` and `a` for the weight of the fibre of
`O(l)` there.  A map `φ` of a nodal curve `C` to the sphere is fixed by the torus when a field `ξ`
on `C`, which is zero at the nodes, lifts the field `t z ∂/∂z` of the sphere.  Then the torus acts
on the sections of `φ^* O(l)`, and on the regular differentials with values in this bundle.

## Main definitions

* `RiemannSurface.fieldDerivative`: the derivative of a function along a vector field.
* `GromovWitten.FixedMaps.IsTorusField`: the field `ξ` lifts that of the sphere.
* `GromovWitten.FixedMaps.sectionAction`: the torus on `H⁰(C, φ^* O(l))`.
* `GromovWitten.FixedMaps.formAction`: the torus on the differentials.
* `GromovWitten.FixedMaps.obstructionAction`: the torus on `H¹(C, φ^* O(l))`, the dual of the space
  of differentials with values in `φ^* O(-l)`.
-/

open Filter Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

namespace RiemannSurface

/-- The Lie derivative of a differential with a simple pole, along a field that is zero at the pole,
has the residue zero. -/
theorem tendsto_mul_lie {θ ξ : ℂ → ℂ} {c r : ℂ} (hθ : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ θ z)
    (hr : Tendsto (fun z => (z - c) * θ z) (𝓝[≠] c) (𝓝 r)) (hξ : AnalyticAt ℂ ξ c) (h0 : ξ c = 0) :
    Tendsto (fun z => (z - c) * (ξ z * deriv θ z + deriv ξ z * θ z)) (𝓝[≠] c) (𝓝 0) := by
  set g : ℂ → ℂ := Function.update (fun z => (z - c) * θ z) c r
  have hgc : g c = r := Function.update_self ..
  have hg : AnalyticAt ℂ g c := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 hr)
    filter_upwards [hθ, self_mem_nhdsWithin] with z hz hzc
    exact ((differentiableAt_id.sub_const c).mul hz).congr_of_eventuallyEq
      ((eventually_ne_nhds hzc).mono fun w hw => Function.update_of_ne hw ..)
  have h1 : Tendsto (fun z => ξ z * deriv g z - slope ξ c z * g z + deriv ξ z * g z) (𝓝[≠] c)
      (𝓝 (ξ c * deriv g c - deriv ξ c * g c + deriv ξ c * g c)) := by
    have hl : 𝓝[≠] c ≤ 𝓝 c := nhdsWithin_le_nhds
    exact (((hξ.continuousAt.tendsto.mono_left hl).mul
      (hg.deriv.continuousAt.tendsto.mono_left hl)).sub
      ((hasDerivAt_iff_tendsto_slope.1 hξ.differentiableAt.hasDerivAt).mul
        (hg.continuousAt.tendsto.mono_left hl))).add
      ((hξ.deriv.continuousAt.tendsto.mono_left hl).mul (hg.continuousAt.tendsto.mono_left hl))
  rw [h0, zero_mul, zero_sub, neg_add_cancel] at h1
  refine h1.congr' ?_
  filter_upwards [hθ, self_mem_nhdsWithin] with z hz hzc
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  have h2 : g =ᶠ[𝓝 z] fun w => (w - c) * θ w :=
    (eventually_ne_nhds hzc).mono fun w hw => Function.update_of_ne hw ..
  have h3 : deriv g z = θ z + (z - c) * deriv θ z := by
    have h4 := ((hasDerivAt_id' z).sub_const c).fun_mul hz.hasDerivAt
    rw [h2.deriv_eq, h4.deriv, one_mul]
  rw [h3, h2.self_of_nhds, slope_def_field, h0, sub_zero]
  field_simp
  ring


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The derivative of a function along a vector field. -/
def fieldDerivative (ξ : atlas ℂ X → ℂ → ℂ) (s : X → ℂ) (x : X) : ℂ :=
  ξ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) *
    deriv (s ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

variable [RiemannSurface X]

/-- A function holomorphic at a point is holomorphic there in every chart. -/
theorem differentiableAt_comp_symm {s : X → ℂ} {x : X} (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s x)
    (e : atlas ℂ X) (hx : x ∈ e.1.source) : DifferentiableAt ℂ (s ∘ e.1.symm) (e.1 x) :=
  mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (e.1 x)
    (by rwa [e.1.left_inv hx]) (mdifferentiableAt_atlas_symm e.2 (e.1.map_source hx)))

/-- The derivative along a field may be taken in any chart. -/
theorem fieldDerivative_eq {ξ : atlas ℂ X → ℂ → ℂ} (hξ : ξ ∈ vectorFields X) {s : X → ℂ} {x : X}
    (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s x) (e : atlas ℂ X) (hx : x ∈ e.1.source) :
    fieldDerivative ξ s x = ξ e (e.1 x) * deriv (s ∘ e.1.symm) (e.1 x) := by
  set e' : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx' : x ∈ e'.1.source := mem_chart_source ℂ x
  have hx'' : e'.1.symm (e'.1 x) = x := e'.1.left_inv hx'
  have hT : (e'.1.symm.trans e.1) (e'.1 x) = e.1 x := congrArg e.1 hx''
  have hz : e'.1 x ∈ (e'.1.symm.trans e.1).source :=
    ⟨e'.1.map_source hx', show e'.1.symm (e'.1 x) ∈ e.1.source from hx''.symm ▸ hx⟩
  have h := lieDerivative_transition (k := 0) (t := fun e => s ∘ e.1.symm) hξ hz
    (by rw [hT]; exact differentiableAt_comp_symm hs e hx) <| by
      filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
      rw [zpow_zero, mul_one]
      exact congrArg s (e.1.left_inv hw.2).symm
  rw [hT, zpow_zero, mul_one] at h
  simp only [lieDerivative, Int.cast_zero, zero_mul, add_zero] at h
  exact h

/-- The derivative along a field is additive. -/
theorem fieldDerivative_add (ξ : atlas ℂ X → ℂ → ℂ) {s s' : X → ℂ} {x : X}
    (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s x) (hs' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s' x) :
    fieldDerivative ξ (s + s') x = fieldDerivative ξ s x + fieldDerivative ξ s' x := by
  have h {s : X → ℂ} (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s x) :=
    differentiableAt_comp_symm hs ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (mem_chart_source ℂ x)
  exact (congrArg (_ * ·) (deriv_add (h hs) (h hs'))).trans (mul_add _ _ _)

omit [RiemannSurface X] in
/-- The derivative along a field is linear. -/
theorem fieldDerivative_smul (ξ : atlas ℂ X → ℂ → ℂ) (c : ℂ) (s : X → ℂ) (x : X) :
    fieldDerivative ξ (c • s) x = c * fieldDerivative ξ s x :=
  (congrArg (_ * ·) (deriv_const_mul_field c)).trans (mul_left_comm _ _ _)

/-- A holomorphic function has a holomorphic derivative along a field. -/
theorem mdifferentiableAt_fieldDerivative {ξ : atlas ℂ X → ℂ → ℂ} (hξ : ξ ∈ vectorFields X)
    {s : X → ℂ} {x : X} (hs : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fieldDerivative ξ s) x := by
  set e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx : x ∈ e.1.source := mem_chart_source ℂ x
  have hx' : e.1.symm (e.1 x) = x := e.1.left_inv hx
  refine mdifferentiableAt_of_comp_symm ?_
  have ha := analyticAt_comp_symm e (e.1.map_source hx) (f := s) (by rwa [hx'])
  refine (((hξ e e).1.differentiableAt (e.1.open_target.mem_nhds (e.1.map_source hx))).mul
    ha.deriv.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [e.1.open_target.mem_nhds (e.1.map_source hx),
    (e.1.continuousAt_symm (e.1.map_source hx)).eventually (p := fun y => MDifferentiableAt _ _ s y)
      (by rwa [hx'])] with z hz hsz
  have h := fieldDerivative_eq hξ hsz e (e.1.map_target hz)
  rwa [e.1.right_inv hz] at h

end RiemannSurface

namespace GromovWitten.FixedMaps

open RiemannSurface

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {t : ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- The vector field `ξ` on a nodal curve **lifts the field `t z ∂/∂z` of the sphere** along the map
`φ` of the curve.  It is zero at the nodes. -/
structure IsTorusField (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (t : ℂ) (ξ : atlas ℂ Y → ℂ → ℂ) :
    Prop where
  mem_vectorFields : ξ ∈ vectorFields Y
  eq_zero : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ branches node → ξ e z = 0
  fieldDerivative_eq : ∀ y (z : ℂ), φ y = z → fieldDerivative ξ (chartZero ∘ φ) y = t * z

/-- The weight of the torus on a frame of `O(l)`, if it is `a` on the fibre at `0`, where the first
frame is, and `t` on the tangent line of the sphere there. -/
def frameWeight (t a : ℂ) (l : ℤ) (b : Bool) : ℂ :=
  if b then a - l * t else a

omit [ChartedSpace ℂ Y] in
/-- The set where a frame is defined is open. -/
theorem eventually_ne_framePole (hφ : Continuous φ) {b : Bool} {y : Y} (hy : φ y ≠ framePole b) :
    ∀ᶠ x in 𝓝 y, φ x ≠ framePole b :=
  (isOpen_ne.preimage hφ).mem_nhds hy

variable [RiemannSurface Y]

omit [RiemannSurface Y] in
/-- A map to the sphere is a holomorphic function off its poles. -/
theorem mdifferentiableAt_chartZero (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {y : Y} (hy : φ y ≠ ∞) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartZero ∘ φ) y :=
  (mdifferentiableAt_atlas chartZero_mem_atlas (by
    rw [chartZero_source]
    exact OnePoint.ne_infty_iff_exists.1 hy)).comp y (hφ y)

/-- The torus on the products of a power of `φ` and a function. -/
theorem fieldDerivative_zpow_mul (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hξ : IsTorusField node φ t ξ)
    {l : ℤ} {u v : Y → ℂ} {y : Y} {z : ℂ} (hz : z ≠ 0) (hy : φ y = z)
    (hv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v y) (h : ∀ x (w : ℂ), w ≠ 0 → φ x = w → u x = w ^ l * v x) :
    fieldDerivative ξ u y = z ^ l * (l * t * v y + fieldDerivative ξ v y) := by
  set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have hs : y ∈ e.1.source := mem_chart_source ℂ y
  have hy' : e.1.symm (e.1 y) = y := e.1.left_inv hs
  have hp := (differentiableAt_comp_symm (mdifferentiableAt_chartZero hφ
    (by rw [hy]; exact OnePoint.coe_ne_infty z)) e hs).hasDerivAt
  have hpz : ((chartZero ∘ φ) ∘ e.1.symm) (e.1 y) = z := by
    rw [Function.comp_apply, hy', Function.comp_apply, hy, chartZero_coe]
  have hV := (differentiableAt_comp_symm hv e hs).hasDerivAt
  have hu : u ∘ e.1.symm =ᶠ[𝓝 (e.1 y)]
      fun w => ((chartZero ∘ φ) ∘ e.1.symm) w ^ l * (v ∘ e.1.symm) w := by
    have h1 : ∀ᶠ x in 𝓝 y, φ x ≠ ∞ ∧ φ x ≠ ((0 : ℂ) : OnePoint ℂ) := by
      refine (eventually_ne_framePole (b := false) hφ.continuous ?_).and
        (eventually_ne_framePole (b := true) hφ.continuous ?_)
      · exact hy ▸ OnePoint.coe_ne_infty z
      · exact hy ▸ fun h => hz (OnePoint.coe_injective h)
    filter_upwards [(e.1.continuousAt_symm (e.1.map_source hs)).eventually
      (p := fun x => φ x ≠ ∞ ∧ φ x ≠ ((0 : ℂ) : OnePoint ℂ)) (by rwa [hy'])] with w hw
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hw.1
    have hc0 : c ≠ 0 := fun h => hw.2 (by rw [← hc, h])
    simp only [Function.comp_apply]
    rw [h _ c hc0 hc.symm, ← hc, chartZero_coe]
  have hD := hu.deriv_eq.trans
    (((hasDerivAt_zpow l _ (.inl (hpz.symm ▸ hz))).comp _ hp).mul hV).deriv
  have h2 : ξ e (e.1 y) * deriv ((chartZero ∘ φ) ∘ e.1.symm) (e.1 y) = t * z :=
    hξ.fieldDerivative_eq y z hy
  change ξ e (e.1 y) * deriv (u ∘ e.1.symm) (e.1 y) =
    z ^ l * (l * t * v y + ξ e (e.1 y) * deriv (v ∘ e.1.symm) (e.1 y))
  have h3 : (v ∘ e.1.symm) (e.1 y) = v y := congrArg v hy'
  have h4 : ((fun x => x ^ l) ∘ (chartZero ∘ φ) ∘ e.1.symm) (e.1 y) = z ^ l := congrArg (· ^ l) hpz
  have h5 : z ^ l = z ^ (l - 1) * z := by rw [← zpow_add_one₀ hz, sub_add_cancel]
  rw [hD, hpz, h3, h4]
  linear_combination (l * z ^ (l - 1) * v y) * h2 - (l * t * v y) * h5

/-- The image of a section under the torus is a section. -/
theorem sectionAction_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hξ : IsTorusField node φ t ξ) (a : ℂ)
    {l : ℤ} {v : Bool → Y → ℂ} (hv : v ∈ lineSections node φ l) :
    (fun b => {y | φ y ≠ framePole b}.indicator fun y =>
      frameWeight t a l b * v b y - fieldDerivative ξ (v b) y) ∈ lineSections node φ l := by
  set u : Bool → Y → ℂ := fun b => {y | φ y ≠ framePole b}.indicator fun y =>
    frameWeight t a l b * v b y - fieldDerivative ξ (v b) y
  have hu {b : Bool} {y : Y} (hy : φ y ≠ framePole b) :
      u b y = frameWeight t a l b * v b y - fieldDerivative ξ (v b) y :=
    indicator_of_mem (s := {y | φ y ≠ framePole b}) hy _
  have hu' {b : Bool} {y : Y} (hy : φ y = framePole b) : u b y = 0 :=
    indicator_of_notMem (s := {y | φ y ≠ framePole b}) (not_not.2 hy) _
  refine ⟨fun b y => ⟨fun hy => ?_, hu'⟩, fun y z hz hy => ?_, fun b k => ?_⟩
  · have h := eventually_ne_framePole hφ.continuous hy
    exact ((((hv.1 b y).1 hy).const_smul (frameWeight t a l b)).sub
      (mdifferentiableAt_fieldDerivative hξ.mem_vectorFields (h.mono fun x hx =>
        (hv.1 b x).1 hx))).congr_of_eventuallyEq (h.mono fun x hx => hu hx)
  · have h0 : φ y ≠ framePole false := hy ▸ OnePoint.coe_ne_infty z
    have h1 : φ y ≠ framePole true := hy ▸ fun h => hz (OnePoint.coe_injective h)
    rw [hu h0, hu h1, hv.2.1 y z hz hy,
      fieldDerivative_zpow_mul hφ hξ hz hy ((hv.1 true y).1 h1) hv.2.1]
    simp only [frameWeight, if_true, Bool.false_eq_true, if_false]
    ring
  · have h (y : Y) (hy : y ∈ branches node) : u b y = frameWeight t a l b * v b y := by
      by_cases hb : φ y = framePole b
      · rw [hu' hb, (hv.1 b y).2 hb, mul_zero]
      · have h0 := hξ.eq_zero ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y)
          (mem_chart_target ℂ y) (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
        rw [hu hb, fieldDerivative, h0, zero_mul, sub_zero]
    rw [h _ (Or.inl ⟨k, rfl⟩), h _ (Or.inr ⟨k, rfl⟩), hv.2.2]

/-- The **torus on `H⁰(C, φ^* O(l))`**, if `a` is the weight of the fibre of `O(l)` at `0`. -/
def sectionAction (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hξ : IsTorusField node φ t ξ) (a : ℂ)
    (l : ℤ) : Module.End ℂ (lineSections node φ l) where
  toFun v := ⟨_, sectionAction_mem hφ hξ a v.2⟩
  map_add' v w := Subtype.ext <| funext₂ fun b y => by
    by_cases hy : φ y = framePole b
    · simp [hy]
    · have h : y ∈ {y | φ y ≠ framePole b} := hy
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem h, mul_add,
        fieldDerivative_add ξ ((v.2.1 b y).1 hy) ((w.2.1 b y).1 hy)]
      ring
  map_smul' c v := Subtype.ext <| funext₂ fun b y => by
    by_cases hy : φ y = framePole b
    · simp [hy]
    · have h : y ∈ {y | φ y ≠ framePole b} := hy
      simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_mem h, smul_eq_mul,
        fieldDerivative_smul, RingHom.id_apply]
      ring

/-- The image of a section under the torus, where the frame is defined. -/
theorem sectionAction_apply (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hξ : IsTorusField node φ t ξ)
    (a : ℂ) (l : ℤ) (v : lineSections node φ l) {b : Bool} {y : Y} (hy : φ y ≠ framePole b) :
    (sectionAction hφ hξ a l v : Bool → Y → ℂ) b y =
      frameWeight t a l b * (v : Bool → Y → ℂ) b y - fieldDerivative ξ ((v : Bool → Y → ℂ) b) y :=
  indicator_of_mem (s := {y | φ y ≠ framePole b}) hy fun y =>
    frameWeight t a l b * (v : Bool → Y → ℂ) b y - fieldDerivative ξ ((v : Bool → Y → ℂ) b) y

/-- The points where the coefficient of a differential in a frame need not be holomorphic. -/
abbrev formPoles (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (b : Bool) : Set Y :=
  branches node ∪ φ ⁻¹' {framePole b}

omit [ChartedSpace ℂ Y] in
/-- The points where the coefficient is not holomorphic form a closed set. -/
theorem isClosed_formPoles [T2Space Y] [Finite κ] (node : κ → Y × Y) (hφ : Continuous φ)
    (b : Bool) : IsClosed (formPoles node φ b) :=
  ((finite_range _).union (finite_range _)).isClosed.union (isClosed_singleton.preimage hφ)

/-- The coefficients of a differential are analytic. -/
theorem analyticAt_of_mem_lineForms [Finite κ] (hφ : Continuous φ) {l : ℤ}
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ lineForms node φ l) {b : Bool} {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ) : AnalyticAt ℂ (θ b e) z :=
  (hθ.1 b e e).1.analyticAt
    ((e.1.isOpen_inter_preimage_symm (isClosed_formPoles node hφ b).isOpen_compl).mem_nhds hz)

/-- The image of a differential under the torus is a differential. -/
theorem formAction_mem [Finite κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hξ : IsTorusField node φ t ξ) (a : ℂ) {l : ℤ}
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ lineForms node φ l) :
    (fun b e => (e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ).indicator fun z =>
      frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z) ∈ lineForms node φ l := by
  set η : Bool → atlas ℂ Y → ℂ → ℂ := fun b e =>
    (e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ).indicator fun z =>
      frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  have hO (b : Bool) (e : atlas ℂ Y) : IsOpen (e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ) :=
    e.1.isOpen_inter_preimage_symm (isClosed_formPoles node hφ.continuous b).isOpen_compl
  have hη {b : Bool} {e : atlas ℂ Y} {z : ℂ}
      (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ) :
      η b e z = frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z :=
    indicator_of_mem hz _
  have hη' {b : Bool} {e : atlas ℂ Y} {z : ℂ}
      (hz : z ∉ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ) : η b e z = 0 :=
    indicator_of_notMem hz _
  have hd {b : Bool} {e : atlas ℂ Y} {z : ℂ}
      (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ) : AnalyticAt ℂ (θ b e) z :=
    analyticAt_of_mem_lineForms hφ.continuous hθ hz
  have hξe {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target) : AnalyticAt ℂ (ξ e) z :=
    (hξ.mem_vectorFields e e).1.analyticAt (e.1.open_target.mem_nhds hz)
  refine ⟨fun b e e' => ⟨fun z hz => ?_, fun z hz => hη' hz, fun z hz => ?_⟩,
    fun e z hz c hc hzc => ?_, fun b k hk => ?_⟩
  · refine ((((hd hz).differentiableAt.const_mul (frameWeight t a l b)).sub
      (((hξe hz.1).mul (hd hz).deriv).differentiableAt.add
        (((hξe hz.1).deriv.differentiableAt.const_mul ((1 : ℤ) : ℂ)).mul
          (hd hz).differentiableAt))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hO b e).mem_nhds hz] with w hw using hη hw
  · have hT : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := e.1.left_inv hz.2
    by_cases hS : e'.1.symm z ∈ formPoles node φ b
    · rw [hη' fun h => h.2 hS, hη' fun h => h.2 (show e.1.symm _ ∈ _ from hT ▸ hS), zero_mul]
    · have h1 : (e'.1.symm.trans e.1) z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ :=
        ⟨e.1.map_source hz.2, show e.1.symm _ ∉ _ from hT ▸ hS⟩
      have h2 := lieDerivative_transition (k := 1) hξ.mem_vectorFields hz (hd h1).differentiableAt
        (by
          filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
          rw [zpow_one]
          exact (hθ.1 b e e').2.2 w hw)
      rw [hη ⟨hz.1, hS⟩, hη h1, h2, zpow_one, (hθ.1 b e e').2.2 z hz]
      ring
  · by_cases hb : e.1.symm z ∈ branches node
    · rw [hη' fun h => h.2 (.inl hb), hη' fun h => h.2 (.inl hb), mul_zero]
    have h0 : φ (e.1.symm z) ≠ framePole false := hzc ▸ OnePoint.coe_ne_infty c
    have h1 : φ (e.1.symm z) ≠ framePole true := hzc ▸ fun h => hc (OnePoint.coe_injective h)
    have hz0 : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ false)ᶜ := ⟨hz, not_or.2 ⟨hb, h0⟩⟩
    have hz1 : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ true)ᶜ := ⟨hz, not_or.2 ⟨hb, h1⟩⟩
    have hp := mdifferentiableAt_chartZero hφ h0
    have h2 := (fieldDerivative_eq hξ.mem_vectorFields hp e (e.1.map_target hz)).symm.trans
      (hξ.fieldDerivative_eq _ c hzc)
    have hp' := (differentiableAt_comp_symm hp e (e.1.map_target hz)).hasDerivAt
    rw [e.1.right_inv hz] at h2 hp'
    have hpc : ((chartZero ∘ φ) ∘ e.1.symm) z = c :=
      (congrArg chartZero hzc).trans (chartZero_coe c)
    have h3 : θ false e =ᶠ[𝓝 z] fun w => ((chartZero ∘ φ) ∘ e.1.symm) w ^ l * θ true e w := by
      filter_upwards [(hO false e).mem_nhds hz0, (hO true e).mem_nhds hz1] with w hw0 hw1
      obtain ⟨c', hc'⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hw0.2 (.inr h)
      rw [hθ.2.1 e w hw0.1 c' (fun h => hw1.2 (.inr (by rw [mem_preimage, ← hc', h]; rfl)))
        hc'.symm, Function.comp_apply, Function.comp_apply, ← hc', chartZero_coe]
    have h4 := h3.deriv_eq.trans (((hasDerivAt_zpow l _ (.inl (hpc.symm ▸ hc))).comp _ hp').fun_mul
      (hd hz1).differentiableAt.hasDerivAt).deriv
    have h5 : c ^ l = c ^ (l - 1) * c := by rw [← zpow_add_one₀ hc, sub_add_cancel]
    have h6 : ((fun x => x ^ l) ∘ (chartZero ∘ φ) ∘ e.1.symm) z = c ^ l := congrArg (· ^ l) hpc
    rw [hη hz0, hη hz1, lieDerivative, lieDerivative, h4, h6, hpc, hθ.2.1 e z hz c hc hzc]
    simp only [frameWeight, if_true, Bool.false_eq_true, if_false]
    linear_combination (-l * c ^ (l - 1) * θ true e z) * h2 + (l * t * θ true e z) * h5
  · have hres {p : Y} (hp : φ p ≠ framePole b) (hpb : p ∈ branches node) {r : ℂ}
        (hr : HasSimpleResidue (θ b) p r) :
        HasSimpleResidue (η b) p (frameWeight t a l b * r) := by
      set e : atlas ℂ Y := ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
      have hs : p ∈ e.1.source := mem_chart_source ℂ p
      have hev : ∀ᶠ z in 𝓝[≠] e.1 p, z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ := by
        have h1 : ∀ᶠ x in 𝓝 p, x ∉ branches node \ {p} :=
          (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
        have h2 := (e.1.continuousAt_symm (e.1.map_source hs)).eventually
          (p := fun x => φ x ≠ framePole b ∧ x ∉ branches node \ {p})
          (by rw [e.1.left_inv hs]; exact (eventually_ne_framePole hφ.continuous hp).and h1)
        filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (e.1.open_target.mem_nhds (e.1.map_source hs))] with z hz hne hzt
        refine ⟨hzt, not_or.2 ⟨fun h => hz.2 ⟨h, fun h' => hne ?_⟩, hz.1⟩⟩
        rw [mem_singleton_iff] at h' ⊢
        rw [← h', e.1.right_inv hzt]
      have h := (hr.const_mul (frameWeight t a l b)).sub
        (tendsto_mul_lie (hev.mono fun z hz => (hd hz).differentiableAt) hr
          (hξe (e.1.map_source hs)) (hξ.eq_zero e _ (e.1.map_source hs) (by
            rwa [e.1.left_inv hs])))
      rw [sub_zero] at h
      refine h.congr' (hev.mono fun z hz => ?_)
      change _ = (z - e.1 p) * η b e z
      rw [hη hz, lieDerivative]
      push_cast
      ring
    obtain ⟨r, h1, h2⟩ := hθ.2.2 b k hk
    refine ⟨frameWeight t a l b * r, hres hk (.inl ⟨k, rfl⟩) h1, ?_⟩
    rw [← mul_neg]
    exact hres (hn k ▸ hk) (.inr ⟨k, rfl⟩) h2

/-- The **torus on the regular differentials with values in `φ^* O(l)`**, if `a` is the weight of
the fibre of `O(l)` at `0`. -/
def formAction [Finite κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hξ : IsTorusField node φ t ξ) (a : ℂ) (l : ℤ) : Module.End ℂ (lineForms node φ l) where
  toFun θ := ⟨_, formAction_mem hφ hn hξ a θ.2⟩
  map_add' θ η := Subtype.ext <| funext₂ fun b e => funext fun z => by
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ
    · have h := deriv_add (analyticAt_of_mem_lineForms hφ.continuous θ.2 hz).differentiableAt
        (analyticAt_of_mem_lineForms hφ.continuous η.2 hz).differentiableAt
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem hz, lieDerivative, h]
      ring
    · simp only [Submodule.coe_add, Pi.add_apply, indicator_of_notMem hz, add_zero]
  map_smul' c θ := Subtype.ext <| funext₂ fun b e => funext fun z => by
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ
    · have h : deriv (c • (θ : Bool → atlas ℂ Y → ℂ → ℂ) b e) z = _ := deriv_const_mul_field c
      simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_mem hz, lieDerivative, h,
        smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_notMem hz, smul_zero]

/-- The image of a differential under the torus, where its coefficient is holomorphic. -/
theorem formAction_apply [Finite κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hξ : IsTorusField node φ t ξ) (a : ℂ) (l : ℤ)
    (θ : lineForms node φ l) {b : Bool} {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ) :
    (formAction hφ hn hξ a l θ : Bool → atlas ℂ Y → ℂ → ℂ) b e z =
      frameWeight t a l b * (θ : Bool → atlas ℂ Y → ℂ → ℂ) b e z -
        lieDerivative 1 ξ ((θ : Bool → atlas ℂ Y → ℂ → ℂ) b) e z :=
  indicator_of_mem hz fun z => frameWeight t a l b * (θ : Bool → atlas ℂ Y → ℂ → ℂ) b e z -
    lieDerivative 1 ξ ((θ : Bool → atlas ℂ Y → ℂ → ℂ) b) e z

/-- The **torus on `H¹(C, φ^* O(l))`**, the dual of the space of regular differentials with values
in `φ^* O(-l)`, if `a` is the weight of the fibre of `O(l)` at `0`. -/
def obstructionAction [Finite κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hξ : IsTorusField node φ t ξ) (a : ℂ) (l : ℤ) :
    Module.End ℂ (Module.Dual ℂ (lineForms node φ (-l))) :=
  -(formAction hφ hn hξ (-a) (-l)).dualMap

end GromovWitten.FixedMaps
