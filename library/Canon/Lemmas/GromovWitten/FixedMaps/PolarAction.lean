/-
The torus on the sections with poles of a line bundle on a nodal curve with a fixed map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MarkAction

/-!
# The torus on sections with poles

Let `φ` be a map of a nodal curve to the sphere that a torus fixes.  The torus acts on the sections
of `φ^* O(l)` with poles, and on the differentials with values in `φ^* O(-l)`.  The sums of residues
that pair them do not change under the torus.

## Main definition

* `GromovWitten.FixedMaps.polarAction`: the torus on the sections with poles.

## Main result

* `GromovWitten.FixedMaps.markPairing_polarAction`
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {t : ℂ} {ξ : atlas ℂ Y → ℂ → ℂ} {R S : Set Y}

/-- The image of a section with poles under the torus is one. -/
theorem polarAction_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hR : R.Finite)
    (hn : Disjoint (branches node) R) (hξ : IsTorusField node φ t ξ) (a : ℂ) {v : Bool → Y → ℂ}
    (hv : v ∈ polarSections node φ l R) :
    (fun b => (R ∪ φ ⁻¹' {framePole b})ᶜ.indicator fun y =>
      frameWeight t a l b * v b y - fieldDerivative ξ (v b) y) ∈ polarSections node φ l R := by
  set u : Bool → Y → ℂ := fun b => (R ∪ φ ⁻¹' {framePole b})ᶜ.indicator fun y =>
    frameWeight t a l b * v b y - fieldDerivative ξ (v b) y
  have hu {b : Bool} {y : Y} (hy : y ∉ R) (hb : φ y ≠ framePole b) :
      u b y = frameWeight t a l b * v b y - fieldDerivative ξ (v b) y :=
    indicator_of_mem (s := (R ∪ φ ⁻¹' {framePole b})ᶜ) (not_or.2 ⟨hy, hb⟩) _
  have hu' {b : Bool} {y : Y} (hy : y ∈ R ∪ φ ⁻¹' {framePole b}) : u b y = 0 :=
    indicator_of_notMem (not_not.2 hy) _
  refine ⟨fun b y => ⟨fun hb => ⟨?_, fun hy => ?_⟩, fun hb => hu' (.inr hb)⟩, fun y z hz hy => ?_,
    fun b k => ?_⟩
  · set e := chartMem y
    have he : e.1.symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
    have hm : _root_.MeromorphicAt (v b ∘ e.1.symm) (chartAt ℂ y y) := ((hv.1 b y).1 hb).1
    have hξe : AnalyticAt ℂ (ξ e) (chartAt ℂ y y) := (hξ.mem_vectorFields e e).1.analyticAt
      (e.1.open_target.mem_nhds (mem_chart_target ℂ y))
    refine (((MeromorphicAt.const (frameWeight t a l b) _).mul hm).sub
      (hξe.meromorphicAt.mul hm.deriv)).congr ?_
    filter_upwards [eventually_chartAt_symm_notMem hR y,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)),
      ((tendsto_chartAt_symm_punctured y).mono_right nhdsWithin_le_nhds).eventually
        (eventually_ne_framePole hφ.continuous hb)] with z h1 h2 h3
    have h4 := fieldDerivative_eq hξ.mem_vectorFields (((hv.1 b _).1 h3).2 h1) e (e.1.map_target h2)
    rw [e.1.right_inv h2] at h4
    exact ((hu h1 h3).trans (congrArg (_ - ·) h4)).symm
  · have h : ∀ᶠ x in 𝓝 y, x ∉ R ∧ φ x ≠ framePole b :=
      inter_mem (hR.isClosed.isOpen_compl.mem_nhds hy) (eventually_ne_framePole hφ.continuous hb)
    exact (((((hv.1 b y).1 hb).2 hy).const_smul (frameWeight t a l b)).sub
      (mdifferentiableAt_fieldDerivative hξ.mem_vectorFields (h.mono fun x hx =>
        ((hv.1 b x).1 hx.2).2 hx.1))).congr_of_eventuallyEq (h.mono fun x hx => hu hx.1 hx.2)
  · by_cases hyR : y ∈ R
    · rw [hu' (.inl hyR), hu' (.inl hyR), mul_zero]
    have h0 : φ y ≠ framePole false := hy ▸ OnePoint.coe_ne_infty z
    have h1 : φ y ≠ framePole true := hy ▸ fun h => hz (OnePoint.coe_injective h)
    rw [hu hyR h0, hu hyR h1, hv.2.1 y z hz hy,
      fieldDerivative_zpow_mul hφ hξ hz hy (((hv.1 true y).1 h1).2 hyR) hv.2.1]
    simp only [frameWeight, if_true, Bool.false_eq_true, if_false]
    ring
  · have h (y : Y) (hy : y ∈ branches node) : u b y = frameWeight t a l b * v b y := by
      by_cases hb : φ y = framePole b
      · rw [hu' (.inr hb), (hv.1 b y).2 hb, mul_zero]
      · have h0 := hξ.eq_zero (chartMem y) (chartAt ℂ y y) (mem_chart_target ℂ y)
          (((chartAt ℂ y).left_inv (mem_chart_source ℂ y)).symm ▸ hy)
        rw [hu (disjoint_left.1 hn hy) hb, fieldDerivative, h0, zero_mul, sub_zero]
    rw [h _ (.inl ⟨k, rfl⟩), h _ (.inr ⟨k, rfl⟩), hv.2.2]

/-- The **torus on the sections with poles** of `φ^* O(l)`, if `a` is the weight of the fibre of
`O(l)` at `0`. -/
def polarAction (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hR : R.Finite) (hn : Disjoint (branches node) R)
    (hξ : IsTorusField node φ t ξ) (a : ℂ) (l : ℤ) : Module.End ℂ (polarSections node φ l R) where
  toFun v := ⟨_, polarAction_mem hφ hR hn hξ a v.2⟩
  map_add' v w := Subtype.ext <| funext₂ fun b y => by
    by_cases hy : y ∈ (R ∪ φ ⁻¹' {framePole b})ᶜ
    · have hy' := not_or.1 hy
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem hy, mul_add,
        fieldDerivative_add ξ (((v.2.1 b y).1 hy'.2).2 hy'.1) (((w.2.1 b y).1 hy'.2).2 hy'.1)]
      ring
    · simp only [Submodule.coe_add, Pi.add_apply, indicator_of_notMem hy, add_zero]
  map_smul' c v := Subtype.ext <| funext₂ fun b y => by
    by_cases hy : y ∈ (R ∪ φ ⁻¹' {framePole b})ᶜ
    · simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_mem hy, smul_eq_mul,
        fieldDerivative_smul, RingHom.id_apply]
      ring
    · simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_notMem hy, smul_zero]

/-- The image of a section under the torus, off the poles and where the frame is defined. -/
theorem polarAction_apply (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hR : R.Finite)
    (hn : Disjoint (branches node) R) (hξ : IsTorusField node φ t ξ) (a : ℂ)
    (v : polarSections node φ l R) {b : Bool} {y : Y} (hy : y ∉ R) (hb : φ y ≠ framePole b) :
    (polarAction hφ hR hn hξ a l v).1 b y =
      frameWeight t a l b * v.1 b y - fieldDerivative ξ (v.1 b) y :=
  indicator_of_mem (s := (R ∪ φ ⁻¹' {framePole b})ᶜ) (not_or.2 ⟨hy, hb⟩) fun y =>
    frameWeight t a l b * v.1 b y - fieldDerivative ξ (v.1 b) y

/-- At the poles the image of a section has the value `0`. -/
theorem polarAction_apply_of_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hR : R.Finite)
    (hn : Disjoint (branches node) R) (hξ : IsTorusField node φ t ξ) (a : ℂ)
    (v : polarSections node φ l R) (b : Bool) {y : Y} (hy : y ∈ R) :
    (polarAction hφ hR hn hξ a l v).1 b y = 0 :=
  indicator_of_notMem (s := (R ∪ φ ⁻¹' {framePole b})ᶜ) (not_not.2 (.inl hy)) fun y =>
    frameWeight t a l b * v.1 b y - fieldDerivative ξ (v.1 b) y

section

variable [Finite κ] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
  (hR : R.Finite) (hnR : Disjoint (branches node) R) (hS : S.Finite) (hξ : IsTorusField node φ t ξ)
  (hξS : ξ ∈ vectorFieldsVanishing S) (a : ℂ) (v : polarSections node φ l R)
  (θ : markForms node φ (-l) S)

/-- The Lie derivative of the product is exact. -/
theorem lineProduct_polarAction {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target)
    (h : e.1.symm z ∉ branches node ∪ S ∪ R) :
    lineProduct φ (polarAction hφ hR hnR hξ a l v).1 θ.1 e z +
      lineProduct φ v.1 (markAction hφ hn hS hξ hξS (-a) (-l) θ).1 e z =
        -1 * deriv (ξ e * lineProduct φ v.1 θ.1 e) z := by
  obtain ⟨hzS, hzR⟩ := not_or.1 h
  have hb := ne_framePole_frameAt φ (e.1.symm z)
  have h1 := ((v.2.1 _ _).1 hb).2 hzR
  have h2 := differentiableAt_comp_symm h1 e (e.1.map_target hz)
  have h3 := fieldDerivative_eq hξ.mem_vectorFields h1 e (e.1.map_target hz)
  rw [e.1.right_inv hz] at h2 h3
  have h4 := ((Filter.EventuallyEq.refl _ (ξ e)).mul
    (markProduct_eventuallyEq v.2.2.1 θ.2 hφ.continuous hz hb)).deriv_eq.trans
      (((hξ.mem_vectorFields e e).1.differentiableAt (e.1.open_target.mem_nhds hz)).hasDerivAt.mul
        (h2.hasDerivAt.mul (analyticAt_of_mem_markForms hφ.continuous hS θ.2 hz hzS
          hb).differentiableAt.hasDerivAt)).deriv
  have h5 := polarAction_apply hφ hR hnR hξ a v hzR hb
  have h6 := markAction_apply hφ hn hS hξ hξS (-a) θ ⟨hz, fun h => h.elim hzS hb⟩
  have h7 (b : Bool) : frameWeight t (-a) (-l) b = -frameWeight t a l b := by
    cases b <;> simp [frameWeight]
    ring
  rw [lineProduct, lineProduct, h4, h5, h6, h3, lieDerivative, h7]
  simp only [Function.comp_apply, Pi.mul_apply]
  push_cast
  ring

/-- **The torus respects the duality**: it turns the sections and the differentials in opposite
directions. -/
theorem markPairing_polarAction {T : Finset Y} (hT : Disjoint (branches node) T) :
    markPairing node φ l S hφ.continuous hS hT R (polarAction hφ hR hnR hξ a l v) θ =
      -markPairing node φ l S hφ.continuous hS hT R v
        (markAction hφ hn hS hξ hξS (-a) (-l) θ) := by
  rw [← add_eq_zero_iff_eq_neg, markPairing_apply, markPairing_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := disjoint_right.1 hT hx
  have h := ((hξ.mem_vectorFields (chartMem x) (chartMem x)).1.analyticAt
    ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))).meromorphicAt.mul
      (meromorphicAt_markProduct hφ.continuous hS v.2 θ.2 hx')
  refine (residue_add (meromorphicAt_markProduct hφ.continuous hS (Subtype.prop _) θ.2 hx')
    (meromorphicAt_markProduct hφ.continuous hS v.2 (Subtype.prop _) hx')).symm.trans
      ((residue_congr ?_).trans ((residue_const_mul h.deriv (-1)).trans
        ((congrArg _ (residue_deriv h)).trans (mul_zero _))))
  have hf : (branches node ∪ S ∪ R).Finite :=
    (((finite_range _).union (finite_range _)).union hS).union hR
  filter_upwards [eventually_chartAt_symm_notMem hf x,
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
    with z h1 h2 using lineProduct_polarAction hφ hn hR hnR hS hξ hξS a v θ h2 h1

end

end GromovWitten.FixedMaps
