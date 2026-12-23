/-
The differential of a map to the sphere, as a map of vector fields to sections.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblySections
import Canon.Lemmas.GromovWitten.FixedMaps.TorusExists
import Canon.Lemmas.RiemannSurface.SphereUnitDisc

/-!
# The differential of a map to the sphere

The tangent bundle of the sphere is the line bundle `O(2)`.  Let `f` be a map from a nodal curve `C`
to the sphere.  Its differential sends an infinitesimal automorphism of `C` to a section of the pull
back of `O(2)`.

## Main definition

* `GromovWitten.FixedMaps.mapDifferential`

## Main result

* `GromovWitten.FixedMaps.sectionAction_mapDifferential`: the action of a torus.
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
  StableMappingClass.Moduli
open RiemannSphereDisc (chartInfty_coe chartInfty_infty)
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The coordinates `z` and `-1 / z` of the sphere.  Their coordinate fields are the two frames of
the tangent bundle `O(2)`. -/
def tangentCoordinate (b : Bool) (p : OnePoint ℂ) : ℂ :=
  if b then -chartInfty p else chartZero p

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {S : Set Y}

/-- A map to the sphere is a holomorphic function in these coordinates. -/
theorem mdifferentiableAt_tangentCoordinate (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {b : Bool} {y : Y}
    (hy : φ y ≠ framePole b) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (tangentCoordinate b ∘ φ) y := by
  cases b with
  | false => exact mdifferentiableAt_chartZero hφ hy
  | true =>
    refine MDifferentiableAt.neg ((mdifferentiableAt_atlas chartInfty_mem_atlas ?_).comp y (hφ y))
    rw [chartInfty_source]
    refine OnePoint.ne_infty_iff_exists.1 fun h => hy ?_
    exact sphereInvHomeomorph.injective (h.trans sphereInv_zero.symm)

variable [RiemannSurface Y]

/-- The two frames differ by the square of the coordinate `z`. -/
theorem fieldDerivative_tangentCoordinate (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (v : atlas ℂ Y → ℂ → ℂ)
    {y : Y} {z : ℂ} (hz : z ≠ 0) (hy : φ y = z) :
    fieldDerivative v (tangentCoordinate false ∘ φ) y =
      z ^ (2 : ℤ) * fieldDerivative v (tangentCoordinate true ∘ φ) y := by
  have h0 : φ y ≠ framePole true := hy ▸ fun h => hz (OnePoint.coe_injective h)
  have h1 : φ y ≠ framePole false := hy ▸ OnePoint.coe_ne_infty z
  have h2 : tangentCoordinate false ∘ φ =ᶠ[𝓝 y]
      (fun w => -w⁻¹) ∘ tangentCoordinate true ∘ φ := by
    filter_upwards [eventually_ne_framePole hφ.continuous h0,
      eventually_ne_framePole hφ.continuous h1] with x hx hx'
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hx'
    have hc0 : c ≠ 0 := fun h => hx (by rw [← hc, h]; rfl)
    simp [tangentCoordinate, ← hc, chartInfty_coe hc0]
  have h3 : (tangentCoordinate true ∘ φ) y = -z⁻¹ := by
    simp [tangentCoordinate, hy, chartInfty_coe hz]
  have h4 : HasDerivAt (fun w : ℂ => -w⁻¹) (z ^ 2) (-z⁻¹) := by
    refine ((hasDerivAt_inv (neg_ne_zero.2 (inv_ne_zero hz))).fun_neg).congr_deriv ?_
    field_simp
  rw [fieldDerivative_congr v h2, fieldDerivative_comp v (mdifferentiableAt_tangentCoordinate hφ h0)
    (h3 ▸ h4.differentiableAt), h3, h4.deriv]
  rfl

/-- The differential of the map `φ`, applied to a vector field, is a section. -/
theorem mapDifferential_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hS : branches node ⊆ S)
    {v : atlas ℂ Y → ℂ → ℂ} (hv : v ∈ vectorFieldsVanishing S) :
    (fun b => {y | φ y ≠ framePole b}.indicator (fieldDerivative v (tangentCoordinate b ∘ φ))) ∈
      lineSections node φ 2 := by
  refine ⟨fun b y => ⟨fun hy => ?_, fun hy => indicator_of_notMem (not_not.2 hy) _⟩,
    fun y z hz hy => ?_, fun b k => ?_⟩
  · have h := eventually_ne_framePole hφ.continuous hy
    exact (mdifferentiableAt_fieldDerivative hv.1 (h.mono fun x hx =>
      mdifferentiableAt_tangentCoordinate hφ hx)).congr_of_eventuallyEq
        (h.mono fun x hx => indicator_of_mem hx _)
  · have h0 : φ y ≠ framePole true := hy ▸ fun h => hz (OnePoint.coe_injective h)
    have h1 : φ y ≠ framePole false := hy ▸ OnePoint.coe_ne_infty z
    simp only [indicator_of_mem (s := {y | φ y ≠ framePole false}) h1,
      indicator_of_mem (s := {y | φ y ≠ framePole true}) h0,
      fieldDerivative_tangentCoordinate hφ v hz hy]
  · have h (y : Y) (hy : y ∈ branches node) : {y | φ y ≠ framePole b}.indicator
        (fieldDerivative v (tangentCoordinate b ∘ φ)) y = 0 :=
      indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (hv.2 y (hS hy)) _
    exact (h _ (.inl ⟨k, rfl⟩)).trans (h _ (.inr ⟨k, rfl⟩)).symm

/-- **The differential of the map `φ`**, applied to vector fields that vanish at the nodes. -/
def mapDifferential (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hS : branches node ⊆ S) :
    vectorFieldsVanishing S →ₗ[ℂ] lineSections node φ 2 where
  toFun v := ⟨_, mapDifferential_mem hφ hS v.2⟩
  map_add' _ _ := Subtype.ext <| funext fun _ =>
    (congrArg _ (funext fun _ => add_mul ..)).trans (indicator_add ..)
  map_smul' c v := Subtype.ext <| funext fun b =>
    (congrArg (indicator _) (funext fun _ => mul_assoc ..)).trans (indicator_const_smul _ c
      (fieldDerivative v.1 (tangentCoordinate b ∘ φ)))

/-- The derivative of a function along a Lie bracket. -/
theorem fieldDerivative_lieDerivative {ξ v : atlas ℂ Y → ℂ → ℂ} (hξ : ξ ∈ vectorFields Y)
    (hv : v ∈ vectorFields Y) {u : Y → ℂ} {y : Y}
    (hu : ∀ᶠ x in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x) :
    fieldDerivative (lieDerivative (-1) ξ v) u y =
      fieldDerivative ξ (fieldDerivative v u) y - fieldDerivative v (fieldDerivative ξ u) y := by
  set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have hy : y ∈ e.1.source := mem_chart_source ℂ y
  have hz := e.1.map_source hy
  have hy' : e.1.symm (e.1 y) = y := e.1.left_inv hy
  have ha := analyticAt_comp_symm e hz (f := u) (by rwa [hy'])
  have h (w : atlas ℂ Y → ℂ → ℂ) (hw : w ∈ vectorFields Y) :
      fieldDerivative w u ∘ e.1.symm =ᶠ[𝓝 (e.1 y)] fun z => w e z * deriv (u ∘ e.1.symm) z := by
    filter_upwards [e.1.open_target.mem_nhds hz, (e.1.continuousAt_symm hz).eventually
      (p := fun x => MDifferentiableAt _ _ u x) (by rwa [hy'])] with z hz' hu'
    have h1 := fieldDerivative_eq hw hu' e (e.1.map_target hz')
    rwa [e.1.right_inv hz'] at h1
  have hd (w : atlas ℂ Y → ℂ → ℂ) (hw : w ∈ vectorFields Y) : DifferentiableAt ℂ (w e) (e.1 y) :=
    differentiableAt_of_mem_vectorFields hw hy
  change (ξ e (e.1 y) * deriv (v e) (e.1 y) + (-1 : ℤ) * deriv (ξ e) (e.1 y) * v e (e.1 y)) *
      deriv (u ∘ e.1.symm) (e.1 y) =
    ξ e (e.1 y) * deriv (fieldDerivative v u ∘ e.1.symm) (e.1 y) -
      v e (e.1 y) * deriv (fieldDerivative ξ u ∘ e.1.symm) (e.1 y)
  rw [(h v hv).deriv_eq, (h ξ hξ).deriv_eq, deriv_fun_mul (hd v hv) ha.deriv.differentiableAt,
    deriv_fun_mul (hd ξ hξ) ha.deriv.differentiableAt]
  push_cast
  ring

variable {t : ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- The torus acts on the coordinates `z` and `-1 / z` by its weights on the frames. -/
theorem IsTorusField.fieldDerivative_tangentCoordinate (hξ : IsTorusField node φ t ξ)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {b : Bool} {y : Y} (hy : φ y ≠ framePole b) :
    fieldDerivative ξ (tangentCoordinate b ∘ φ) y =
      frameWeight t t 2 b * (tangentCoordinate b ∘ φ) y := by
  cases b with
  | false =>
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hy
    refine (hξ.fieldDerivative_eq y z hz.symm).trans ?_
    simp [frameWeight, tangentCoordinate, ← hz]
  | true =>
    have h1 (x : Y) (hx : φ x ≠ framePole true) (hx' : φ x ≠ ∞) :
        fieldDerivative ξ (tangentCoordinate true ∘ φ) x =
          frameWeight t t 2 true * (tangentCoordinate true ∘ φ) x := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx'
      have hz0 : z ≠ 0 := fun h => hx (by rw [← hz, h]; rfl)
      have h2 := (FixedMaps.fieldDerivative_tangentCoordinate hφ ξ hz0 hz.symm).symm.trans
        (hξ.fieldDerivative_eq x z hz.symm)
      have h3 : (tangentCoordinate true ∘ φ) x = -z⁻¹ := by
        simp [tangentCoordinate, ← hz, chartInfty_coe hz0]
      rw [h3, frameWeight, if_pos rfl]
      refine mul_left_cancel₀ (zpow_ne_zero 2 hz0) (h2.trans ?_)
      field_simp
      push_cast
      ring
    by_cases hy' : φ y = ∞
    · set u := tangentCoordinate true ∘ φ with hu
      set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
      have hz := e.1.map_source (mem_chart_source ℂ y)
      have hinv : e.1.symm (e.1 y) = y := e.1.left_inv (mem_chart_source ℂ y)
      have hu0 {x : Y} (hx : φ x = ∞) : u x = 0 := by
        simp [hu, tangentCoordinate, hx, chartInfty_infty]
      have hev := eventually_ne_framePole hφ.continuous hy
      have hud : ∀ᶠ x in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x :=
        hev.mono fun x hx => mdifferentiableAt_tangentCoordinate hφ hx
      have ha := analyticAt_comp_symm e hz (f := u) (by rwa [hinv])
      rw [hu0 hy', mul_zero]
      rcases ha.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
      · refine mul_eq_zero_of_right _ ?_
        have h3 : u ∘ e.1.symm =ᶠ[𝓝 (e.1 y)] fun _ => 0 := h2
        exact h3.deriv_eq.trans (deriv_const _ _)
      · have hc {F : Y → ℂ} (hF : ContinuousAt F y) :
            Tendsto (F ∘ e.1.symm) (𝓝[≠] e.1 y) (𝓝 (F y)) := by
          refine hF.tendsto.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
          have h3 := e.1.continuousAt_symm hz
          rwa [ContinuousAt, hinv] at h3
        have h3 := hc (mdifferentiableAt_fieldDerivative hξ.mem_vectorFields hud).continuousAt
        have h4 := (hc hud.self_of_nhds.continuousAt).const_mul (frameWeight t t 2 true)
        rw [hu0 hy', mul_zero] at h4
        refine tendsto_nhds_unique h3 (h4.congr' ?_)
        have h5 := (e.1.continuousAt_symm hz).eventually
          (p := fun x => φ x ≠ framePole true) (by rwa [hinv])
        filter_upwards [h2, nhdsWithin_le_nhds h5] with z hz1 hz2
        exact (h1 _ hz2 fun h => hz1 (hu0 h)).symm
    · exact h1 y hy hy'

/-- **The differential of a fixed map respects the torus.**  The weight of the torus on the fibre of
the tangent bundle at `0` is `t`. -/
theorem sectionAction_mapDifferential (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hξ : IsTorusField node φ t ξ) (hS : branches node ⊆ S) (hξS : ξ ∈ vectorFieldsVanishing S)
    (v : vectorFieldsVanishing S) : sectionAction hφ hξ t 2 (mapDifferential hφ hS v) =
      mapDifferential hφ hS (fieldAction ⟨ξ, hξS⟩ v) := by
  refine Subtype.ext (funext₂ fun b y => ?_)
  by_cases hy : φ y = framePole b
  · exact ((Subtype.prop (sectionAction hφ hξ t 2 (mapDifferential hφ hS v))).1 b y).2 hy |>.trans
      (((Subtype.prop (mapDifferential hφ hS (fieldAction ⟨ξ, hξS⟩ v))).1 b y).2 hy).symm
  · set u := tangentCoordinate b ∘ φ
    have hev := eventually_ne_framePole hφ.continuous hy
    have hud : ∀ᶠ x in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x :=
      hev.mono fun x hx => mdifferentiableAt_tangentCoordinate hφ hx
    have h1 : (mapDifferential hφ hS v : Bool → Y → ℂ) b =ᶠ[𝓝 y] fieldDerivative v.1 u :=
      hev.mono fun x hx => indicator_of_mem (s := {y | φ y ≠ framePole b}) hx _
    have h2 : fieldDerivative ξ u =ᶠ[𝓝 y] frameWeight t t 2 b • u :=
      hev.mono fun x hx => hξ.fieldDerivative_tangentCoordinate hφ hx
    refine (sectionAction_apply hφ hξ t 2 _ hy).trans (Eq.trans ?_
      (indicator_of_mem (s := {y | φ y ≠ framePole b}) hy _).symm)
    rw [h1.self_of_nhds, fieldDerivative_congr ξ h1]
    have h3 := fieldDerivative_lieDerivative hξS.1 v.2.1 hud
    rw [fieldDerivative_congr v.1 h2, fieldDerivative_smul] at h3
    refine Eq.trans ?_ (neg_mul _ _).symm
    refine Eq.trans ?_ (congrArg Neg.neg h3).symm
    ring

end GromovWitten.FixedMaps
