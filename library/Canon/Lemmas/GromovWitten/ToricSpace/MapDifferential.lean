/-
The differential of a map to a toric threefold, as a map of vector fields to sections.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MapDifferential
import Canon.Lemmas.GromovWitten.ToricSpace.TangentAction

/-!
# The differential of a map to a toric threefold

Let `f` be a map from a nodal curve `C` to the toric threefold `X` of a triangulation.  Its
differential sends an infinitesimal automorphism of `C` to a section of `f^*TX`.

## Main definition

* `GromovWitten.ToricTriangulation.mapDifferential`

## Main result

* `GromovWitten.ToricTriangulation.tangentSectionAction_mapDifferential`: the action of the torus.
-/

open Filter Set RiemannSurface
open scoped Manifold Topology

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] {node : κ → Y × Y} {f : Y → X.ComplexPoints} {S : Set Y}

/-- The derivatives of the coordinates along a vector field are the coefficients of a tangent
vector. -/
theorem fieldDerivative_chart (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (v : atlas ℂ Y → ℂ → ℂ) {σ τ : Fin X.numTriangles} {y : Y} (h : f y ∈ (chart σ).source)
    (h' : f y ∈ (chart τ).source) :
    (fun i => fieldDerivative v (fun x => chart τ (f x) i) y) =
      changeOfFrame σ τ (f y) fun i => fieldDerivative v (fun x => chart σ (f x) i) y := by
  set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have hy : y ∈ e.1.source := mem_chart_source ℂ y
  have hy' : e.1.symm (e.1 y) = y := e.1.left_inv hy
  have hd {ρ : Fin X.numTriangles} (hρ : f y ∈ (chart ρ).source) (i : Fin 3) :=
    (differentiableAt_comp_symm (mdifferentiableAt_chart_comp hf hρ i) e hy).hasDerivAt
  have h1 := hasDerivAt_pi.2 (hd h)
  have h2 : HasFDerivAt (chart τ ∘ X.chartMap σ) (changeOfFrame σ τ (f y)) (chart σ (f y)) := by
    refine DifferentiableAt.hasFDerivAt (mdifferentiableAt_iff_differentiableAt.1 ?_)
    have h3 := chartMap_chart (chart_source (X := X) σ ▸ h)
    exact (mdifferentiableAt_chart (by rwa [h3, ← chart_source])).comp _
      (mdifferentiable_chartMap σ _)
  have h3 := HasFDerivAt.comp_hasDerivAt (e.1 y) (f := fun z i => chart σ (f (e.1.symm z)) i)
    (by rwa [hy']) h1
  have h4 : (fun i => deriv ((fun x => chart τ (f x) i) ∘ e.1.symm) (e.1 y)) =
      changeOfFrame σ τ (f y) fun i => deriv ((fun x => chart σ (f x) i) ∘ e.1.symm) (e.1 y) := by
    refine (hasDerivAt_pi.2 (hd h')).unique (h3.congr_of_eventuallyEq ?_)
    filter_upwards [(e.1.continuousAt_symm (e.1.map_source hy)).eventually
      (p := fun x => f x ∈ (chart σ).source)
      (hy'.symm ▸ ((chart σ).open_source.preimage hf.continuous).mem_nhds h)] with z hz
    exact congrArg (chart τ) (chartMap_chart (chart_source (X := X) σ ▸ hz)).symm
  exact (congrArg (v e (e.1 y) • ·) h4).trans (map_smul _ _ _).symm

/-- The differential of the map `f`, applied to a vector field, is a section. -/
theorem mapDifferential_mem (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hS : branches node ⊆ S)
    {v : atlas ℂ Y → ℂ → ℂ} (hv : v ∈ vectorFieldsVanishing S) :
    (fun σ i => (f ⁻¹' (chart σ).source).indicator
      (fieldDerivative v fun x => chart σ (f x) i)) ∈ tangentSections node f := by
  refine ⟨fun σ i y => ⟨fun hy => ?_,
      fun hy => indicator_of_notMem (s := f ⁻¹' (chart σ).source) hy _⟩,
    fun σ τ y h h' => ?_, fun σ i k => ?_⟩
  · have h := ((chart σ).open_source.preimage hf.continuous).mem_nhds hy
    exact (mdifferentiableAt_fieldDerivative hv.1 (mem_of_superset h fun x hx =>
      mdifferentiableAt_chart_comp hf hx i)).congr_of_eventuallyEq
        (mem_of_superset h fun x hx => indicator_of_mem hx _)
  · have h1 {ρ : Fin X.numTriangles} (hρ : f y ∈ (chart ρ).source) (i : Fin 3) :=
      indicator_of_mem (s := f ⁻¹' (chart ρ).source) hρ (fieldDerivative v fun x => chart ρ (f x) i)
    simp only [h1 h, h1 h']
    exact fieldDerivative_chart hf v h h'
  · have h (y : Y) (hy : y ∈ branches node) : (f ⁻¹' (chart σ).source).indicator
        (fieldDerivative v fun x => chart σ (f x) i) y = 0 :=
      indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (hv.2 y (hS hy)) _
    exact (h _ (.inl ⟨k, rfl⟩)).trans (h _ (.inr ⟨k, rfl⟩)).symm

/-- **The differential of the map `f`**, applied to vector fields that vanish at the nodes. -/
def mapDifferential (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hS : branches node ⊆ S) :
    vectorFieldsVanishing S →ₗ[ℂ] tangentSections node f where
  toFun v := ⟨_, mapDifferential_mem hf hS v.2⟩
  map_add' _ _ := Subtype.ext <| funext₂ fun _ _ =>
    (congrArg _ (funext fun _ => add_mul ..)).trans (indicator_add ..)
  map_smul' c v := Subtype.ext <| funext₂ fun σ i =>
    (congrArg (indicator _) (funext fun _ => mul_assoc ..)).trans (indicator_const_smul _ c
      (fieldDerivative v.1 fun x => chart σ (f x) i))

variable {u : Fin 3 → ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- **The differential of a fixed map respects the torus.** -/
theorem tangentSectionAction_mapDifferential (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hξ : IsTorusField node f u ξ) (hS : branches node ⊆ S) (hξS : ξ ∈ vectorFieldsVanishing S)
    (v : vectorFieldsVanishing S) : tangentSectionAction hf hξ (mapDifferential hf hS v) =
      mapDifferential hf hS (fieldAction ⟨ξ, hξS⟩ v) := by
  refine Subtype.ext (funext₂ fun σ i => funext fun y => ?_)
  by_cases hy : f y ∈ (chart σ).source
  · set p : Y → ℂ := fun x => chart σ (f x) i
    have hev := eventually_mem_source hf.continuous hy
    have h1 : (mapDifferential hf hS v).1 σ i =ᶠ[𝓝 y] fieldDerivative v.1 p :=
      hev.mono fun x hx => indicator_of_mem (s := f ⁻¹' (chart σ).source) hx _
    have h2 : fieldDerivative ξ p =ᶠ[𝓝 y] X.torusWeight u σ (i + 1) • p :=
      hev.mono fun x hx => hξ.fieldDerivative_eq σ i x hx
    have h3 := FixedMaps.fieldDerivative_lieDerivative hξS.1 v.2.1
      (hev.mono fun x hx => mdifferentiableAt_chart_comp hf hx i)
    rw [FixedMaps.fieldDerivative_congr v.1 h2, fieldDerivative_smul] at h3
    refine (tangentSectionAction_apply hf hξ _ i hy).trans (Eq.trans ?_
      (indicator_of_mem (s := f ⁻¹' (chart σ).source) hy _).symm)
    rw [h1.self_of_nhds, FixedMaps.fieldDerivative_congr ξ h1]
    refine Eq.trans ?_ (neg_mul _ _).symm
    refine Eq.trans ?_ (congrArg Neg.neg h3).symm
    ring
  · have h (s : tangentSections node f) : s.1 σ i y = 0 := (s.2.1 σ i y).2 hy
    exact (h _).trans (h _).symm

end GromovWitten.ToricTriangulation
