/-
The coefficient of a differential in a holomorphic coordinate.
-/
import Canon.Lemmas.GromovWitten.Hodge.Pairing
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Limit

/-!
# Coefficients in coordinates

A differential is given by its coefficients in the charts of the atlas; at a point it has a
coefficient in any holomorphic coordinate there.  The product of this coefficient with the residue
of a function with a simple pole at the point does not depend on the coordinate.  The coefficients
of a regular differential are holomorphic, with the same residues in all coordinates.

## Main definitions

* `RiemannSurface.coefficient`.

## Main results

* `RiemannSurface.coefficient_eq_mul_deriv`: change of coordinates.
* `RiemannSurface.numerator_mul_coefficient`: the product with a residue.
-/

open Filter Set Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficient at the point `x` of a differential in the coordinate `φ`. -/
def coefficient (φ : OpenPartialHomeomorph X ℂ) (x : X) : (atlas ℂ X → ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun θ := θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) *
    deriv (chartAt ℂ x ∘ φ.symm) (φ x)
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := mul_assoc _ _ _

variable {φ ψ χ : OpenPartialHomeomorph X ℂ} {x : X}

/-- The coefficient in terms of the chart at the point. -/
theorem coefficient_apply (θ : atlas ℂ X → ℂ → ℂ) : coefficient φ x θ =
    θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) *
      deriv (chartAt ℂ x ∘ φ.symm) (φ x) :=
  rfl

/-- A change of coordinates is holomorphic. -/
theorem differentiableAt_coordinate (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    DifferentiableAt ℂ (ψ ∘ φ.symm) (φ x) := by
  refine mdifferentiableAt_iff_differentiableAt.1
    (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (φ x) ?_ ?_)
  · rw [φ.left_inv hxφ]
    exact (contMDiffAt_of_mem_maximalAtlas hψ hxψ).mdifferentiableAt (n := ω) (by simp)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (n := ω) (by simp) (φ x)
      (φ.map_source hxφ) |>.mdifferentiableAt (φ.open_target.mem_nhds (φ.map_source hxφ))

/-- The chain rule for changes of coordinates. -/
theorem deriv_coordinate_mul (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) (hxχ : x ∈ χ.source) :
    deriv (χ ∘ φ.symm) (φ x) = deriv (χ ∘ ψ.symm) (ψ x) * deriv (ψ ∘ φ.symm) (φ x) := by
  have h1 : (ψ ∘ φ.symm) (φ x) = ψ x := congrArg ψ (φ.left_inv hxφ)
  have h2 := deriv_comp (φ x) (h1.symm ▸ differentiableAt_coordinate hψ hχ hxψ hxχ)
    (differentiableAt_coordinate hφ hψ hxφ hxψ)
  rw [h1] at h2
  rw [← h2]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(φ.continuousAt_symm (φ.map_source hxφ)).preimage_mem_nhds
    (by rw [φ.left_inv hxφ]; exact ψ.open_source.mem_nhds hxψ)] with v hv
  simp only [Function.comp_apply, ψ.left_inv hv]

/-- A change of coordinates has nonzero derivative. -/
theorem deriv_coordinate_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    deriv (ψ ∘ φ.symm) (φ x) ≠ 0 := by
  have h := deriv_coordinate_mul hφ hψ hφ hxφ hxψ hxφ
  have h1 : deriv (φ ∘ φ.symm) (φ x) = 1 := by
    refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_) (deriv_id (φ x))
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hxφ)] with v hv
    exact φ.right_inv hv
  rw [h1] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

/-- The difference quotient of a change of coordinates, which takes other points to other points. -/
theorem tendsto_slope_coordinate (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    Tendsto (fun v => (ψ (φ.symm v) - ψ x) / (v - φ x)) (𝓝[≠] φ x) (𝓝 (deriv (ψ ∘ φ.symm) (φ x))) ∧
      Tendsto (ψ ∘ φ.symm) (𝓝[≠] φ x) (𝓝[≠] ψ x) := by
  have hd := differentiableAt_coordinate hφ hψ hxφ hxψ
  have hx : (ψ ∘ φ.symm) (φ x) = ψ x := congrArg ψ (φ.left_inv hxφ)
  have hslope : Tendsto (fun v => (ψ (φ.symm v) - ψ x) / (v - φ x)) (𝓝[≠] φ x)
      (𝓝 (deriv (ψ ∘ φ.symm) (φ x))) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).congr fun v => ?_
    rw [slope_def_field, hx]
    rfl
  refine ⟨hslope, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · have h := hd.continuousAt.tendsto
    rw [hx] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [hslope.eventually_ne (deriv_coordinate_ne_zero hφ hψ hxφ hxψ)] with v hv he
    exact hv (by rw [show ψ (φ.symm v) = ψ x from he, sub_self, zero_div])

variable [RiemannSurface X]

/-- **Change of coordinates.** -/
theorem coefficient_eq_mul_deriv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    (θ : atlas ℂ X → ℂ → ℂ) :
    coefficient φ x θ = coefficient ψ x θ * deriv (ψ ∘ φ.symm) (φ x) := by
  rw [coefficient_apply, coefficient_apply, deriv_coordinate_mul hφ hψ
    (IsManifold.chart_mem_maximalAtlas x) hxφ hxψ (mem_chart_source ℂ x), mul_assoc]

/-- A coefficient vanishes in all coordinates or in none. -/
theorem coefficient_eq_zero_iff (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source)
    {θ : atlas ℂ X → ℂ → ℂ} : coefficient φ x θ = 0 ↔ coefficient ψ x θ = 0 := by
  rw [coefficient_eq_mul_deriv hφ hψ hxφ hxψ,
    mul_eq_zero_iff_right (deriv_coordinate_ne_zero hφ hψ hxφ hxψ)]

variable {ι κ : Type*} {node : κ → X × X}

/-- **The product of residue and coefficient** does not depend on the coordinate. -/
theorem numerator_mul_coefficient [Finite ι] {p : ι → X}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {j : ι} (hj : p j ∈ φ.source)
    (F : polarFunctions node p) (θ : atlas ℂ X → ℂ → ℂ) :
    numerator φ (φ (p j)) F (φ (p j)) * coefficient φ (p j) θ = residueMap node p F j *
      θ ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩ (chartAt ℂ (p j) (p j)) := by
  set χ := chartAt ℂ (p j)
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas (p j)
  have hjχ : p j ∈ χ.source := mem_chart_source ℂ (p j)
  obtain ⟨g, hg, hFg⟩ := residueMap_apply F j
  have h1 := tendsto_mul_of_principalPart hg.continuousAt hFg
  obtain ⟨hslope, hT⟩ := tendsto_slope_coordinate hφ hχ hj hjχ
  have hD := deriv_coordinate_ne_zero hφ hχ hj hjχ
  have hnum : numerator φ (φ (p j)) F (φ (p j)) =
      (deriv (χ ∘ φ.symm) (φ (p j)))⁻¹ * residueMap node p F j := by
    refine Tendsto.limUnder_eq (((hslope.inv₀ hD).mul (h1.comp hT)).congr' ?_)
    filter_upwards [hslope.eventually_ne hD, mem_nhdsWithin_of_mem_nhds
      ((φ.continuousAt_symm (φ.map_source hj)).preimage_mem_nhds
        (by rw [φ.left_inv hj]; exact χ.open_source.mem_nhds hjχ))] with v hv hvs
    have hne : χ (φ.symm v) - χ (p j) ≠ 0 := fun h => hv (by rw [h, zero_div])
    simp only [Function.comp_apply, inv_div]
    rw [show (chartAt ℂ (p j)).symm (χ (φ.symm v)) = φ.symm v from χ.left_inv hvs,
      div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hne]
  rw [hnum, coefficient_apply, mul_comm _ (residueMap node p F j), mul_assoc,
    mul_left_comm _ (θ _ _), inv_mul_cancel₀ hD, mul_one]

/-! ### Regular differentials -/

/-- In a chart of the atlas the coefficient of a regular differential is the given one. -/
theorem coefficient_chart {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ regularOneForms node) (e : atlas ℂ X)
    (hx : x ∈ e.1.source) : coefficient e.1 x θ = θ e (e.1 x) := by
  have h := (hθ.1 ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ e).2.2 (e.1 x) (by simp [hx])
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.1.left_inv hx] at h
  exact h.symm

/-- The coefficient of a regular differential is holomorphic off the points over the nodes. -/
theorem differentiableAt_coefficient [Finite κ] {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms node) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {w : ℂ}
    (hw : w ∈ φ.target) (hb : φ.symm w ∉ branches node) :
    DifferentiableAt ℂ (fun v => coefficient φ (φ.symm v) θ) w := by
  set y := φ.symm w
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y
  have hnear : ∀ᶠ v in 𝓝 w, v ∈ φ.target ∧ φ.symm v ∈ (chartAt ℂ y).source :=
    (φ.open_target.eventually_mem hw).and ((φ.continuousAt_symm hw).preimage_mem_nhds
      ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)))
  have hT : ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ (chartAt ℂ y ∘ φ.symm) v := hnear.mono fun v hv => by
    have h := differentiableAt_coordinate hφ hχ (φ.map_target hv.1) hv.2
    rwa [φ.right_inv hv.1] at h
  have hθd := differentiableAt_of_mem_regularOneForms hθ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
    (mem_chart_target ℂ y) (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
  refine ((hθd.comp w hT.self_of_nhds).mul (Complex.analyticAt_iff_eventually_differentiableAt.2
    hT).deriv.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hnear] with v hv
  rw [coefficient_eq_mul_deriv hφ hχ (φ.map_target hv.1) hv.2,
    coefficient_chart hθ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ hv.2, φ.right_inv hv.1]
  rfl

/-- The residue in any coordinate. -/
theorem HasSimpleResidue.tendsto_coefficient {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms node) {r : ℂ} (hr : HasSimpleResidue θ x r)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hx : x ∈ φ.source) :
    Tendsto (fun v => (v - φ x) * coefficient φ (φ.symm v) θ) (𝓝[≠] φ x) (𝓝 r) := by
  set χ := chartAt ℂ x with hχe
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas x
  have hxχ : x ∈ χ.source := mem_chart_source ℂ x
  have hb := φ.map_source hx
  have hD := deriv_coordinate_ne_zero hφ hχ hx hxχ
  have hnear : ∀ᶠ v in 𝓝 (φ x), v ∈ φ.target ∧ φ.symm v ∈ χ.source :=
    (φ.open_target.eventually_mem hb).and ((φ.continuousAt_symm hb).preimage_mem_nhds
      (by rw [φ.left_inv hx]; exact χ.open_source.mem_nhds hxχ))
  have hT : ∀ᶠ v in 𝓝 (φ x), DifferentiableAt ℂ (χ ∘ φ.symm) v := hnear.mono fun v hv => by
    have h := differentiableAt_coordinate hφ hχ (φ.map_target hv.1) hv.2
    rwa [φ.right_inv hv.1] at h
  obtain ⟨hslope, hpunct⟩ := tendsto_slope_coordinate hφ hχ hx hxχ
  have h := ((hr.comp hpunct).mul (hslope.inv₀ hD)).mul
    ((Complex.analyticAt_iff_eventually_differentiableAt.2 hT).deriv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  rw [inv_mul_cancel_right₀ hD] at h
  refine h.congr' ?_
  filter_upwards [hslope.eventually_ne hD, mem_nhdsWithin_of_mem_nhds hnear] with v hv hvs
  have hne : χ (φ.symm v) - χ x ≠ 0 := fun h => hv (by rw [h, zero_div])
  rw [coefficient_eq_mul_deriv hφ hχ (φ.map_target hvs.1) hvs.2,
    coefficient_chart hθ ⟨χ, chart_mem_atlas ℂ x⟩ hvs.2, φ.right_inv hvs.1]
  simp only [Function.comp_apply, inv_div, ← hχe]
  field_simp

end RiemannSurface
