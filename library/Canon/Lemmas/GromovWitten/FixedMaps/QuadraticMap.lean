/-
Quadratic differentials under holomorphic maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CurveDeformations
import Canon.Lemmas.GromovWitten.FixedMaps.TensorMap

/-!
# Quadratic differentials under holomorphic maps

A holomorphic homeomorphism of open sets carries quadratic differentials with simple poles to such
differentials.  So a differential can be restricted to the components of a surface.

## Main results

* `RiemannSurface.HasSimpleResidue.exists_tensorMap`: simple poles of tensors of any degree.
* `RiemannSurface.tensorMap_mem_quadraticDifferentials`: the image of a quadratic differential.
-/

open Filter Set StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {k : ℤ} {t : atlas ℂ X → ℂ → ℂ}
  {E : OpenPartialHomeomorph X Y} {x : X} {r : ℂ}

/-- The image of a tensor with a simple pole has a simple pole. -/
theorem HasSimpleResidue.exists_tensorMap (ht : HasSimpleResidue t x r)
    (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target) (hx : x ∈ E.source)
    (htt : ∀ᶠ y in 𝓝[≠] x, IsTensorAt k t y) :
    ∃ r', HasSimpleResidue (tensorMap k E t) (E x) r' := by
  set f : atlas ℂ Y := ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩
  set χ : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hf : E x ∈ f.1.source := mem_chart_source ℂ _
  have hχ : x ∈ χ.1.source := mem_chart_source ℂ _
  set J := E.symm ∘ f.1.symm
  set z₀ := f.1 (E x)
  have hJz : J z₀ = x := by simp only [J, z₀, Function.comp_apply, f.1.left_inv hf, E.left_inv hx]
  have hz₀ : z₀ ∈ f.1.target ∩ f.1.symm ⁻¹' E.target :=
    ⟨f.1.map_source hf, by rw [mem_preimage, f.1.left_inv hf]; exact E.map_source hx⟩
  have hU := isOpen_tensorMap_domain (f := f) (E := E)
  have hJ := fun w hw => mdifferentiableAt_tensorMap_domain (f := f) (z := w) hE hw
  have hi : InjOn J (f.1.target ∩ f.1.symm ⁻¹' E.target) := fun w hw w' hw' h =>
    f.1.symm.injOn hw.1 hw'.1 (E.symm.injOn hw.2 hw'.2 h)
  have hJχ : J z₀ ∈ χ.1.source := hJz.symm ▸ hχ
  have ha := analyticAt_chart_comp (e := χ) (eventually_of_mem (hU.mem_nhds hz₀) hJ) hJχ
  have h0 := deriv_chart_comp_ne_zero (e := χ) hU hz₀ hJ hi hJχ
  have hv : (χ.1 ∘ J) z₀ = χ.1 x := congrArg χ.1 hJz
  set D := deriv (χ.1 ∘ J) z₀
  have h1 : Tendsto (slope (χ.1 ∘ J) z₀) (𝓝[≠] z₀) (𝓝 D) :=
    hasDerivAt_iff_tendsto_slope.1 ha.differentiableAt.hasDerivAt
  have h2 : Tendsto J (𝓝[≠] z₀) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto J (𝓝 z₀) (𝓝 (J z₀)) := (hJ z₀ hz₀).continuousAt
      rw [hJz] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hz₀), self_mem_nhdsWithin] with w hw hne h
      exact hne (hi hw hz₀ (h.trans hJz.symm))
  have h3 : Tendsto (χ.1 ∘ J) (𝓝[≠] z₀) (𝓝[≠] χ.1 x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hv]
      exact ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [h1.eventually_ne h0] with w hw h
      refine hw ?_
      rw [slope_def_field, hv, show (χ.1 ∘ J) w = χ.1 x from h, sub_self, zero_div]
  have h4 := (h1.inv₀ h0).mul ((ht.comp h3).mul
    ((ha.deriv.continuousAt.zpow₀ k (Or.inl h0)).tendsto.mono_left nhdsWithin_le_nhds))
  refine ⟨_, h4.congr' ?_⟩
  filter_upwards [h2.eventually htt, nhdsWithin_le_nhds (hU.mem_nhds hz₀), h1.eventually_ne h0,
    self_mem_nhdsWithin, nhdsWithin_le_nhds ((hJ z₀ hz₀).continuousAt.preimage_mem_nhds
      (χ.1.open_source.mem_nhds hJχ))] with w hwt hwU hws hne hwχ
  have h5 : RiemannSurface.tensorMap k E t f w = t χ (χ.1 (J w)) * deriv (χ.1 ∘ J) w ^ k :=
    (indicator_of_mem hwU _).trans (tensorAlong_eq hwt (hJ w hwU) hwχ)
  rw [h5]
  rw [slope_def_field, hv] at hws ⊢
  change ((χ.1 (J w) - χ.1 x) / (w - z₀))⁻¹ * ((χ.1 (J w) - χ.1 x) * t χ (χ.1 (J w)) *
    deriv (χ.1 ∘ J) w ^ k) = (w - z₀) * (t χ (χ.1 (J w)) * deriv (χ.1 ∘ J) w ^ k)
  have h6 : χ.1 (J w) - χ.1 x ≠ 0 := fun h => hws (by rw [Function.comp_apply, h, zero_div])
  field_simp

variable {q : atlas ℂ X → ℂ → ℂ} {S : Set X} {S' : Set Y}

omit [RiemannSurface X] in
/-- A quadratic differential is a tensor of degree `2`. -/
theorem isTensorAt_of_mem_quadraticDifferentials (hq : q ∈ quadraticDifferentials S) (x : X) :
    IsTensorAt 2 q x := fun e e' he he' => by
  have h := (hq.1 e e').2.2 _ (mem_source_transition he he')
  rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e'.1.left_inv he'] at h

omit [RiemannSurface X] in
/-- A quadratic differential is holomorphic in the charts at the points that are no poles. -/
theorem differentiableAt_of_mem_quadraticDifferentials (hS : IsClosed S)
    (hq : q ∈ quadraticDifferentials S) {e : atlas ℂ X} {x : X} (hx : x ∈ e.1.source)
    (hxS : x ∉ S) : DifferentiableAt ℂ (q e) (e.1 x) :=
  (hq.1 e e).1.differentiableAt ((e.1.symm.isOpen_inter_preimage hS.isOpen_compl).mem_nhds
    ⟨e.1.map_source hx, by rwa [mem_preimage, e.1.left_inv hx]⟩)

/-- **The image of a quadratic differential** under a holomorphic homeomorphism of open sets, the
second of which is closed too. -/
theorem tensorMap_mem_quadraticDifferentials (hS : IsClosed S) (hq : q ∈ quadraticDifferentials S)
    (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target) (hc : IsClosed E.target)
    (hSS : ∀ x ∈ E.source, E x ∈ S' ↔ x ∈ S) :
    tensorMap 2 E q ∈ quadraticDifferentials S' := by
  have ht := isTensorAt_of_mem_quadraticDifferentials hq
  have hmem {y : Y} (hy : y ∈ E.target) : y ∈ S' ↔ E.symm y ∈ S := by
    rw [← hSS _ (E.map_target hy), E.right_inv hy]
  refine ⟨fun f f' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun y hy => ?_⟩
  · by_cases h : f.1.symm z ∈ E.target
    · exact (differentiableAt_tensorMap (e := ⟨_, chart_mem_atlas ℂ _⟩) hE ⟨hz.1, h⟩
        (Eventually.of_forall ht) (mem_chart_source ℂ _)
        (differentiableAt_of_mem_quadraticDifferentials hS hq (mem_chart_source ℂ _) fun h' =>
          hz.2 ((hmem h).2 h'))).differentiableWithinAt
    · refine DifferentiableAt.differentiableWithinAt ?_
      refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(f.1.continuousAt_symm hz.1).preimage_mem_nhds (hc.isOpen_compl.mem_nhds h)]
        with w hw
      exact indicator_of_notMem (fun h' => hw h'.2) _
  · by_cases h : z ∈ f.1.target ∩ f.1.symm ⁻¹' E.target
    · have h1 : f.1.symm z ∈ S' := not_not.1 fun h' => hz ⟨h.1, h'⟩
      have h2 : (E.symm ∘ f.1.symm) z ∈ S := (hmem h.2).1 h1
      refine (indicator_of_mem h _).trans (mul_eq_zero_of_left ?_ _)
      refine (hq.1 _ ⟨_, chart_mem_atlas ℂ ((E.symm ∘ f.1.symm) z)⟩).2.1 fun h' => h'.2 ?_
      exact mem_of_eq_of_mem ((chartAt ℂ _).left_inv (mem_chart_source ℂ _)) h2
    · exact indicator_of_notMem h _
  · exact tensorMap_transition hE hz fun _ => ht _
  · by_cases h : y ∈ E.target
    · obtain ⟨r, hr⟩ := hq.2 _ ((hmem h).1 hy)
      have h1 := hr.exists_tensorMap hE (E.map_target h) (Eventually.of_forall ht)
      rwa [E.right_inv h] at h1
    · have h1 : (chartAt ℂ y).symm ⁻¹' E.targetᶜ ∈ 𝓝 (chartAt ℂ y y) :=
        ((chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)).preimage_mem_nhds
          (hc.isOpen_compl.mem_nhds (by rwa [mem_compl_iff,
            (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]))
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds h1] with z hz
      exact (mul_eq_zero_of_right _ (indicator_of_notMem (fun h' => hz h'.2) _)).symm

end RiemannSurface
