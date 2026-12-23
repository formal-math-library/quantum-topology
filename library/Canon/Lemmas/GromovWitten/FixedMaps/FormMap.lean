/-
Differentials with poles under holomorphic maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.TensorMap
import Canon.Lemmas.GromovWitten.Hodge.Restriction

/-!
# Differentials with poles under holomorphic maps

A holomorphic homeomorphism of open sets carries differentials over, with their residues.

## Main definitions

* `RiemannSurface.formsOn`: the differentials that are holomorphic on an open set.

## Main results

* `RiemannSurface.tensorMap_mem_formsOn`: the image of a differential.
* `RiemannSurface.HasSimpleResidue.tensorMap`: the image has the same residues.
* `RiemannSurface.exists_mem_formsOn`: poles with residue `0` are removable.
-/

open Filter Set StableMappingClass.Moduli
open scoped Topology Manifold

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {U : Set X} {V : Set Y} {θ : atlas ℂ X → ℂ → ℂ}
  {E : OpenPartialHomeomorph X Y} {x : X}

/-- The **differentials that are holomorphic on `U`**, set to `0` elsewhere. -/
def formsOn (U : Set X) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {θ | ∀ e e' : atlas ℂ X, DifferentiableOn ℂ (θ e) (e.1.target ∩ e.1.symm ⁻¹' U) ∧
    EqOn (θ e) 0 (e.1.target ∩ e.1.symm ⁻¹' U)ᶜ ∧ ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z}
  zero_mem' e e' := ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => by
    simp only [Pi.zero_apply, zero_mul]⟩
  add_mem' {a b} ha hb e e' := by
    refine ⟨(ha e e').1.add (hb e e').1, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Pi.add_apply, (ha e e').2.1 hz, (hb e e').2.1 hz, Pi.zero_apply, add_zero]
    · simp only [Pi.add_apply, (ha e e').2.2 z hz, (hb e e').2.2 z hz, add_mul]
  smul_mem' c a ha e e' := by
    refine ⟨(ha e e').1.const_smul c, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [Pi.smul_apply, (ha e e').2.1 hz, Pi.zero_apply, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (ha e e').2.2 z hz, mul_assoc]

/-- A differential is a tensor of degree `1`. -/
theorem isTensorAt_of_mem_formsOn (h : θ ∈ formsOn U) (x : X) : IsTensorAt 1 θ x :=
  fun e e' he he' => by
    have h1 := (h e e').2.2 _ (mem_source_transition he he')
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e'.1.left_inv he'] at h1
    rw [h1, zpow_one]

/-- A differential, set to `0` at more points. -/
theorem indicator_mem_formsOn {V : Set X} (h : θ ∈ formsOn U) (hV : V ⊆ U) :
    (fun e => (e.1.symm ⁻¹' V).indicator (θ e) : atlas ℂ X → ℂ → ℂ) ∈ formsOn V := by
  refine fun e e' => ⟨((h e e').1.mono fun z hz => ⟨hz.1, hV hz.2⟩).congr fun z hz =>
    indicator_of_mem hz.2 _, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzV : z ∈ e.1.symm ⁻¹' V
    · exact (indicator_of_mem hzV _).trans ((h e e').2.1 fun hz' => hz ⟨hz'.1, hzV⟩)
    · exact indicator_of_notMem hzV _
  · have h1 : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := symm_transition e e' hz
    by_cases hzV : e'.1.symm z ∈ V
    · refine (indicator_of_mem (s := e'.1.symm ⁻¹' V) hzV _).trans (((h e e').2.2 z hz).trans ?_)
      exact congrArg (· * _) (indicator_of_mem (s := e.1.symm ⁻¹' V) (by
        rwa [mem_preimage, h1]) _).symm
    · exact (indicator_of_notMem (s := e'.1.symm ⁻¹' V) hzV _).trans ((congrArg (· * _)
        (indicator_of_notMem (s := e.1.symm ⁻¹' V) (by rwa [mem_preimage, h1]) _)).trans
          (zero_mul _)).symm

variable [RiemannSurface X]

/-- The residue depends only on the values next to the point. -/
theorem hasSimpleResidue_congr {η : atlas ℂ X → ℂ → ℂ} {S : Set X} (hS : S.Finite)
    (h : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∉ S → η e z = θ e z) {r : ℂ}
    (hr : HasSimpleResidue θ x r) : HasSimpleResidue η x r := by
  refine hr.congr' ?_
  filter_upwards [(tendsto_chartAt_symm_punctured x).eventually (mem_nhdsWithin_of_mem_nhds
      ((hS.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
    (tendsto_chartAt_symm_punctured x).eventually self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
    with z h1 h2 h3
  rw [h _ z h3 fun h4 => h1 ⟨h4, h2⟩]

/-- **Removable poles**: a differential whose residues vanish at the points of `V` that are not in
`U` is holomorphic on `V`, with other values at these points. -/
theorem exists_mem_formsOn {V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : (V \ U).Finite)
    (h : θ ∈ formsOn U) (h0 : ∀ x ∈ V \ U, HasSimpleResidue θ x 0) :
    ∃ η ∈ formsOn V, ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ U → e.1.symm z ∈ V →
      η e z = θ e z := by
  have hd : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ U → AnalyticAt ℂ (θ e) z :=
    fun e z hz hzU => (h e e).1.analyticAt ((e.1.isOpen_inter_preimage_symm hU).mem_nhds ⟨hz, hzU⟩)
  have ht : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, ∀ᶠ w in 𝓝[≠] z,
      θ e' w = θ e ((e'.1.symm.trans e.1) w) * deriv (e'.1.symm.trans e.1) w := fun e e' z hz => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e'.1.symm.trans e.1).open_source.mem_nhds hz)]
      with w hw using (h e e').2.2 w hw
  have hu : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target ∩ e.1.symm ⁻¹' V, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧
      θ e =ᶠ[𝓝[≠] z] G := fun e z hz => by
    by_cases hzU : e.1.symm z ∈ U
    · exact ⟨θ e, hd e z hz.1 hzU, .rfl⟩
    set x := e.1.symm z
    set e' : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
    set T := e.1.symm.trans e'.1
    have hzT : z ∈ T.source := ⟨hz.1, mem_chart_source ℂ x⟩
    obtain ⟨G, hG, hGθ⟩ := exists_analyticAt_of_tendsto_mul (f := θ e') (c := chartAt ℂ x x) (by
      filter_upwards [(tendsto_chartAt_symm_punctured x).eventually
          (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz.2)),
        (tendsto_chartAt_symm_punctured x).eventually (mem_nhdsWithin_of_mem_nhds
          ((hUV.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
        (tendsto_chartAt_symm_punctured x).eventually self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
        with w h1 h2 h3 h4
      exact (hd e' w h4 (by_contra fun h5 => h2 ⟨⟨h1, h5⟩, h3⟩)).differentiableAt)
      (h0 x ⟨hz.2, hzU⟩)
    have hT := (differentiableOn_transition e' e).analyticAt (T.open_source.mem_nhds hzT)
    refine ⟨fun w => G (T w) * deriv T w, (hG.comp (g := G) (f := T) (x := z) hT).mul hT.deriv, ?_⟩
    have hTne : Tendsto T (𝓝[≠] z) (𝓝[≠] T z) := tendsto_nhdsWithin_iff.2
      ⟨(T.continuousAt hzT).tendsto.mono_left nhdsWithin_le_nhds, T.eventually_ne_nhdsWithin hzT⟩
    filter_upwards [hTne.eventually hGθ, ht e' e z hzT] with w h1 h2
    rw [h2, h1]
  obtain ⟨η, hη, hηθ⟩ := exists_isForm hV hu ht
  exact ⟨η, hη, fun e z hz hzU hzV => hηθ e z ⟨hz, hzV⟩ (hd e z hz hzU).continuousAt⟩

variable [RiemannSurface Y]

/-- **The image of a differential** under a holomorphic homeomorphism onto a closed set. -/
theorem tensorMap_mem_formsOn (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (hc : IsClosed E.target) (hU : IsOpen U) (h : θ ∈ formsOn U)
    (hV : ∀ y ∈ E.target, y ∈ V ↔ E.symm y ∈ U) : tensorMap 1 E θ ∈ formsOn V := by
  refine fun f f' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hy : f.1.symm z ∈ E.target
    · set e : atlas ℂ X := ⟨chartAt ℂ (E.symm (f.1.symm z)), chart_mem_atlas ℂ _⟩
      have he : E.symm (f.1.symm z) ∈ e.1.source := mem_chart_source ℂ _
      refine (differentiableAt_tensorMap (e := e) hE ⟨hz.1, hy⟩
        (.of_forall (isTensorAt_of_mem_formsOn h)) he ((h e e).1.differentiableAt
          ((e.1.isOpen_inter_preimage_symm hU).mem_nhds
            ⟨e.1.map_source he, ?_⟩))).differentiableWithinAt
      rw [mem_preimage, e.1.left_inv he]
      exact (hV _ hy).1 hz.2
    · refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [(f.1.continuousAt_symm hz.1).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hy)]
        with w hw
      exact indicator_of_notMem (fun h' => hw h'.2) _
  · by_cases hy : z ∈ f.1.target ∩ f.1.symm ⁻¹' E.target
    · set e : atlas ℂ X := ⟨chartAt ℂ (E.symm (f.1.symm z)), chart_mem_atlas ℂ _⟩
      have he : E.symm (f.1.symm z) ∈ e.1.source := mem_chart_source ℂ _
      have h0 : θ e (e.1 (E.symm (f.1.symm z))) = 0 := (h e e).2.1 fun h' => hz ⟨hy.1, by
        rw [mem_preimage, hV _ hy.2, ← e.1.left_inv he]
        exact h'.2⟩
      refine (indicator_of_mem hy _).trans ?_
      change θ e (e.1 (E.symm (f.1.symm z))) * _ = 0
      rw [h0, zero_mul]
    · exact indicator_of_notMem hy _
  · have h1 := tensorMap_transition (k := 1) (t := θ) hE hz fun _ => isTensorAt_of_mem_formsOn h _
    rwa [zpow_one] at h1

/-- **The image of a differential has the same residues.** -/
theorem HasSimpleResidue.tensorMap (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target)
    (ht : ∀ x, IsTensorAt 1 θ x) (hx : x ∈ E.source) {r : ℂ} (hr : HasSimpleResidue θ x r) :
    HasSimpleResidue (tensorMap 1 E θ) (E x) r := by
  set e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  set f : atlas ℂ Y := ⟨chartAt ℂ (E x), chart_mem_atlas ℂ (E x)⟩
  set J : ℂ → X := E.symm ∘ f.1.symm
  set c := f.1 (E x)
  have hf : E x ∈ f.1.source := mem_chart_source ℂ _
  have hJc : J c = x := by
    simp only [J, c, Function.comp_apply, f.1.left_inv hf, E.left_inv hx]
  have he : J c ∈ e.1.source := hJc ▸ mem_chart_source ℂ x
  have hc : c ∈ f.1.target ∩ f.1.symm ⁻¹' E.target :=
    ⟨f.1.map_source hf, by rw [mem_preimage, f.1.left_inv hf]; exact E.map_source hx⟩
  have hU := isOpen_tensorMap_domain (f := f) (E := E)
  have hJ := fun w hw => mdifferentiableAt_tensorMap_domain (f := f) (z := w) hE hw
  have hi : InjOn J (f.1.target ∩ f.1.symm ⁻¹' E.target) := fun w hw w' hw' h =>
    f.1.symm.injOn hw.1 hw'.1 (E.symm.injOn hw.2 hw'.2 h)
  have hJe : ∀ᶠ w in 𝓝 c, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w := eventually_of_mem (hU.mem_nhds hc) hJ
  have hT := analyticAt_chart_comp hJe he
  have h0 := deriv_chart_comp_ne_zero hU hc hJ hi he
  set T := e.1 ∘ J
  have hTc : T c = chartAt ℂ x x := congrArg e.1 hJc
  have hslope : Tendsto (fun w => (T w - T c) / (w - c)) (𝓝[≠] c) (𝓝 (deriv T c)) :=
    (hasDerivAt_iff_tendsto_slope.1 hT.differentiableAt.hasDerivAt).congr fun w =>
      slope_def_field T c w
  have hTne : Tendsto T (𝓝[≠] c) (𝓝[≠] chartAt ℂ x x) := tendsto_nhdsWithin_iff.2
    ⟨hTc ▸ hT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [hslope.eventually_ne h0] with w hw h
      exact hw (by rw [hTc, show T w = chartAt ℂ x x from h, sub_self, zero_div])⟩
  have h1 := ((hslope.inv₀ h0).mul
    (hT.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul (hr.comp hTne)
  rw [inv_mul_cancel₀ h0, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hc), hslope.eventually_ne h0,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (tensorAlong_eventuallyEq (k := 1) (t := θ) (.of_forall ht) hJe he)] with w hw hne hwc h2
  have h3 : T w - T c ≠ 0 := fun h => hne (by rw [h, zero_div])
  have h4 : w - c ≠ 0 := sub_ne_zero.2 hwc
  change _ = (w - c) * RiemannSurface.tensorMap 1 E θ f w
  rw [RiemannSurface.tensorMap, indicator_of_mem hw, h2, zpow_one, inv_div, Function.comp_apply,
    ← hTc]
  change _ = (w - c) * (θ e (T w) * deriv T w)
  field_simp
  rfl

/-- **There and back.** -/
theorem tensorMap_symm_tensorMap_of_mem_formsOn (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source)
    (hE' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target) (hs : E.source = univ)
    (h : θ ∈ formsOn U) : tensorMap 1 E.symm (tensorMap 1 E θ) = θ := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · exact tensorMap_symm_tensorMap hE hE' hz (hs ▸ mem_univ _) (isTensorAt_of_mem_formsOn h _)
  · rw [(h e e).2.1 fun h' => hz h'.1]
    exact indicator_of_notMem (fun h' => hz h'.1) _

end RiemannSurface
