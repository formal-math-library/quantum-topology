/-
Trivialisations of a cocycle from local gauges of a bundle with these transition functions.
-/
import Canon.Lemmas.Gauge.Patching.ComplementExtension
import Canon.Lemmas.Gauge.Patching.ExhaustionTrivialisation
import Canon.Lemmas.Gauge.Patching.LocalGauges

/-!
# Trivialisations from local gauges

If local gauges of a bundle over some members of a cover have a given cocycle as transition
functions and the bundle has a gauge over an open set that these members cover, the cocycle is
trivial on that set.  In Uhlenbeck's compactness theorem this makes the limit cocycle trivial on
the annuli round a bubble point.

## Main results

* `GaugePatching.exists_isTrivialisationM_of_localGauges`: the trivialisation.
* `GaugePatching.IsTrivialisationM.inCoordinates`: the same in a chart.
-/

open Set
open scoped Manifold ContDiff Topology Ring

noncomputable section

namespace GaugePatching

universe w

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {κ : Type*} {U : κ → Set M} {gl : κ → κ → M → 𝔸} {W : Set M}

/-- Local gauges `τ a`, `a ∈ F`, with transition functions `gl` and a gauge `θ` over an open set
covered by the members in `F` trivialise the cocycle `gl` there. -/
theorem exists_isTrivialisationM_of_localGauges [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {P : Gauge.MatrixBundle.{w} 𝓘(ℝ, E) M G}
    (hU : ∀ a, IsOpen (U a))
    (hgl : ∀ a b, ∀ x ∈ U a ∩ U b, gl a b x ∈ G ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (gl a b) x)
    (hcoc : ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c, gl a b x * gl b c x = gl a c x)
    (hW : IsOpen W) {θ : P.ι → M → 𝔸} (hθ : P.IsLocalGauge W θ) {F : Set κ}
    (hcov : W ⊆ ⋃ a ∈ F, U a) {τ : κ → P.ι → M → 𝔸}
    (hτ : ∀ a ∈ F, P.IsLocalGauge (W ∩ U a) (τ a))
    (htrans : ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ W ∩ (U a ∩ U b),
      P.gaugeTransition (τ a) (τ b) x = gl a b x) :
    ∃ t : κ → M → 𝔸, IsTrivialisationM (E := E) G U gl W t := by
  classical
  let t : κ → M → 𝔸 := fun a x =>
    if h : ∃ b ∈ F, x ∈ U b then P.gaugeTransition θ (τ h.choose) x * gl h.choose a x else 1
  have key : ∀ a, ∀ b ∈ F, ∀ x ∈ W ∩ U a, x ∈ U b →
      t a x = P.gaugeTransition θ (τ b) x * gl b a x := by
    intro a b hb x hx hxb
    have h : ∃ b ∈ F, x ∈ U b := ⟨b, hb, hxb⟩
    simp only [t, dif_pos h]
    generalize hc : h.choose = c
    have hcF : c ∈ F := hc ▸ h.choose_spec.1
    have hxc : x ∈ U c := hc ▸ h.choose_spec.2
    rw [← hcoc b c a x ⟨⟨hxb, hxc⟩, hx.2⟩, ← htrans b hb c hcF x ⟨hx.1, hxb, hxc⟩, ← mul_assoc,
      Gauge.MatrixBundle.gaugeTransition_mul hG hθ (hτ b hb) (hτ c hcF)
        ⟨⟨hx.1, hx.1, hxb⟩, hx.1, hxc⟩]
  refine ⟨t, fun a x hx => ?_, fun a x hx => ?_, fun a a' x hx => ?_⟩
  · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov hx.1)
    have hn : W ∩ U a ∩ U b ∈ 𝓝 x := ((hW.inter (hU a)).inter (hU b)).mem_nhds ⟨hx, hxb⟩
    refine (ContMDiffAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem hn fun y hy =>
      key a b hb y hy.1 hy.2)).contMDiffWithinAt
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contDiffAt.comp_contMDiffAt
      ((Gauge.MatrixBundle.contMDiffAt_gaugeTransition hG hW (hW.inter (hU b)) hθ (hτ b hb)
        ⟨hx.1, hx.1, hxb⟩).prodMk_space (hgl b a x ⟨hxb, hx.2⟩).2)
  · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov hx.1)
    rw [key a b hb x hx hxb]
    exact G.mul_mem (Gauge.MatrixBundle.gaugeTransition_mem hG hθ (hτ b hb) ⟨hx.1, hx.1, hxb⟩)
      (hgl b a x ⟨hxb, hx.2⟩).1
  · obtain ⟨hxW, ha, ha'⟩ := hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov hxW)
    rw [key a b hb x ⟨hxW, ha⟩ hxb, key a' b hb x ⟨hxW, ha'⟩ hxb, mul_assoc,
      hcoc b a a' x ⟨⟨hxb, ha⟩, ha'⟩]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A trivialisation on the manifold read in a chart is one in the coordinates. -/
theorem IsTrivialisationM.inCoordinates {t : κ → M → 𝔸}
    (ht : IsTrivialisationM (E := E) G U gl W t) {e : OpenPartialHomeomorph M E}
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target) {V : Set E} (hV : V ⊆ e.target)
    (hVW : ∀ z ∈ V, e.symm z ∈ W) :
    IsTrivialisation G (fun a => e.target ∩ e.symm ⁻¹' U a) (fun a b z => gl a b (e.symm z)) V
      fun a z => t a (e.symm z) where
  contDiffOn a := contMDiffOn_iff_contDiffOn.1 ((ht.contMDiffOn a).comp
    (he.mono fun _ hz => hV hz.1) fun z hz => ⟨hVW z hz.1, hz.2.2⟩)
  mem a z hz := ht.mem a _ ⟨hVW z hz.1, hz.2.2⟩
  mul_eq a b z hz := ht.mul_eq a b _ ⟨hVW z hz.1, hz.2.1.2, hz.2.2.2⟩

end GaugePatching
