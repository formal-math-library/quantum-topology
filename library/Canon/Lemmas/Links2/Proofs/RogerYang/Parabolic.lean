/-
Representations parabolic at the punctures of a surface.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureCharacter
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Skein.RogerYang.Independence.SliceFamily
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Published2.ParabolicRepresentation

/-!
# Representations parabolic at the punctures

For a punctured surface the representations with trace `-2` at the circles of all charts at the
punctures, `Skein.RogerYang.IsParabolicAtPunctures`, and those with trace `-2` at the boundary
circles of one disc around every puncture, `Skein.RogerYang.RelativeVariety.parabolicReps`, are the
official representations parabolic at the punctures.

## Main results

* `Published2.Links.RogerYang.isParabolicAtPunctures_iff`
* `Published2.Links.RogerYang.mem_parabolicReps_iff`
-/

open Set Topology Function Surface
open scoped MatrixGroups

namespace Published2.Links.RogerYang

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The circle of a chart at a puncture goes once around the puncture. -/
theorem isPeripheralLoopAround_circle {E : ℂ → Sbar} (hE : IsEmbedding E) (h₀ : E 0 ∉ range ι)
    (hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → E z ∈ range ι) {c : C(Circle, S)}
    (hc : ∀ z : Circle, ι (c z) = E z) :
    IsPeripheralLoopAround (range ι)ᶜ (E 0) (ι '' range c) := by
  refine ⟨h₀, fun z => E z, hE.comp .subtypeVal, ?_, ⟨⟨0, by simp⟩, by simp, rfl⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩, hc _⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, Circle.norm_coe z, (hc z).symm⟩
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    by_contra h
    exact hz (hmem z z.2 fun h' => h (congrArg E h'))

/-- **The circles of charts at the punctures.**  The representations with trace `-2` at the circles
of all charts at the punctures are the official ones. -/
theorem isParabolicAtPunctures_iff (hS : IsPuncturedSurface ι g n) {x₀ : S}
    (r : FundamentalGroup S x₀ →* SL(2, ℂ)) :
    Skein.RogerYang.IsParabolicAtPunctures ι r ↔ Published2.IsParabolicAtPunctures r := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have hM : ∀ x : Sbar, IsPlanarAt x := fun x => hS.1.isPlanarAt_of_closed x
  constructor
  · intro h f hf hp γ hγ
    obtain ⟨v, hv, hv'⟩ := hp.exists_isPeripheralLoopAround hS.2.1 hS.2.2.1
    obtain ⟨E, c, w, hE, hE₀, hmem, hc, hw, htr⟩ :=
      Skein.RogerYang.exists_chart_trace_eq hM hS.2.1.isEmbedding hf hv' hγ
    rw [← htr]
    exact h E c w hE (hE₀ ▸ hv) hmem hc hw
  · intro h E c w hE h₀ hmem hc hw
    have hE' := isPeripheralLoopAround_circle hE.isEmbedding h₀ (fun z _ => hmem z) hc
    refine h c (fun z z' e => Circle.ext (hE.injective ?_)) ?_ w hw
    · rw [← hc, ← hc, e]
    · exact hE'.isPeripheralLoop hS.2.1.isEmbedding

/-- **One disc around every puncture.**  Let `D k` be disjoint discs around the punctures of the
surface.  The representations with trace `-2` at their boundary circles are the official ones. -/
theorem mem_parabolicReps_iff (hS : IsPuncturedSurface ι g n) {p : ℕ}
    {D : Fin p → EuclideanSpace ℝ (Fin 2) → Sbar} (hD : ∀ k, IsEmbedding (D k))
    (hdisj : Pairwise fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1))
    (hι : range ι = (range fun k => D k 0)ᶜ) {x₀ : S} (r : FundamentalGroup S x₀ →* SL(2, ℂ)) :
    r ∈ Skein.RogerYang.RelativeVariety.parabolicReps ι D x₀ ↔
      Published2.IsParabolicAtPunctures r := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : PathConnectedSpace S := hS.isOfType.pathConnectedSpace
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have he₀ : e 0 = 0 := by simp [e]
  have he (z : ℂ) : ‖e z‖ = ‖z‖ := Complex.orthonormalBasisOneI.repr.norm_map z
  have hec (z : Circle) : e z = circlePlane z := by
    ext i
    fin_cases i <;> simp [e, circlePlane]
  have hmem (k : Fin p) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hz₀ : z ≠ 0) :
      (D k ∘ e) z ∈ range ι := by
    rw [hι]
    rintro ⟨l, hl⟩
    rcases eq_or_ne l k with rfl | hlk
    · exact hz₀ (e.injective (((hD l).injective hl).symm.trans he₀.symm))
    · exact disjoint_left.1 (hdisj hlk) ⟨0, by simp, hl⟩ ⟨e z, by simpa [he] using hz, rfl⟩
  have haround (k : Fin p) {c : C(Circle, S)} (hc : ∀ z, ι (c z) = D k (circlePlane z)) :
      IsPeripheralLoopAround (range ι)ᶜ (D k 0) (ι '' range c) := by
    have h := isPeripheralLoopAround_circle ((hD k).comp e.isEmbedding) (ι := ι) (c := c)
      (by simp [hι, he₀]) (hmem k) fun z => by rw [hc, ← hec]; rfl
    simpa [he₀] using h
  have hinj (k : Fin p) {c : C(Circle, S)} (hc : ∀ z, ι (c z) = D k (circlePlane z)) :
      Injective c := fun z z' h => Circle.ext (e.injective ((hD k).injective (by
    rw [hec, hec, ← hc, ← hc, h])))
  constructor
  · intro h f hf hp γ hγ
    obtain ⟨v, hv, hv'⟩ := hp.exists_isPeripheralLoopAround hS.2.1 hS.2.2.1
    obtain ⟨k, rfl⟩ : v ∈ range fun k => D k 0 := by
      rw [hι] at hv
      exact not_not.1 hv
    have hm (z : Circle) : D k (circlePlane z) ∈ range ι := by
      rw [← hec]
      exact hmem k z (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le) z.coe_ne_zero
    let c : C(Circle, S) := ⟨fun z => hS.2.1.isEmbedding.toHomeomorph.symm ⟨_, hm z⟩,
      hS.2.1.isEmbedding.toHomeomorph.symm.continuous.comp (((hD k).continuous.comp
        (e.continuous.comp continuous_subtype_val |>.congr hec)).subtype_mk _)⟩
    have hc (z : Circle) : ι (c z) = D k (circlePlane z) :=
      congrArg Subtype.val (hS.2.1.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hm z⟩)
    obtain ⟨w, hw⟩ := FundamentalGroup.exists_representsLoop x₀ c
    exact (Skein.KCF.character_eq_of_isPeripheralLoopAround ι hS f c hf (hinj k hc) hv'
      (haround k hc) hγ hw ⟨r, rfl⟩).trans (h k c hc w hw)
  · intro h k c hc w hw
    exact h c (hinj k hc) ((haround k hc).isPeripheralLoop hS.2.1.isEmbedding) w hw

end Published2.Links.RogerYang
