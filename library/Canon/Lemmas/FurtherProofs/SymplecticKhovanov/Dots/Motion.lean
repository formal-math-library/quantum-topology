/-
The cohomology with dots along a motion.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Motion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Comparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Transfer

/-!
# Floer cohomology with dots along a motion

The cohomology with dots of two pairs of subsets that a motion joins is the same.  The conditions
may move too.

## Main results

* `SeidelSmith.JoinedByMotion.exists_dottedMap`: the map of complexes.
* `SeidelSmith.JoinedByMotion.ae_dot_comp`: dots commute with the differential.
* `SeidelSmith.JoinedByMotion.hasDots`: the cohomology with dots.
-/

open Set HeegaardFloer EmbeddedKahler FloerAnalysis MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith.JoinedByMotion

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {L₀ : Set M}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {T₀ T₁ : Set M} {deg₀ deg₁ : M → ℤ}

/-- **The map of Floer complexes along a motion respects dots**, on cohomology, for all systems of
orientations and almost all values. -/
theorem exists_dottedMap (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) (R : Type*) [CommRing R]
    (o₀ : CoherentOrientation {J₀} L₀ T₀) (o₁ : CoherentOrientation {J₁} L₀ T₁) :
    ∃ f : (↥(L₀ ∩ T₀) →₀ R) →ₗ[R] (↥(L₀ ∩ T₁) →₀ R),
      EmbedsCohomology (signedDifferential R o₀ J₀)
        (fun k => Finsupp.supported R R {x | deg₀ x.1 = k}) (signedDifferential R o₁ J₁)
        (fun k => Finsupp.supported R R {x | deg₁ x.1 = k}) f ∧
      ∀ H : PointCondition (d + (1 + 1)) (M × PlanePair), (∀ c, IsClosed (H.fibre c)) → ∀ᵐ c : ℂ,
        (H.onFibre (corners (true, false))).dot R o₁ J₁ c ∘ₗ signedDifferential R o₁ J₁ =
          signedDifferential R o₁ J₁ ∘ₗ (H.onFibre (corners (true, false))).dot R o₁ J₁ c ∧
        ∀ z, signedDifferential R o₀ J₀ z = 0 →
          f ((H.onFibre (corners (true, true))).dot R o₀ J₀ c z) -
            (H.onFibre (corners (true, false))).dot R o₁ J₁ c (f z) ∈
              LinearMap.range (signedDifferential R o₁ J₁) := by
  obtain ⟨hW, hF, hι, hJ, rfl, rfl, rfl, rfl, hs₀, hs₁, hex, hg, hd₀, hd₁, hr₀, hr₁, hf₀, hf₁, hc₀,
    hc₁⟩ := h
  obtain ⟨deg, rfl, rfl⟩ : ∃ deg : ℝ → M → ℤ, deg 0 = deg₀ ∧ deg 1 = deg₁ :=
    ⟨fun r => if r = 0 then deg₀ else deg₁, if_pos rfl, if_neg one_ne_zero⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : T2Space M := hι.1.isEmbedding.t2Space
  obtain ⟨A, hA⟩ := hW.exists_isComparison hF hι hJ hs₀ hs₁ hex hg hd₀ hd₁ hr₀ hr₁
  obtain ⟨V, _, _, _, e, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  obtain ⟨f, hf, hfX⟩ := hA.exists_dottedMap hF hι hJ hs₀ hs₁ hW.isClosed_resting hW.isClosed_moving
    hex hg hf₀ hf₁ hp hp' R o₀ o₁
  have hemb := hconf.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have : SecondCountableTopology (M × PlanePair) := hemb.secondCountableTopology
  refine ⟨f, hf, fun H hH => ?_⟩
  filter_upwards [H.ae_isRegularValue hp hp' hconf.straight hconf.tamedPath hconf.finite_inter
    (hA.hasIndices.hasRegularDiscs hconf.tamedPath.complex.1 hconf.straight hconf.tamedPath hp
      hp')] with c hc using (hfX H c (hH c) hc).2

/-- **Dots commute with the differential** at the end of a motion, for almost all values. -/
theorem ae_dot_comp (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) (R : Type*) [CommRing R]
    (o₁ : CoherentOrientation {J₁} L₀ T₁) {P : PointCondition d M}
    (hP : ∀ c, IsClosed (P.fibre c)) :
    ∀ᵐ c : ℂ, P.dot R o₁ J₁ c ∘ₗ signedDifferential R o₁ J₁ =
      signedDifferential R o₁ J₁ ∘ₗ P.dot R o₁ J₁ c := by
  obtain ⟨o₀⟩ := (h.signedInjection R).1
  obtain ⟨f, -, hf⟩ := h.exists_dottedMap R o₀ o₁
  exact (hf (P.comap (contMDiff_fst.comp contMDiff_ofJoined)) fun c =>
    (hP c).preimage continuous_fst).mono fun c hc => hc.1

/-- **Floer cohomology with dots does not change along a motion.** -/
theorem hasDots (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) {𝕜 : Type} [Field 𝕜]
    {H : Fin m → PointCondition (d + (1 + 1)) (M × PlanePair)}
    (hH : ∀ k c, IsClosed ((H k).fibre c)) {V : DottedSpace 𝕜}
    (hV : HasDots 𝕜 J₀ L₀ T₀ deg₀ (fun k => (H k).onFibre (corners (true, true))) V) :
    HasDots 𝕜 J₁ L₀ T₁ deg₁ (fun k => (H k).onFibre (corners (true, false))) V := by
  obtain ⟨o₀⟩ := hV.nonempty
  obtain ⟨q, hq, hX⟩ := hV.exists_isClassMap o₀
  obtain ⟨-, _, _, _, _, _, _, _, _, _, h₀⟩ := h.exists_isConfinedPair
  obtain ⟨-, _, _, _, _, _, _, _, _, _, h₁⟩ := h.symm.exists_isConfinedPair
  refine hasDots_of_embedsCohomology hq hX hV.dot_eq_zero h₀.finite_inter h₁.finite_inter
    (h.symm.signedInjection 𝕜).1 (fun o₁ k => ?_) (fun o₁ => ?_) fun o₁ => ?_
  · obtain ⟨f, -, hf⟩ := h.exists_dottedMap 𝕜 o₀ o₁
    exact (hf _ (hH k)).mono fun c hc => hc.1
  · obtain ⟨f, hf, hfX⟩ := h.exists_dottedMap 𝕜 o₀ o₁
    exact ⟨f, hf, fun k => (hfX _ (hH k)).mono fun c hc => hc.2⟩
  · obtain ⟨g, hg, -⟩ := h.symm.exists_dottedMap 𝕜 o₁ o₀
    exact ⟨g, hg⟩

end SeidelSmith.JoinedByMotion
