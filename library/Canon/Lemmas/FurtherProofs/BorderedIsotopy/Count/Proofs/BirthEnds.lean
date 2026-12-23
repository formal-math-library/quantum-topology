/-
The spaces of twisted curves of a birth have evenly many ends for generic structures.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.GenericEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.AtStructure
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.CollisionEnd
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.EndKinds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.Proofs.BirthEquivalence
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.TwoStoryEnd

/-!
# The ends of twisted curves for generic structures

When a finger of a β-circle is pushed over an α-curve, the spaces of twisted curves of index one
have, for a generic structure, finitely and evenly many ends.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.holdsForGenericStructure_hasEvenEnds`: the ends.
-/

open scoped Manifold Topology
open Set Filter Function Metric HeegaardFloer FloerAnalysis FloerTheory.BorderedNice FurtherProofs

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc.IsFinger

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

/-- **The ends of a birth** for a generic structure. -/
theorem holdsForGenericStructure_hasEvenEnds (hD : D.IsFinger) (h : H.IsProvinciallyAdmissible)
    (h' : D.twisted.lower.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J => D.twisted.HasEvenEnds J := by
  have hH : D.twisted.IsBirth := ⟨_, D, rfl⟩
  obtain ⟨W, hW⟩ := exists_isAngularField hH
  intro V hVo hpV hVc
  have hV := hVo.mem_nhds hpV
  have := baireSpace_structuresSplitOver H V
  have : Fact ((1 : ENNReal) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ENNReal) < 3 := by norm_num
  have hp' : (3 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨G₀, hG₀, hd₀, hreg⟩ :=
    TwistedDiagram.exists_isGδ_dense_isRegularStructure_all hp hp' hV hVc hW
  obtain ⟨G₁, hG₁, hd₁, hf⟩ := Strips.finite_images_and_even_ends H h V hVo hpV hVc
  obtain ⟨G₂, hG₂, hd₂, hf'⟩ :=
    Strips.finite_images_and_even_ends D.twisted.lower h' V hVo hpV hVc
  refine ⟨G₀ ∩ (G₁ ∩ G₂), hG₀.inter (hG₁.inter hG₂),
    hd₀.inter_of_Gδ hG₀ (hG₁.inter hG₂) (hd₁.inter_of_Gδ hG₁ hG₂ hd₂), fun K hK => ?_⟩
  obtain ⟨r₀, r₁, r₂⟩ := hreg K hK.1
  have hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.twisted.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0 := fun f hf h0 hpos a ha =>
    hD.eq_zero_of_isPeriodicDomain h' hf h0 hpos ha
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := Strips.secondCountableTopology_symmetricProduct (H := H)
  let iM : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  refine TwistedDiagram.hasEvenEnds (H := D.twisted) (e := id) .id hV K.2 hadm
    (finite_lowerOrbits hW h' hV K.2 fun x y n ρs hne hm => (hf' K hK.2.2 x y n ρs hne hm).1)
    (fun x y ρs => finite_counted h hV K.2
      (fun x y n ρs hne hm => (hf K hK.2.1 x y n ρs hne hm).1) x y ρs)
    (fun x y n ρs m hm => r₀.exists_chart x y n ρs m (by simpa using hm))
    (fun x y n ρs _ _ hi => r₀.exists_tendsto_of_index_zero r₁ r₂ hH hV hW continuous_id
      injective_id hi)
    (fun x y n ρs _ a l v₁ v₂ h => r₀.exists_isEnd_of_isLowerPair r₁ hp hp' hV hVc hW .id h)
    (fun x y n ρs _ a l v₁ v₂ h => r₀.exists_isEnd_of_isUpperPair r₂ D.twist_top hp hp' hV hVc hW
      .id h) (fun x y n ρs hne hm hone v hv => ?_)
    fun x y n ρs _ _ hone => r₀.exists_end_of_index_one r₁ r₂ hH hV hW continuous_id injective_id
      hone
  obtain ⟨l, τ, hv⟩ | ⟨l, hv⟩ := hv
  · exact r₀.exists_isEndAt_of_join_or_shuffle hH hVo hpV hVc hne hone hp hp' hv
  · exact exists_isEndAt_of_collision hH .id hVo hpV hVc r₀ hp hp' hne hm hone hv

end BorderedFloer.Isotopy.BirthDisc.IsFinger
