/-
Curves other than the leading ones increase a height at a birth.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountedCurves
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingBigon

/-!
# The height of the generators at a birth

The height of the generators that do not pass through the first crossing of a finger increases along
twisted curves without chords.  The domain of a curve from the first generator of a pair becomes one
from the second generator when the small bigon is taken away, so the height increases there as well.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.exists_heights`: the height.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The opposite of a domain without chords leads back. -/
theorem IsChordDomain.neg {x y : H.Generator} {n : H.Surface → ℤ} (h : IsChordDomain H x y n []) :
    IsChordDomain H y x (-n) [] where
  eq_on_regions a ha b hb := congrArg Neg.neg (h.eq_on_regions a ha b hb)
  lt_of_mem _ hρ := absurd hρ List.not_mem_nil
  eq_chordCount s hs t ht hoff := by
    rw [Pi.neg_apply, h.eq_chordCount s hs t ht hoff]
    rfl
  corners p hp := by
    obtain ⟨Ψ, hΨ, hax, he⟩ := h.corners p hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [← neg_sub, ← he]
    simp only [CornerChart.alternatingSum, Pi.neg_apply]
    ring

namespace Isotopy.BirthDisc

variable {D : BirthDisc H} {J : H.StructureFamily} {V : Set H.Surface}

/-- **Heights.** -/
theorem IsFinger.exists_heights (hD : D.IsFinger)
    (hadm : D.twisted.lower.IsProvinciallyAdmissible) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ r : D.twisted.lower.Generator ⊕ D.PairIndex → ℝ,
      (∀ x s, movingCount (H := D.twisted) J (TwistedDiagram.ofLower x)
        (hD.pairs.symm (.inl s)) [] ≠ 0 → .inl x ≠ s → r (.inl x) < r s) ∧
      ∀ p s, H.curveCount J (hD.pairs.symm (.inr p)) (hD.pairs.symm (.inl s)) [] ≠ 0 →
        .inr p ≠ s → r (.inr p) < r s := by
  obtain ⟨r, hr⟩ := hD.exists_height hadm
  have hoff : ∀ s, D.corner (-1) ∉ (hD.unpair (.inl s)).1 := by
    rintro (x | x)
    exacts [corner_notMem_ofLower x (.inr rfl), hD.corner_notMem x.1.2 x.2]
  have hne : ∀ {s t}, s ≠ t → hD.unpair (.inl s) ≠ hD.unpair (.inl t) := fun h e =>
    h (Sum.inl_injective (hD.bijective_unpair.injective e))
  refine ⟨fun s => r (hD.unpair (.inl s)), fun x s h hxs => ?_, fun p s h hps => ?_⟩
  · obtain ⟨n, w, hw⟩ := exists_of_movingCount_ne_zero (H := D.twisted) h
    exact hr _ _ n (hoff _) (hoff _) (hne hxs) (isChordDomain_of_mem_tautMaps hV hJ hw) fun a ha =>
      nonneg_of_mem_tautMaps hJ hw ha
  · obtain ⟨n, C, hC⟩ : ∃ n C,
        C ∈ H.imageModuliSpace J (hD.unpair (.inr p)) (hD.unpair (.inl s)) n [] := by
      by_contra! hall
      have h0 : {C | ∃ n, H.embeddedIndex (hD.unpair (.inr p)) (hD.unpair (.inl s)) n [] = 1 ∧
          C ∈ H.imageModuliSpace J (hD.unpair (.inr p)) (hD.unpair (.inl s)) n []} = ∅ :=
        eq_empty_of_forall_notMem fun C ⟨n, _, hC⟩ => hall n C hC
      exact (AnalyticBorderedDiagram.imageCount_ne_zero_of_curveCount_ne_zero h).2
        ((congrArg (fun s => (ncard s : ZMod 2)) h0).trans (by simp))
    have hc := (isClassFamily_moduliSpace hV hJ).isChordDomain hC
    obtain ⟨-, ⟨X, _, _, Pm, Pp, E, u, v, hu, hn, -⟩, -⟩ := hC
    refine hr _ _ _ (hoff _) (hoff _) (hne hps) ((hD.isChordDomain_bigonDomain p).neg.add hc)
      fun a ha => ?_
    rw [Pi.add_apply, Pi.neg_apply, bigonDomain,
      indicator_of_notMem fun h => ha (.inr (hD.bigon_subset h)), neg_zero, zero_add]
    exact (Boundedness.isPositiveDomain_of_isCurve hu hJ hn).nonneg a fun h => ha (.inl h)

end Isotopy.BirthDisc

end BorderedFloer
