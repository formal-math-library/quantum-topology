/-
One curve joins the two generators of a pair.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingCell
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingHeights

/-!
# The curve of the small bigon

The small bigon is the only class without chords from the first generator of a pair to the second
one.  So if cells carry one curve each, one curve is counted.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.curveCount_pair`: the count.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerTheory.BorderedNice

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}
  {J : H.StructureFamily} {V : Set H.Surface}

/-- **The count.** -/
theorem IsFinger.curveCount_pair (hD : D.IsFinger)
    (hadm : D.twisted.lower.IsProvinciallyAdmissible) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hone : ∀ x y n ρs, Cell H x y ρs n → Boundedness.IsPositiveDomain H x y n →
      ∃ C, H.imageModuliSpace J x y n ρs = {C}) (x : D.PairIndex) :
    H.curveCount J (hD.pairs.symm (.inr x)) (hD.pairs.symm (.inl (.inr x))) [] = 1 := by
  have hb := hD.isChordDomain_bigonDomain x
  have hfam := isClassFamily_moduliSpace hV hJ
  obtain ⟨C, hC⟩ := hone _ _ _ _ (hD.cell x)
    { eq_on_regions := hb.eq_on_regions
      nonneg := fun a _ => indicator_nonneg (fun _ _ => zero_le_one) a
      baseRay := (hD.cell x).baseRay
      corners := hb.corners }
  have key : {O | ∃ n, H.embeddedIndex (hD.unpair (.inr x)) x.1 n [] = 1 ∧
      O ∈ H.imageModuliSpace J (hD.unpair (.inr x)) x.1 n []} = {C} := by
    rw [← hC]
    refine Subset.antisymm ?_ fun O hO => ⟨_, hD.embeddedIndex_bigonDomain x, hO⟩
    rintro O ⟨n, -, hO⟩
    have hn := hfam.isChordDomain hO
    obtain ⟨-, ⟨X, _, _, Pm, Pp, E, u, v, hu, hd, -⟩, -⟩ := id hO
    refine hfam.congr hO fun a ha => ?_
    have h0 := hD.eq_zero_of_isChordDomain hadm (hb.neg.add hn) (fun b h => ?_) ha
    · rw [Pi.add_apply, Pi.neg_apply] at h0
      linarith
    · rw [Pi.add_apply, Pi.neg_apply, bigonDomain,
        indicator_of_notMem fun h' => h (.inr (hD.bigon_subset h')), neg_zero, zero_add]
      exact (Boundedness.isPositiveDomain_of_isCurve hu hJ hd).nonneg b fun h' => h (.inl h')
  exact (AnalyticBorderedDiagram.curveCount_eq_imageCount ⟨V, hV, hJ⟩ _ _ _).trans
    ((congrArg (fun s => (ncard s : ZMod 2)) key).trans (by simp))

end BorderedFloer.Isotopy.BirthDisc
