/-
A thin slide follows when the circles before it are first pushed by sines.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.SlideSteps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Frame

/-!
# Thin slides from pushed cores

A property that does not see the order of the right circles and small translates follows thin
slides as soon as it passes, for small pushes of the turned cores, from the pushed cores to some
thin family.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.isThinSlideInvariant_of_pushed`: the reduction.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve IsCircleWitness)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)
open FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {P : AnalyticBorderedDiagram W → Prop}

/-- **Thin slides from pushed cores.** -/
theorem isThinSlideInvariant_of_pushed (hR : IsRangeInvariant L P) (hT : IsTranslateInvariant L P)
    (hstep : ∀ (H : AnalyticBorderedDiagram W) (Q K : Set (GluedSurface L H))
      (B : SlideFrame (GluedSurface L H) H.genus K) (G : Fin H.genus → ℝ × ℝ → GluedSurface L H),
      Q.Finite → fixedSide L H ∪ Q ⊆ K → IsBandFamily (fixedSide L H ∪ Q) G →
      B.coreCurve = bandCurve G 0 → IsRightNode L H Q (bandCurve G 0) →
      (∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower) →
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
        (circleSet (gluedBased L H).lower) →
      Disjoint (thinCorners B) (circleSet (gluedBased L H).lower) →
      (∀ ν η, IsThinParam B ν η → IsRightSystem L H (thinFamily B ν η) ∧
        IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
          (upperWith L H (thinFamily B ν η))) →
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∃ (h : IsRightNode L H Q (bandCurve G (c, 0))) (ν η : ℝ)
        (_ : IsThinParam B ν η) (h' : IsRightNode L H Q (thinFamily B ν η)),
        P h.diagram → P h'.diagram) :
    IsThinSlideInvariant L P := by
  intro H Q K B hQ hQK h₀ harc hcor hthin
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  have hA : (circleSet (gluedBased L H).lower ∩ circleSet B.coreCurve).Finite := by
    let D := gluedBased L h₀.diagram
    refine (finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).subset
      (inter_subset_inter subset_rfl ?_)
    rw [show D.upper = upperWith L H B.coreCurve from upper_gluedBased h₀.system h₀.crosses]
    refine iUnion_subset fun j => Eq.trans_subset ?_
      (subset_iUnion _ ((upperIndex L H).symm (.inr j)))
    show _ = range (Sum.elim _ B.coreCurve (upperIndex L H ((upperIndex L H).symm (.inr j))))
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨G, hG, hemb, hrange, hoff⟩ := exists_turnedFrame B hA
  let B' : SlideFrame (GluedSurface L H) H.genus K :=
    { B with
      coreCurve := bandCurve G 0
      isSmoothEmbedding_coreCurve := hemb
      range_coreCurve := hrange }
  have hBB : ∀ {ν η}, IsThinParam B' ν η → IsThinParam B ν η := fun hP =>
    ⟨hP.ν_pos, hP.ν_le, hP.ν_unit, hP.ν_height, hP.η_pos, hP.η_le, hP.η_lt⟩
  have hr : ∀ j, range (bandCurve G 0 j) = range (B.coreCurve j) := fun j =>
    (hrange j).trans (B.range_coreCurve j).symm
  have h : IsRightNode L H Q (bandCurve G 0) := h₀.move hQ
    (HS.isSmoothCircleIsotopy_of_range_eq B.isSmoothEmbedding_coreCurve
      (fun j => disjoint_left.2 fun p hp hp' => by
        obtain ⟨θ, rfl⟩ := (B.range_coreCurve j).subset hp
        exact B.isBandFamily_shell.notMem j (θ, 0) (by simp) (hQK hp'))
      h₀.system.disjoint (congrArg range (funext hr)))
    hemb (fun i j hij => by simpa only [hr] using h₀.system.disjoint hij)
    fun q j u t e => by
      refine HS.transverse_of_range_eq ((lowerCircle_spec L H).1 q)
        (B.isSmoothEmbedding_coreCurve j) (hemb j) (hr j) (fun s t' e' => h₀.crosses q j s t' e') e
  have hG' : IsBandFamily (fixedSide L H ∪ Q) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (hQK h)⟩
  obtain ⟨c, hiff, hc, ν, η, hP, h', hPP⟩ :=
    ((hT H Q G hQ hG' h hoff).and (hstep H Q K B' G hQ hQK hG' rfl h hoff harc hcor
      fun ν η hP => hthin ν η (hBB hP))).exists
  exact ⟨ν, η, hBB hP, h', fun hPB =>
    hPP ((hiff hc).1 ((hR H Q _ _ h₀ h (congrArg range (funext fun j => (hr j).symm))).1 hPB))⟩

end FloerTheory.BorderedUniqueness.Slide

end
