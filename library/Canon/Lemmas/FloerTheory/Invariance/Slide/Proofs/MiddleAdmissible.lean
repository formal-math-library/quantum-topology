/-
Lemmas only: the circles before a slide and a thin family make an admissible diagram.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.PairDomains
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# The middle pair of a thin slide is admissible

A periodic domain of the circles before a slide and a thin family that is nowhere negative is, up
to a positive factor, a combination of the thin domains that is nowhere negative, so zero (as in
Ozsváth and Szabó's count for handleslides, Lemma 9.4).

## Main results

* `FloerTheory.Slide.isAdmissible_middle`: the admissibility.
-/

open Set Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinDomain)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ}

/-- **The middle pair of a thin slide is admissible.** -/
theorem isAdmissible_middle (P : IsThinParam B ν η) (hcore : IsDiagramFamily D B.coreCurve)
    (hc : IsDiagramFamily D (thinFamily B ν η))
    (hbc : Crosses B.coreCurve (thinFamily B ν η)) (hwK : range D.w ⊆ K) :
    (withCircles hcore hc hbc).IsAdmissible := by
  intro φ hφ hpos y hy
  obtain ⟨μ, n, hμ, hφn⟩ := exists_mul_eq_sum_thinDomain P
    (withCircles hcore hc hbc).isCurveFamily_lower hwK hcore.exists_mem hφ
  have hdense : Dense (circleSet B.coreCurve ∪ circleSet (thinFamily B ν η))ᶜ := by
    rw [compl_union]
    exact (dense_compl_iUnion_range
      (withCircles hcore hc hbc).isCurveFamily_lower).inter_of_isOpen_right
      (dense_compl_iUnion_range (withCircles hcore hc hbc).isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_range (hc.isSmoothEmbedding k).isEmbedding.continuous).isClosed).isOpen_compl
  have hn : n = 0 := FarFloer.Signs.eq_zero_of_thinDomain_sum_nonneg P n hdense fun p hp =>
    hφn p hp ▸ mul_nonneg hμ.le (hpos p ⟨trivial, hp⟩)
  simpa [hn, hμ.ne'] using hφn y hy.2

end FloerTheory.Slide

end
