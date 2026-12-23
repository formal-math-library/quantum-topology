/-
The darts after a slide over a circle that meets regions with base points.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlideMap
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlideStrips

/-!
# The darts after a slide, without the base points

The steps from a dart after a slide do not look at the base points.  A site stays one when the base
points are forgotten, and then no region along the circle slid over has a base point.

## Main definitions

* `FurtherProofs.BorderedSlides.unbased`, `unbasedFrame`, `unbasedSite`: the curves, a frame and a
  site without the base points.

## Main results

* `FurtherProofs.BorderedSlides.slideEquiv_sA`, `slideEquiv_sB`, `slideEquiv_fA`,
  `slideEquiv_fB`: the steps from a dart after a slide.
* `FurtherProofs.BorderedSlides.sameFace_band`: the darts on both sides of the band.
-/

open Set Function Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

variable (H) in
/-- The curves without the base points. -/
@[implicit_reducible]
def unbased : CurveSystem S m 0 := ⟨H.1, H.2.1, Fin.elim0⟩

/-- A frame without the base points. -/
@[implicit_reducible]
def unbasedFrame (F : H.CurveFrame o) : (unbased H).CurveFrame o :=
  ⟨F.isTransverse, F.band, F.isOrientedBand, F.range_core, F.disjoint⟩

/-- A site without the base points. -/
@[implicit_reducible]
def unbasedSite (site : H.SlideSite o) : (unbased H).SlideSite o :=
  { site with base_notMem := fun l => l.elim0 }

variable {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart}

omit [T2Space S] in
/-- The ends of a site stay its ends when the base points are forgotten. -/
theorem areEnds_unbased (hte : site.AreEnds F t e) :
    (unbasedSite site).AreEnds (unbasedFrame F) t e :=
  ⟨hte.1, hte.2, hte.3, hte.4, hte.5, hte.6⟩

/-- Without base points no face is marked. -/
theorem canSlide_unbased (h : (bare F.toSquareMap).CanSlide t e) :
    (unbasedFrame F).toSquareMap.CanSlide t e :=
  ⟨h.parity_eq, h.sameFace, fun ⟨l, _⟩ => l.elim0, fun _ _ ⟨l, _⟩ => l.elim0, h.ne_beyond_beta,
    h.notMem_side⟩

variable (hte : site.AreEnds F t e) (h : (bare F.toSquareMap).CanSlide t e)

/-- The darts after the slide are the same without the base points. -/
theorem slideEquiv_unbased (X : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte X = (unbasedSite site).slideEquiv (areEnds_unbased hte) X := by
  rcases X with x | ⟨x, _ | _⟩ <;> rfl

/-- The step along the α-curve from a dart after a slide. -/
theorem slideEquiv_sA (X : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte (((bare F.toSquareMap).slide t e h).sA X) =
      (site.slidFrame F).edgeStep true (site.slideEquiv hte X) := by
  have key := fun Y => (slideEquiv_unbased hte _).trans
    (SlideSite.slideEquiv_sA (areEnds_unbased hte) (canSlide_unbased h) Y)
  rcases X with x | ⟨x, _ | _⟩
  exacts [key (.inl x), key (.inr (x, false)), key (.inr (x, true))]

/-- The step along the β-curve from a dart after a slide. -/
theorem slideEquiv_sB (X : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte (((bare F.toSquareMap).slide t e h).sB X) =
      (site.slidFrame F).edgeStep false (site.slideEquiv hte X) := by
  have key := fun Y => (slideEquiv_unbased hte _).trans
    (SlideSite.slideEquiv_sB (areEnds_unbased hte) (canSlide_unbased h) Y)
  rcases X with x | ⟨x, _ | _⟩
  exacts [key (.inl x), key (.inr (x, false)), key (.inr (x, true))]

/-- The dart across the α-curve from a dart after a slide. -/
theorem slideEquiv_fA (X : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte (((bare F.toSquareMap).slide t e h).fA X) =
      site.slidSystem.flipDart true (site.slideEquiv hte X) := by
  have key := fun Y => (slideEquiv_unbased hte _).trans
    (SlideSite.slideEquiv_fA (areEnds_unbased hte) (canSlide_unbased h) Y)
  rcases X with x | ⟨x, _ | _⟩
  exacts [key (.inl x), key (.inr (x, false)), key (.inr (x, true))]

/-- The dart across the β-curve from a dart after a slide. -/
theorem slideEquiv_fB (X : F.toSquareMap.SlideDart t e) :
    site.slideEquiv hte (((bare F.toSquareMap).slide t e h).fB X) =
      site.slidSystem.flipDart false (site.slideEquiv hte X) := by
  have key := fun Y => (slideEquiv_unbased hte _).trans
    (SlideSite.slideEquiv_fB (areEnds_unbased hte) (canSlide_unbased h) Y)
  rcases X with x | ⟨x, _ | _⟩
  exacts [key (.inl x), key (.inr (x, false)), key (.inr (x, true))]

include hte h in
/-- The band joins both ends of the edge over which it starts to the ends of the edge slid over. -/
theorem sameFace_band :
    (site.slidFrame F).SameFace (site.oldDart F e) (site.oldDart F (H.flipDart false t)) ∧
      (site.slidFrame F).SameFace (site.oldDart F (F.edgeStep false e))
        (site.oldDart F (H.flipDart false t)) :=
  (SlideSite.sameFace_band (areEnds_unbased hte) (canSlide_unbased h)).2

end FurtherProofs.BorderedSlides
