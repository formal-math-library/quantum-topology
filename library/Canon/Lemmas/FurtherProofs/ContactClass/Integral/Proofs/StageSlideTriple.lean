/-
Lemmas only: thin slides off a guard make signed triples on stages.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.ThinExit
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.ThinSlideTriple

/-!
# Signed triples of thin slides on stages

On the surface of a stage let a finite guard of the first system and the circles before a slide
guard all thin families too.  Then one thin family makes with the two systems a signed triple for
the generators of one `Spinᶜ` structure.

## Main results

* `FurtherProofs.ContactClass.exists_isSignedTriple_slide`: the triple.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerTheory
open FloerAnalysis.Isotopy (IsDiagramFamily)
open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinCorners moveTriple)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Thin slides off a guard make signed triples.**  `R` is any property of all small
parameters. -/
theorem exists_isSignedTriple_slide [Fact (1 ≤ (3 : ℝ≥0∞))] {M : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {A : Stage M} {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} (hA : IsSide A.side)
    {K : Set A.diagram.Surface} (B : SlideFrame A.diagram.Surface A.diagram.d K)
    {a : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a B.coreCurve)
    {Q : Set A.diagram.Surface} (hwK : range A.diagram.w ⊆ K) (hQ : Q.Finite) (hQK : Q ⊆ K)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) (hQg : IsGuard o .hat s A a B.coreCurve Q)
    (hthin : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSystem (range A.diagram.w) (thinFamily B' ν η) ∧
      A.BoundsIn A.sideᶜ (thinFamily B' ν η) ∧ IsGuard o .hat s A a (thinFamily B' ν η) Q)
    (m : Fin A.diagram.k) (R : SlideFrame A.diagram.Surface A.diagram.d K → ℝ → ℝ → Prop)
    (hR : ∀ B', HasSamePants B B' → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), R B' ν η) :
    ∃ (B' : SlideFrame A.diagram.Surface A.diagram.d K) (_ : HasSamePants B B') (ν η : ℝ)
      (_ : IsThinParam B' ν η) (_ : R B' ν η) (g' : A.IsSystemPair a (thinFamily B' ν η))
      (hbc : Crosses B.coreCurve (thinFamily B' ν η))
      (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B' ν η) = ∅),
      ∀ Δ : MultiAnalyticData (stageTriple g g' hbc h3), ∃ Q', Q ⊆ Q' ∧
        IsSignedTriple Δ m (g.stage.spinSet s) (g'.stage.spinSet s) Q' := by
  have ha := isDiagramFamily_of_isSystem g.lower
  have hcore := isDiagramFamily_of_isSystem g.upper
  have hoff : ∀ {b'} (g : A.IsSystemPair a b'), IsGuard o .hat s A a b' Q →
      Q ∪ range A.diagram.w ⊆ offCurves (range ∘ g.diagram.lower) (range ∘ g.diagram.upper) :=
    fun g h => union_subset (subset_offCurves_of_disjoint (D := g.diagram) h.1)
      (range_subset_iff.2 g.diagram.w_notMem)
  have hfam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsDiagramFamily A.diagram (thinFamily B' ν η) := fun B' hB' ν η P =>
    isDiagramFamily_of_isSystem (hthin B' hB' ν η P).1
  have hpair : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      Crosses a (thinFamily B' ν η) → A.IsSystemPair a (thinFamily B' ν η) :=
    fun B' hB' ν η P hac => ⟨rfl, g.lower, (hthin B' hB' ν η P).1, hac, g.lower_bounds,
      (hthin B' hB' ν η P).2.1⟩
  obtain ⟨B', hB', ν, η, P, hRP, hc, hbc, hac, h3, hΔ⟩ := exists_isSignedTriple_thin
    (D := A.diagram) A.k_eq_one m B ha hcore g.crosses harc hcor hwK hQ hQK
    (disjoint_union_right.1 hQg.1).1 hfam (A.spinTuples s a)
    (fun B' hB' => by
      have haA : Disjoint (B'.chart '' segment ℝ (B'.shape.oldRight : ℂ) B'.shape.keptLeft)
          (circleSet a) := by rw [hB'.chart, hB'.shape]; exact harc
      filter_upwards [Slide.eventually_mem_spinTuples_thin_iff hA hwK ha haA] with ν h₁
      filter_upwards [h₁] with η h P hac hno x hx y hy hT
      have hg' := hpair B' hB' ν η P hac
      rw [← hB'.coreCurve]
      exact h (hB'.coreCurve.symm ▸ hcore) (hfam B' hB' ν η P) (hB'.coreCurve.symm ▸ g.crosses)
        hac hno
        (iff_of_true (hB'.coreCurve.symm ▸ g.stage.placed.upper_null) hg'.stage.placed.upper_null)
        s x y hx hy hT)
    (by
      have := Stage.isClassClosed_spinSet (A := g.stage) hA s
      rwa [← preimage_spinTuples_eq_spinSet g] at this)
    (((hQg.hasLoopGuard_spinTuples g hA).mono subset_rfl subset_union_left).hasDomainAntichain
      (hoff g hQg))
    (fun B' hB' ν η P hc hac => by
      have hg' := hpair B' hB' ν η P hac
      have := Stage.isClassClosed_spinSet (A := hg'.stage) hA s
      rwa [← preimage_spinTuples_eq_spinSet hg'] at this)
    (fun B' hB' ν η P hc hac =>
      (hthin B' hB' ν η P).2.2.hasLoopGuard_spinTuples (hpair B' hB' ν η P hac) hA) R hR
  have g' := hpair B' hB' ν η P hac
  refine ⟨B', hB', ν, η, P, hRP, g', hbc, h3, fun Δ => ?_⟩
  rw [← preimage_spinTuples_eq_spinSet g, ← preimage_spinTuples_eq_spinSet g']
  exact hΔ Δ

end FurtherProofs.ContactClass

end
