/-
Lemmas only: thin slides of the first system off a guard make signed triples on stages.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.SpinTuplesSwap
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerLabels
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.ThinSlideTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts

/-!
# Signed triples of thin slides of the first system

On the surface of a stage let a finite guard of the circles before a slide and the second system
guard all thin families too.  Then one thin family makes with the two systems, the second one first,
a signed triple for the generators of one `Spinᶜ` structure.

## Main results

* `FurtherProofs.ContactClass.exists_isSignedTriple_slide_lower`: the triple.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerTheory
open FloerAnalysis.Isotopy (IsDiagramFamily)
open FarFloer.Signs (SlideFrame IsThinParam thinFamily thinCorners)
open FurtherProofs.FloerNaturality (swapGenerator)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Thin slides of the first system off a guard make signed triples.**  `R` is any property of all
small parameters. -/
theorem exists_isSignedTriple_slide_lower [Fact (1 ≤ (3 : ℝ≥0∞))]
    {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
    {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} (hA : IsSide A.side)
    {K : Set A.diagram.Surface} (B : SlideFrame A.diagram.Surface A.diagram.d K)
    {b : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair B.coreCurve b)
    {Q : Set A.diagram.Surface} (hwK : range A.diagram.w ⊆ K) (hQ : Q.Finite) (hQK : Q ⊆ K)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet b))
    (hcor : Disjoint (thinCorners B) (circleSet b)) (hQg : IsGuard o .hat s A B.coreCurve b Q)
    (hthin : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsSystem (range A.diagram.w) (thinFamily B' ν η) ∧
      A.BoundsIn (closure A.side) (thinFamily B' ν η) ∧ IsGuard o .hat s A (thinFamily B' ν η) b Q)
    (m : Fin A.diagram.k) (R : SlideFrame A.diagram.Surface A.diagram.d K → ℝ → ℝ → Prop)
    (hR : ∀ B', HasSamePants B B' → ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), R B' ν η) :
    ∃ (B' : SlideFrame A.diagram.Surface A.diagram.d K) (_ : HasSamePants B B') (ν η : ℝ)
      (_ : IsThinParam B' ν η) (_ : R B' ν η) (g' : A.IsSystemPair (thinFamily B' ν η) b)
      (hbc : Crosses B.coreCurve (thinFamily B' ν η))
      (h3 : circleSet b ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B' ν η) = ∅),
      ∀ Δ : MultiAnalyticData (lowerStageTriple g g' hbc h3), ∃ Q', Q ⊆ Q' ∧
        IsSignedTriple Δ m (swapGenerator ⁻¹' g.stage.spinSet s)
          (swapGenerator ⁻¹' g'.stage.spinSet s) Q' := by
  have hb := isDiagramFamily_of_isSystem g.upper
  have hcore := isDiagramFamily_of_isSystem g.lower
  have hfam : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      IsDiagramFamily A.diagram (thinFamily B' ν η) :=
    fun B' hB' ν η P => isDiagramFamily_of_isSystem (hthin B' hB' ν η P).1
  have hpair : ∀ B', HasSamePants B B' → ∀ ν η, IsThinParam B' ν η →
      Crosses b (thinFamily B' ν η) → A.IsSystemPair (thinFamily B' ν η) b :=
    fun B' hB' ν η P hac => ⟨rfl, (hthin B' hB' ν η P).1, g.upper, crosses_symm hac,
      (hthin B' hB' ν η P).2.1, g.upper_bounds⟩
  obtain ⟨B', hB', ν, η, P, hRP, hc, hbc, hac, h3, hΔ⟩ := exists_isSignedTriple_thin
    (D := A.diagram) A.k_eq_one m B hb hcore (crosses_symm g.crosses) harc hcor hwK hQ hQK
    (disjoint_union_right.1 hQg.1).2 hfam (fun c => A.spinTuples s c b)
    (fun B' hB' => by
      filter_upwards [Slide.eventually_mem_spinTuples_thin_swap_iff hA hwK hb
        (B := B') (by rwa [hB'.chart, hB'.shape])] with ν hν
      filter_upwards [hν] with η hη P hac hno x hx y hy hT
      have hg' := hpair B' hB' ν η P hac
      show x ∈ A.spinTuples s B.coreCurve b ↔ _
      rw [← hB'.coreCurve]
      exact hη (hB'.coreCurve.symm ▸ hcore) (hfam B' hB' ν η P)
        (hB'.coreCurve.symm ▸ crosses_symm g.crosses) hac hno
        (iff_of_true (hB'.coreCurve.symm ▸ g.stage.placed.lower_null) hg'.stage.placed.lower_null)
        s x y hx hy hT)
    (isClassClosed_spinTuples_dual hA g)
    ((hasLoopGuard_spinTuples_dual hA g hQg).hasDomainAntichain (subset_offCurves_of_disjoint
      (D := Duality.dual g.diagram) (by rw [union_comm]; exact hQg.1)))
    (fun B' hB' ν η P hc hac => isClassClosed_spinTuples_dual hA (hpair B' hB' ν η P hac))
    (fun B' hB' ν η P hc hac => hasLoopGuard_spinTuples_dual hA (hpair B' hB' ν η P hac)
      (hthin B' hB' ν η P).2.2) R hR
  have g' := hpair B' hB' ν η P hac
  refine ⟨B', hB', ν, η, P, hRP, g', hbc, h3, fun Δ => ?_⟩
  obtain ⟨Q', hQ', h⟩ := hΔ Δ
  exact ⟨Q', hQ', (congrArg₂ (IsSignedTriple Δ m · · Q') (preimage_spinTuples_dual g)
    (preimage_spinTuples_dual g')).mp h⟩

end FurtherProofs.ContactClass

end
