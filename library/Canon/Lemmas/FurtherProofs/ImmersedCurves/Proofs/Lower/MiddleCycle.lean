/-
Lemmas only: the waves and a band sum have zero differential modulo two at generic paths.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleSlide
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Lower.SlidPair

/-!
# The middle pair of a handleslide

For a band sum of the cores, low and thin, and a small wave of the bands, the diagram of the two
systems is admissible, has at most `2 ^ d` generators and is isotopic to a pair one slide apart.
So its differential modulo two vanishes at generic paths: the sum of its generators, and each
generator alone, is a cycle (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Section 9).

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleCycle`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_middle_hatMatrix_eq_zero`: the vanishing.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based (BasedDiagram AnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open scoped Manifold ContDiff Real
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Lower

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Lower

/-- **The middle pair has zero differential**: below the height and the width of the path, and for
small waves, the waves and a band sum have zero differential modulo two at generic paths. -/
theorem eventually_middle_hatMatrix_eq_zero {D : BasedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w) G)
    {B : Set D.Surface} {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hψw : Disjoint (pathRect ψ δ 1) (range D.w)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
      ∀ (hc : IsDiagramFamily D c), ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
        (hx : CurveFamily.Crosses (bandCurve G (τ, 0)) c) (A : AnalyticData (withCircles hM hc hx)),
        A.HoldsForGenericPath fun J => hatMatrix (withCircles hM hc hx) J = 0 := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hψ.pos)] with ε hε
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hψ.pos)] with η hη c hsum hc
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hsum.pos.2),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with τ hτ0 hτ hτ8
  intro hM hx A
  simp only [mem_Ioi] at hτ0
  simp only [mem_Iio] at hε hη hτ hτ8
  obtain ⟨a, hiso, hemb, hdis, hslide⟩ := exists_slide_bandSum hG hψ hψw hsum hε hη
    (v := (τ, 0)) (by simp [abs_of_pos hτ0]; linarith)
  have hcw : ∀ i, Disjoint (range (c i)) (range D.w) := fun i => disjoint_left.2 fun p hp ⟨m, hm⟩ =>
    hc.w_notMem m (by rw [hm]; exact mem_iUnion.2 ⟨i, hp⟩)
  exact holdsForGenericPath_hatMatrix_eq_zero_of_slide (D := withCircles hM hc hx)
    (isAdmissible_middle hG hψ hψw hsum hε hη hτ0 hτ hM hc hx)
    (natCard_generator_middle_le hG hψ hsum hε hη hτ0 hτ hM hc hx)
    ((isDiagramFamily_lower (withCircles hM hc hx)).move (finite_range D.w).isClosed Subset.rfl
      hiso hemb hdis)
    hiso (HS.isSmoothCircleIsotopy_of_range_eq hc.isSmoothEmbedding hcw hc.disjoint rfl) hslide A

end FloerTheory.BorderedUniqueness.Lower

end FurtherProofs.ImmersedCurves
