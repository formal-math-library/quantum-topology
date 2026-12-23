/-
The manifold of a zero surgery.
-/
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.LongitudeSurgery
import Canon.Lemmas.Manifold3.SurgeryIsotopic
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeFraming
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeKnot

/-!
# The manifold of a zero surgery

`FurtherNotions.KnotFloer.IsZeroSurgery` speaks of diagrams alone: the manifold `Y₀` of the second
diagram is not said to be a surgery.  It is the surgery on the knot of the marked diagram with
coefficient zero.

## Main results

* `FurtherNotions.KnotFloer.IsZeroSurgery.exists_isOrientedDehnSurgery`: **the surgery.**
-/

open scoped Manifold ContDiff
open HeegaardFloer Manifold3

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀] [CompactSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {D₀ : AnalyticDiagram o₀}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface} {P : Y₀ → ℤ}

/-- **The manifold of a zero surgery is the surgery on the knot with coefficient zero.**  If `D`
with the second basepoint `z` is a diagram of the knot `K` and `D₀` is the diagram of a zero
surgery, the manifold of `D₀` is the surgery on `K` along a Seifert-framed tube. -/
theorem IsZeroSurgery.exists_isOrientedDehnSurgery (h : IsZeroSurgery D z c D₀ e P)
    {K : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧
      IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) o₀ := by
  obtain ⟨i, j, ht⟩ := h.isZeroSurgeryTriple
  obtain ⟨K', hK'⟩ := exists_surfaceKnot D (ht.isTwoHandleTriple.1.1.2.2.2.1.1 j)
  obtain ⟨U, hU, hM⟩ := FloerAnalysis.TwoHandleLink.exists_isOrientedDehnSurgery h.hasSameLowerHalf
    h.range_upper ht.isTwoHandleTriple.1 ht.ncard_eq_one hK'
  obtain ⟨Φ, hΦ, hΦK⟩ := exists_isotopic_longitude hK ht hK'
  exact hM.exists_isZeroFramed_of_isotopic (ht.isZeroFramed hK' hU) hΦ hΦK

end FurtherNotions.KnotFloer
