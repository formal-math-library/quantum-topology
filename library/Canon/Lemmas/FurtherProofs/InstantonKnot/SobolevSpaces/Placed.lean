/-
Borders with compact support in the weighted Sobolev spaces over a cylinder which is cut late.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.CutBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Operators

/-!
# Borders in the weighted Sobolev spaces over a cylinder which is cut late

The weighted Sobolev spaces are Banach spaces of sections over the cylinder.  If the cylinder is cut
late, a border of smooth sections with compact support lies on the first piece, and after a
translation it lies on the second one.

## Main results

* `FurtherProofs.InstantonKnot.Official.isPlaced_classBorder`: the first piece.
* `FurtherProofs.InstantonKnot.Official.isPlaced_classBorder_swap`: the second piece.
-/

open scoped ContDiff
open Set Filter InstantonWeb InstantonFloer.Admissible
open SingularInstanton (Border)

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B) {δ : ℝ} (a : ℝ)
  {b : Border (ℝ → FramePair A) (ℝ → FramePair A)} (hb : IsTestBorder P b)

include hb

/-- **Borders with compact support** stay on the first piece of a cylinder which is cut late. -/
theorem isPlaced_classBorder :
    (sobolevRealisation (I := I) g ho hA hB δ).IsPlaced
      (sobolevRealisation (I := I) g ho hA hB δ) atTop
      (MetricFrame.End.laterPieces (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (pairsIn imaginary (valuesIn 3 imaginary))
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate a)
      (fun _ => mapClass (shift 0)) (fun _ => mapClass (shift (-0))) (fun _ => 1)
      (classBorder b) :=
  have h := (exists_realisation (I := I) g ho hA hB δ).choose_spec
  isPlaced_laterPieces g ho hA h.2.2.1 h.2.2.2.1 hb a

/-- **Moved borders with compact support** lie on the second piece. -/
theorem isPlaced_classBorder_swap :
    (sobolevRealisation (I := I) g ho hA hB δ).IsPlaced
      (sobolevRealisation (I := I) g ho hA hB δ) atTop
      (fun i : Ioi (0 : ℝ) => (MetricFrame.End.laterPieces
        (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (pairsIn imaginary (valuesIn 3 imaginary))
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate a i).swap)
      (fun i => mapClass (shift (-(2 * i - 2 * a)))) (fun i => mapClass (shift (2 * i - 2 * a)))
      (fun i => Real.exp (-(δ * (2 * i - 2 * a)))) (classBorder b) :=
  have h := (exists_realisation (I := I) g ho hA hB δ).choose_spec
  isPlaced_laterPieces_swap g ho hA h.2.2.1 h.2.2.2.1 hb a

end FurtherProofs.InstantonKnot.Official
