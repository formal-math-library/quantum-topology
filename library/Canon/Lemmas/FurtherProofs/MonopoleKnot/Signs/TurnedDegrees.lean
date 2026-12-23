/-
Gauge transformations keep the degrees of the limits of the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndFactors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Degrees

/-!
# Degrees of limits and gauge transformations

Gauge transformations of the slices keep the degrees of the limits of the linearised monopole
equations.  So they keep the signs of changes of limits at the ends of a four-manifold.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Label.degree_smul`: **the degrees** of the limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.endSign_smul`: the signs of changes of limits.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {N : SliceDatum}

/-- **Gauge transformations keep the degrees** of the limits. -/
theorem Label.degree_smul (p : N.CriticalClass → ZMod 2) (g : N.turns) (s : N.Label) :
    (g • s).degree p = s.degree p :=
  match s with
  | .inl x => congrArg p (Monopole.toClass_smul g x)
  | .inr _ => rfl

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum}
  {ε : κ → ℝ}

/-- **Gauge transformations keep the signs** of changes of limits. -/
theorem SpincBundle.Ends.endSign_smul (W : S.Ends N ε) (hN : ∀ k, (N k).IsRegular)
    (o : ∀ k, (N k).OrientationData) {p : ∀ k, (N k).CriticalClass → ZMod 2}
    (hp : ∀ k a, p k a = (((o k).framing a).n + ((o k).framing a).m : ℕ)) {R : Type*}
    [LinearOrder R] {r : κ → R} {a : (∀ k, (N k).Label) → ZMod 2}
    (ha : ∀ x G, HasParity (W.operators x G) (a x)) (s : ∀ k, (N k).turns) (x : ∀ k, (N k).Label)
    (k : κ) (t : (N k).Label) :
    endSign ε r (fun k s => s.degree (p k)) a (fun k => s k • x k) k (s k • t) =
      endSign ε r (fun k s => s.degree (p k)) a x k t := by
  classical
  obtain ⟨c, hc⟩ := W.exists_hasParity hN o hp
  have h (x) : a x = c + ∑ k, (x k).degree (p k) :=
    (ha x 1).unique (hc x 1) (((W.hasEnds_isMoving hN).2 x).isOperatorClass 1)
  refine endSign_congr (fun k => SliceDatum.Label.degree_smul _ _ _) ?_
    (SliceDatum.Label.degree_smul _ _ _)
  rw [h, h]
  exact congrArg (c + ·) (Finset.sum_congr rfl fun k _ => SliceDatum.Label.degree_smul _ _ _)

end FurtherProofs.MonopoleKnot
