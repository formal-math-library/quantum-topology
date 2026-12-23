import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# Positive bands

A band on an oriented surface, a map of the plane to the surface, is positive in the sense of the
proofs when its differential carries positive frames to positive frames.  Officially it preserves
the orientation of the plane, the product of two lines.

## Main results

* `Published2.Links.PositiveBand.isPositive_iff`: the two conditions agree for all bands.
-/

open scoped ContDiff Manifold

namespace Published2.Links.PositiveBand

/-- A band on an oriented surface is positive in the sense of the proofs exactly when it preserves
orientation as a map of oriented manifolds, the plane `ℝ × ℝ` having the product orientation. -/
theorem isPositive_iff {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Canon.ManifoldOrientation (𝓡 2) F) (b : Canon.SignedBand F) :
    b.IsPositive o ↔ (Manifold.lineOrientation.prod Manifold.lineOrientation).Preserves
      (Manifold.Orientation.ofOther o) b.band := by
  refine forall_congr' fun p => ?_
  have hd : Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p =
      Canon.differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) b.band p := by
    unfold Canon.differential
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have ho : (Manifold.lineOrientation.prod Manifold.lineOrientation).toFun p =
      Canon.prodOrientation Canon.realOrientation Canon.realOrientation :=
    (Canon.prodOrientation_eq_prod (E := ℝ) (F := ℝ) _ _).symm
  rw [Manifold.Orientation.preservesAt_iff_other, hd, ho]
  rfl

end Published2.Links.PositiveBand
