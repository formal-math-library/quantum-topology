/-
Bands to the left of a space curve and its blackboard framing.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Pieces
import Canon.Published3.Knot.BlackboardField

/-!
# Bands to the left of a space curve

In the proofs a band is a curve in the tangent bundle: the points of its core with the direction of
the band.  The band to the left of a curve in `ℝ³` is the curve with its blackboard framing.

## Main results

* `Published2.Links.PlanarFraming.leftBand_eq`.
-/

open scoped Manifold

namespace Published2.Links.PlanarFraming

/-- **The band to the left of a curve.**  For every curve `c` in `ℝ³`, the band of the proofs to the
left of `c` consists of the points of `c` with the vectors of its official blackboard framing. -/
theorem leftBand_eq (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Canon.JohnsonModel.leftBand c t =
      (⟨c t, Published3.blackboardField c t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  rfl

end Published2.Links.PlanarFraming
