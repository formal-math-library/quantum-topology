/-
Surgery on a framed link of `ℝ³` gives a closed oriented 3-manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryExistence

/-!
# The closed oriented manifold obtained by surgery

Every framed link in `ℝ³`, seen in the 3-sphere, has a result of surgery, and this result is
compact. So every framed link in `ℝ³` is a surgery presentation of a closed oriented 3-manifold.

## Main results

* `Kirby.exists_closedOrientedManifold_isSurgery`: surgery on a framed link in `ℝ³` gives a
  closed oriented 3-manifold.
-/

open scoped Manifold

namespace Kirby

/-- Surgery on a framed link in `ℝ³` gives a closed oriented 3-manifold. -/
theorem exists_closedOrientedManifold_isSurgery {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      IsSurgery L.toSphere M.carrier M.orientation := by
  obtain ⟨M, _, _, _, o, hT2, h⟩ := exists_isSurgery_of_intFramedLink L.toSphere
  have := hT2
  have := h.compactSpace
  exact ⟨⟨M, o⟩, h⟩

end Kirby
