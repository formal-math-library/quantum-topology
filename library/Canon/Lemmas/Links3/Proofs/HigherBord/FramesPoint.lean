import Canon.CobordismGeneral.Slices.Proofs.FieldModel

/-!
# The framed point as a bordism with a field of vectors

Some proofs replace the framed bordisms by bordisms with a continuous field of independent vectors.
A map of diagrams, a weak equivalence at every index, sends the point with its standard framing to
the point of the proofs.

## Main definitions and results

* `Published3.Links.FramesPoint.toFrames`: the comparison of the two models.
* `Published3.Links.FramesPoint.isWeakEquivalence_toFrames_and_point`.
-/

open CategoryTheory Simplicial Opposite HigherBord
open CobordismGeneral.Slices (framesIso framesPoint)
open CobordismLow (objectIndex toContinuousBord)

namespace Published3.Links.FramesPoint

variable (n : ℕ)

/-- The comparison of the framed bordisms with the bordisms with a field of `n` independent
vectors. -/
noncomputable def toFrames : Functor.uncurry.obj (PBordFrGamma n n) ⟶
    CobordismLow.Opens.fieldBord (Canon.Bordism.frameType n n) :=
  toContinuousBord n ≫ (framesIso n).hom

/-- The comparison is a weak equivalence at every index and sends the point with its standard
framing to the point with a field of `n` vectors. -/
theorem isWeakEquivalence_toFrames_and_point :
    (∀ d, HigherCat.IsWeakEquivalence ((toFrames n).app d)) ∧
      ((toFrames n).app (objectIndex n)).app (op ⦋0⦌) (PBordFrGamma.point n) = framesPoint n := by
  refine ⟨fun d => ?_, ?_⟩
  · exact (CobordismLow.isWeakEquivalence_toContinuousBord_app n d).comp
      (HigherCat.isWeakEquivalence_of_isIso _)
  · exact congrArg (((framesIso n).hom.app (objectIndex n)).app (op ⦋0⦌))
      (CobordismLow.toContinuousBord_app_point n)

end Published3.Links.FramesPoint
