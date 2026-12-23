import Canon.Lemmas.QuantumGroup.Positivity.Geometry.LayerLines
import Canon.Published3.LinearAlgebra.PluckerCoordinate

/-!
# The line of minors of a sub bundle

A sub bundle of a trivial bundle, given by echelon frames in the charts of an atlas, has a line
given by the minors of its frames. The components of the vectors on this line are the official
Plücker coordinates of the fibres.

## Main results

* `Published3.Links.PluckerLine.vec_lineFamily`
-/

open HodgeRiemann HodgeRiemann.Configuration

namespace Published3.Links.PluckerLine

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  {h : c.IsValid} {hn : c.IsNested}

/-- **The components of the vectors of the line of minors** are the official Plücker coordinates of
the basis of the fibre that the frame gives. -/
theorem vec_lineFamily (B : EchelonBundle h hn) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (i : Fin B.rank → X) :
    B.lineFamily.vec σ u i = pluckerCoordinate (B.vectors σ u) i :=
  Matrix.det_transpose _

end Published3.Links.PluckerLine
