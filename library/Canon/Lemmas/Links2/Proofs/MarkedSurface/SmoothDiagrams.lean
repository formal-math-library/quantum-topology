/-
Laminations and skein algebras of smooth diagrams are the official ones.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Curve
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SkeinAlgebra

/-!
# Smooth diagrams and official diagrams

The proofs about marked surfaces use smooth curves, the official notions sets of points that are
given by topological charts.  On surfaces none of whose components is a sphere with one marked point
isotopy of integer laminations is the same in both settings, and so is the skein algebra at `q = 1`.

## Main results

* `Published2.Links.MarkedSurface.laminationIsotopic_iff`: isotopy of laminations.
* `Published2.Links.MarkedSurface.skeinHom_bijective`: the skein algebras.
-/

open Canon.MarkedSurface (CurveDiagram IntegerLamination)
open MarkedSurface (AmbientIsotopic LaminationIsotopic)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- Ambient isotopic curves of smooth laminations have the same class in the skein algebra of smooth
diagrams. -/
theorem mk_single_eq_of_ambientIsotopic (μ ν : IntegerLamination S) (i : Fin μ.numCurves)
    (j : Fin ν.numCurves)
    (h : AmbientIsotopic (S.marked : Set S.carrier) (μ.component i) (ν.component j)) :
    Canon.MarkedSurface.ClassicalSkeinAlgebra.mk (μ.single i) =
      Canon.MarkedSurface.ClassicalSkeinAlgebra.mk (ν.single j) :=
  ArcIsotopy.mk_single_eq_of_ambientIsotopic (isIrreducible_single μ.isIrreducible i).1
    (isIrreducible_single ν.isIrreducible j).1 h

/-- **Isotopy of laminations is the same in the two parts of the library** on every marked surface none of
whose components is a sphere with one marked point: smooth families of diagrams lead from one
lamination to another one exactly when an ambient isotopy that fixes the marked points does. -/
theorem laminationIsotopic_iff (hS : ¬S.HasOncePuncturedSphereComponent)
    (μ ν : IntegerLamination S) : μ.IsIsotopic ν ↔
      LaminationIsotopic (S.marked : Set S.carrier) μ.weightedImage ν.weightedImage :=
  isIsotopic_iff_of_mk_eq hS mk_single_eq_of_ambientIsotopic μ ν

/-- **The skein algebra of smooth diagrams is the official one** for every marked surface none of
whose components is a sphere with one marked point: sending a diagram to its points is an
isomorphism of rings. -/
theorem skeinHom_bijective (hS : ¬S.HasOncePuncturedSphereComponent) :
    Function.Bijective (skeinHom S) :=
  skeinHom_bijective_of_mk_eq hS mk_single_eq_of_ambientIsotopic

end Published2.Links.MarkedSurface
