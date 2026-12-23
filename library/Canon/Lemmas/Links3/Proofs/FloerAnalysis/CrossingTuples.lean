import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel

/-!
# Generators as tuples of parameters

A generator of a Heegaard diagram is a point of `T_α ∩ T_β` in the symmetric product. For the
surgery formula it is written as a tuple of parameters on the curves `β` whose points lie one on
each of the curves `α`. Such a tuple is the same as a point of the official torus
`HeegaardFloer.torus`, and the tuples are the official generators
`FloerAnalysis.PointedDiagram.Generator`.

## Main results

* `Published3.Links.CrossingTuple.isCrossingTuple_iff_mem_torus`: the tuples are the points of the
  torus.
* `Published3.Links.CrossingTuple.mk_generatorEquiv`: the tuples are the generators.
-/

open Set HeegaardFloer
open FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

namespace Published3.Links.CrossingTuple

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- **Crossing tuples are points of the torus.** The points of the curves `c` with parameters `σ`
lie one on each of the sets `A` exactly when their unordered tuple is in the official torus of
`A`. -/
theorem isCrossingTuple_iff_mem_torus {A : Fin d → Set S} {c : Fin d → Circle → S}
    {σ : Fin d → Circle} :
    IsCrossingTuple A c σ ↔ SymmetricProductSpace.mk (fun j => c j (σ j)) ∈ torus A :=
  mk_mem_torus_iff.symm

/-- **Crossing tuples are the generators.** For a pointed Heegaard diagram, the bijection from the
official generators to the crossing tuples takes a generator to the parameters of its points on the
upper curves. -/
theorem mk_generatorEquiv (D : FloerAnalysis.PointedDiagram) (x : D.Generator) :
    SymmetricProductSpace.mk (fun j => D.upper j
      ((generatorEquiv D.isCurveFamily_upper (range ∘ D.lower) x).1 j)) = x.1 :=
  mk_torusParam x.2.2

end Published3.Links.CrossingTuple
