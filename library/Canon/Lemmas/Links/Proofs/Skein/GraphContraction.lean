import Canon.Lemmas.Skein.SLnWeb.NetworkSum
import Canon.Published.Skein.GraphContraction

/-!
# Contraction of graphs with matrices on the edges

`Skein.SLnWeb.networkSum` contracts the matrices on the edges of a graph with the alternating
tensors at its vertices. It has no factor for the circle components, and an edge gives the entry in
the row of the index at its beginning. `Published.Skein.graphScalar` has also the traces of the
matrices on the circles, and an edge gives the entry in the row of the index at its end. So the
first is the second for the transposed matrices on the graph without its circles.

## Main definitions

* `Published.Links.GraphContraction.withoutCircles`: a graph without its circle components.

## Main results

* `Published.Links.GraphContraction.networkSum_eq`: the contraction without circles.
* `Published.Links.GraphContraction.graphScalar_eq`: the contraction with circles.
-/

namespace Published.Links.GraphContraction

open _root_.Skein

variable {n : ℕ} {K : Type*} [CommRing K] (D : SikoraGraph)

/-- The graph with the same vertices and edges and without circle components. -/
def withoutCircles : SikoraGraph where
  V := D.V
  E := D.E
  L := Empty
  src := D.src
  tgt := D.tgt
  incidenceIndex := D.incidenceIndex
  incidenceIndex_bijOn := D.incidenceIndex_bijOn

/-- **The contractions agree.** `Skein.SLnWeb.networkSum` is `Published.Skein.graphScalar` for the
transposed matrices on the graph without its circle components. -/
theorem networkSum_eq (M : D.E → Matrix (Fin n) (Fin n) K) :
    SLnWeb.networkSum D M =
      Published.Skein.graphScalar (withoutCircles D) (fun e => (M e).transpose) Empty.elim :=
  have : IsEmpty (withoutCircles D).L := inferInstanceAs (IsEmpty Empty)
  (one_mul _).symm.trans (congrArg (· * SLnWeb.networkSum D M) (finprod_of_isEmpty _).symm)

/-- The contraction `Published.Skein.graphScalar` of a graph is the product of the traces of the
matrices on its circles with `Skein.SLnWeb.networkSum` for the transposed matrices on its edges. -/
theorem graphScalar_eq (A : D.E → Matrix (Fin n) (Fin n) K)
    (B : D.L → Matrix (Fin n) (Fin n) K) : Published.Skein.graphScalar D A B =
      (∏ᶠ l, (B l).trace) * SLnWeb.networkSum D fun e => (A e).transpose :=
  rfl

end Published.Links.GraphContraction
