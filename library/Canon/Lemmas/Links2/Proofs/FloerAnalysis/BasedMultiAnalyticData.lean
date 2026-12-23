import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.Links2.Proofs.BasedDiagram.Basic
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.BasedMultiDiagram

/-!
# Analytic data of multi-diagrams without a count of circles

The official multi-diagrams `FloerAnalysis.MultiDiagram` are the multi-diagrams
`FarFloer.Based.MultiDiagram` with `d + 1 = g + k`, by `BasedMultiDiagram.officialEquiv`.  For these
the analytic data `FarFloer.Based.MultiAnalyticData` are the official ones, and so are the diagrams
of the pairs of families.

## Main results

* `analyticDataEquiv`: the analytic data are the official ones.
* `pair_officialEquiv`: the diagrams of the pairs of families are the official ones.
-/

open FloerAnalysis

namespace Published2.Links.BasedMultiDiagram

variable {n : ℕ} (D : {D : FarFloer.Based.MultiDiagram n // D.d + 1 = D.genus + D.k})

/-- The diagram of two families of a multi-diagram with the count of circles is the official pointed
diagram of these two families. -/
theorem pair_officialEquiv (i j : Fin n) (h : i ≠ j) :
    D.1.pair i j h = (BasedDiagram.equiv ((officialEquiv D).pair i j h)).1 :=
  rfl

/-- The analytic data of a multi-diagram with the count of circles are those of the official
multi-diagram: the marked points, the open set `V` and the metric stay the same. -/
def analyticDataEquiv :
    FarFloer.Based.MultiAnalyticData D.1 ≃ MultiAnalyticData (officialEquiv D) where
  toFun A := ⟨A.marked, A.nearDiagonal, A.metric, A.exists_isNearlySymmetric, A.meetsEveryRegion,
    A.w_mem, A.disjoint_closure⟩
  invFun A := ⟨A.marked, A.nearDiagonal, A.metric, A.exists_isNearlySymmetric, A.meetsEveryRegion,
    A.w_mem, A.disjoint_closure⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.BasedMultiDiagram
