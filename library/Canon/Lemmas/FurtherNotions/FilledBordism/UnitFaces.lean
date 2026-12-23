import Canon.Lemmas.Bordism.Higher.ColouredBoundaryCell
import Canon.Lemmas.FurtherNotions.ClosedCellPaths
import Canon.Lemmas.FurtherNotions.ColouredBoundaryFamily

/-!
# Bordisms with coloured boundary that avoid intervals

A bordism with coloured boundary without points over the intervals of the first `k` directions has
empty faces there, so it is a closed cell, and a family of such bordisms is a path of closed cells.

## Main results

* `FurtherNotions.AvoidsIntervals.hasUnitFaces`: such a bordism is a closed cell.
* `FurtherNotions.nonempty_iso_of_avoidsIntervals`: closed cells joined by an edge of such bordisms are
  isomorphic.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle HigherBord
  Set

namespace FurtherNotions

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n k m l : ℕ} {K : Fin m → SimplexCategory}

/-- The points of a family of bordisms lie over none of the intervals of the first `k`
directions. -/
def AvoidsIntervals (p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj
    (op (loopIndex k K))) _⦋l⦌) : Prop :=
  ∀ z ∈ p.1.2 0, ∀ i : Fin (m + k), (i : ℕ) < k → ∀ j,
    z.1.1.2.1 i ∉ Ioo ((p.1.1 i).a j z.1.1.2.2) ((p.1.1 i).b j z.1.1.2.2)

/-- Such a family has no points on its faces in the first `k` directions. -/
theorem AvoidsIntervals.map_eq_empty {p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj
    (op (loopIndex k K))) _⦋l⦌} (h : AvoidsIntervals p) (L : Fin (m + k) → SimplexCategory)
    (ψ : L ⟶ loopIndex k K) (i : Fin (m + k)) (hi : (i : ℕ) < k)
    (hψ : ∀ a b, (ψ i).toOrderHom a = (ψ i).toOrderHom b) :
    ((((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).map ψ.op).app (op ⦋l⦌) p).1.2 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => h z hz.1 i hi ((ψ i).toOrderHom 0) ?_
  have hb := hz.2 i
  exact ⟨hb.1, hb.2.trans_eq (congrArg (fun j => (p.1.1 i).b j z.1.1.2.2) (hψ (Fin.last _) 0))⟩

/-- A bordism that avoids the intervals of the first `k` directions is a closed cell. -/
theorem AvoidsIntervals.hasUnitFaces {p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj
    (op (loopIndex k K))) _⦋0⦌} (h : AvoidsIntervals p) :
    closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (m + k)) K p :=
  closedCells.hasUnitFaces_of_haveSameFaces k (PBordStrBdryGamma F E n (m + k)) K p _
    (PBordStrBdryGamma.haveSameFaces_empty F E n k K p h.map_eq_empty)

/-- **Closed cells joined by an edge of bordisms that avoid the intervals** are isomorphic. -/
theorem nonempty_iso_of_avoidsIntervals {p q : (((PBordStrBdryGamma F E n (1 + k)).obj
      (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (1 + k)) (zeroIndex 1) p)
    (hq : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (1 + k)) (zeroIndex 1) q)
    (e : SSet.Edge p q) (h : AvoidsIntervals e.edge) :
    Nonempty ((hoCat.mk (ClosedCells.obj hp) :
      hoCat (closedCells k (n := 1) (PBordStrBdryGamma F E n (1 + k)))) ≅
        hoCat.mk (ClosedCells.obj hq)) :=
  ClosedCells.nonempty_iso_of_edge hp hq e (hasUnitFaceFamily_of_eq_empty e.edge h.map_eq_empty)

end FurtherNotions
