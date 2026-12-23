import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift
import Canon.Lemmas.FurtherNotions.ArrowPaths
import Canon.Lemmas.FurtherNotions.ClosedCells

/-!
# Edges of closed cells and isomorphisms

A path of cells with unit faces gives a path of closed cells.  So two closed cells joined by such a
path are isomorphic objects, and a closed cell of multi-index `(1, …, 1, 1)` that such a path joins
to a degenerate one gives an isomorphism.  For the bordism categories: a closed manifold that moves
gives isomorphic objects, and a bordism that can be shrunk to a collar is an isomorphism.

## Main results

* `FurtherNotions.ClosedCells.nonempty_iso_of_edge`: closed cells joined by an edge are isomorphic.
* `FurtherNotions.ClosedCells.isIso_hom_of_edge`: a closed cell joined to a degenerate one gives an
  isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory

namespace FurtherNotions.ClosedCells

section Families

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
  {K : Fin n → SimplexCategory} {p q : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}

/-- The ends of the path of closed cells on an edge of cells with unit faces. -/
theorem intervalVertex_comp_familyLift (e : SSet.Edge p q)
    (h : HasUnitFaceFamily k A K (SSet.yonedaEquiv.symm e.edge))
    (hp : closedCells.HasUnitFaces k A K p) (hq : closedCells.HasUnitFaces k A K q) :
    intervalVertex 0 ≫ familyLift k A K _ h = SSet.const (closedCells.ofCell k A K p hp) ∧
      intervalVertex 1 ≫ familyLift k A K _ h = SSet.const (closedCells.ofCell k A K q hq) := by
  have key : ∀ {i : Fin 2} {r : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
      (_ : intervalVertex i ≫ SSet.yonedaEquiv.symm e.edge = SSet.const r)
      (hr : closedCells.HasUnitFaces k A K r),
      intervalVertex i ≫ familyLift k A K _ h = SSet.const (closedCells.ofCell k A K r hr) :=
    fun {i r} hi hr => by
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
      refine familyLift_app_vertex k A K _ h _ r ?_ hr
      exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hi).trans (SSet.yonedaEquiv_const _))
  exact ⟨key (intervalVertex_zero_comp_edge e) hp, key (intervalVertex_one_comp_edge e) hq⟩

end Families

variable {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- **Closed cells joined by an edge are isomorphic.** -/
theorem nonempty_iso_of_edge {p q : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k A (zeroIndex 1) p)
    (hq : closedCells.HasUnitFaces k A (zeroIndex 1) q) (e : SSet.Edge p q)
    (h : HasUnitFaceFamily k A (zeroIndex 1) (SSet.yonedaEquiv.symm e.edge)) :
    Nonempty ((hoCat.mk (obj hp) : hoCat (closedCells k (n := 1) A)) ≅ hoCat.mk (obj hq)) := by
  obtain ⟨h₀, h₁⟩ := intervalVertex_comp_familyLift e h hp hq
  refine nonempty_iso_of_path (s := familyLift k A (zeroIndex 1) _ h ≫
    (closedCells k (n := 1) A).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (SSet.const_comp _ _))

/-- **A closed cell joined to a degenerate one gives an isomorphism.** -/
theorem isIso_hom_of_edge {x y : (closedCells k (n := 1) A).Obj}
    {q : ((A.obj (1 : ℕ)).obj (op (index k ⦋1⦌))) _⦋0⦌} (hq : IsClosed k A q)
    (hs : edgeSource (space k A) (cell hq) = (closedCells k (n := 1) A).objZero x)
    (ht : edgeTarget (space k A) (cell hq) = (closedCells k (n := 1) A).objZero y)
    {p : ((A.obj (1 : ℕ)).obj (op (index k ⦋0⦌))) _⦋0⦌} (hp : IsClosed k A p)
    (e : SSet.Edge (((A.obj (1 : ℕ)).map (indexMap k (SimplexCategory.σ 0)).op).app (op ⦋0⦌) p) q)
    (h : HasUnitFaceFamily k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (SSet.yonedaEquiv.symm e.edge)) : IsIso (hom hq hs ht) := by
  obtain ⟨h₀, h₁⟩ := intervalVertex_comp_familyLift e h (hp.map (SimplexCategory.σ 0)) hq
  exact isIso_homOfEdge_of_path (p := cell hp) (familyLift k A _ _ h)
    (h₀.trans (congrArg SSet.const (map_cell (SimplexCategory.σ 0) hp).symm)) h₁ hs ht

end FurtherNotions.ClosedCells
