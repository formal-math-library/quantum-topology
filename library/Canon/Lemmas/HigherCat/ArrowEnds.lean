import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.HoPullbackEnds

/-!
# The ends of the points of a space of arrows

A point of the space of arrows between two objects `x` and `y` of an `(n+1)`-uple simplicial space
`X` consists of a cell of `X` and of two paths, from its ends to the images of `x` and `y`.  So the
ends of the cell lie in the path components of these images.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.homSpaceCell f`: the cell under a point of a space of arrows.
* `HigherCat.NUpleSimplicialSpace.π₀_mk_map_homSpaceCell`: the components of its ends.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat.NUpleSimplicialSpace

universe u

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The morphism of multi-indices that selects the end `j` in the first direction. -/
abbrev consEnd (K : Fin n → SimplexCategory) (j : Fin 2) :
    (consFunctor n).obj (⦋0⦌, K) ⟶ (consFunctor n).obj (⦋1⦌, K) :=
  (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 K) :
    ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))

variable (X : NUpleSimplicialSpace.{u} (n + 1)) {x y : X.Obj}

/-- The cell of the level `(1, K)` under a point of the level `K` of a space of arrows. -/
def homSpaceCell (f : ((X.homSpace x y).obj (op K)) _⦋0⦌) :
    (X.obj (op ((consFunctor n).obj (⦋1⦌, K)))) _⦋0⦌ :=
  (hoPullback.fst _ _).app (op ⦋0⦌) f

/-- The ends of the cell under a point of a space of arrows lie in the path components of the
images of the objects. -/
theorem π₀_mk_map_homSpaceCell (f : ((X.homSpace x y).obj (op K)) _⦋0⦌) (j : Fin 2) :
    SSet.π₀.mk ((X.map (consEnd K j).op).app (op ⦋0⦌) (X.homSpaceCell f)) =
      SSet.π₀.mk ((X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op).app (op ⦋0⦌) (![x, y] j)) := by
  have h := π₀_mk_app_fst_eq _ _ f
  let Y := (X.curry _⦋0⦌).obj (op K)
  have hc : ∀ z : X.Obj, _ = _ := fun z => congrArg SSet.π₀.mk (const_app_vertex
    ((X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op).app (op ⦋0⦌) z)
      ((hoPullback.snd _ _).app (op ⦋0⦌) f))
  revert j
  exact Fin.forall_fin_two.2 ⟨(congrArg (SSet.mapπ₀ (fst Y Y)) h).trans (hc x),
    (congrArg (SSet.mapπ₀ (snd Y Y)) h).trans (hc y)⟩

end HigherCat.NUpleSimplicialSpace
