/-
Closed cells of the resolution of a functor out of Segal's category: path components.
-/
import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Path components of closed cells

The maps that compare closed cells are weak homotopy equivalences in every level, so they are
bijective on path components. This file draws the consequences for the objects of the closed
cells of a functor `A` out of Segal's category `Γ` and of its resolution, and records the
bijection for the map from an iterated looping of `A⟨1⟩` at the image of an object of `A⟨0⟩`
to the closed cells of `A`.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- For a functor `A` out of `Γ` with Kan levels, two closed cells of `A` with images in one
path component of the closed cells of the resolution lie in one path component. -/
theorem closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    {ω ω' : (closedCells k A).Obj}
    (h : SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω')) :
    SSet.π₀.mk ω = SSet.π₀.mk ω' :=
  (symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit k A kA (op (zeroIndex n))).1
    (((SSet.mapπ₀_mk _ ω).trans h).trans (SSet.mapπ₀_mk _ ω').symm)

/-- For a functor `A` out of `Γ` with Kan levels, every closed cell of the resolution lies in
the path component of the image of a closed cell of `A`. -/
theorem closedCells.exists_π₀_mk_closedCellsMap_resolutionUnit_eq (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (x : (closedCells k (symmMonoidalFun.resolution A)).Obj) :
    ∃ ω : (closedCells k A).Obj,
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω) =
        SSet.π₀.mk x := by
  obtain ⟨a, ha⟩ :=
    (symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit k A kA (op (zeroIndex n))).2
      (SSet.π₀.mk x)
  obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective a
  exact ⟨ω, (SSet.mapπ₀_mk _ ω).symm.trans ha⟩

/-- For a functor `A` out of `Γ` with Kan levels and weakly contractible levels of `A⟨0⟩`, the
map from the `k`-fold looping of `A⟨1⟩` at the image of an object of `A⟨0⟩` to the closed
cells of dimension `k` of `A` is bijective on path components in every level. -/
theorem closedCells.bijective_mapπ₀_ofLoop (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective (SSet.mapπ₀ ((closedCells.ofLoop k A e).app K)) :=
  (closedCells.isWeakEquivalence_ofLoop_app k A e kA cA K).bijective_mapπ₀

end HigherCat
