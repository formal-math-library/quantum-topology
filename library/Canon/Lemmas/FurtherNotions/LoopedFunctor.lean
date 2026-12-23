/-
The functor on endomorphisms of the unit as the looping of a functor.
-/
import Canon.Lemmas.FurtherNotions.UnitLooping
import Canon.FurtherNotions.LoopedFunctor

/-!
# The looping of a symmetric monoidal functor

A symmetric monoidal functor `Z` from `F` to `A` is only homotopy coherent.  Its strict model is a
map of functors out of `Γ`, from `F` to a resolution of `A`.  This map restricts to the loopings at
a unit object of `F` and at its image, and the restriction is `FurtherNotions.loopedFunctor`.

## Main results

* `FurtherNotions.exists_comp_loopedFunctor_eq`: every symmetric monoidal functor.
* `FurtherNotions.exists_comp_loopedFunctor_ofNatTrans_eq`: a strict one, on the loopings of `A` itself.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit toUnit_unique)

namespace FurtherNotions

variable {n k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + (k + 1))}

/-- **The functor on endomorphisms of the unit is `Ωᵏ Z`.**  Let `Z` be a symmetric monoidal functor
and `e` any object of `F⟨0⟩`.  The loopings of `F` at `e` and of the resolution of `A` at the image
of `e` are equivalent to the loopings at the units, and `loopedFunctor` is the map that the strict
model of `Z` induces between them. -/
theorem exists_comp_loopedFunctor_eq (hF : IsSymmetricMonoidal F) (hA : IsSymmetricMonoidal A)
    (Z : (symmMonoidalFun F A).Obj) (e : (F.obj (0 : ℕ)).Obj) :
    ∃ (φ : loopGamma (k + 1) F e ⟶ closedCellsGamma (k + 1) F)
      (ψ : loopGamma (k + 1) (symmMonoidalFun.resolution A)
        (objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e) ⟶ unitEndomorphisms (k + 1) A),
      (∀ m K, IsWeakEquivalence ((φ.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((ψ.app m).app K)) ∧
          φ ≫ loopedFunctor (k + 1) Z =
            loopGammaMap (k + 1) (symmMonoidalFun.strictify Z) rfl ≫ ψ := by
  refine ⟨loopToClosedCells (k + 1) F e, loopToClosedCells (k + 1) _ _,
    isWeakEquivalence_loopToClosedCells hF e, fun m K => ?_,
    loopToClosedCells_comp_closedCellsGammaMap (k + 1) _ rfl⟩
  refine isWeakEquivalence_loopToRel_app _ _ _
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj A _ _)
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj A _ _) (fun M => ?_) K
  refine (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ M).of_comp_left ?_
  rw [toUnit_unique (_ ≫ _) (toUnit _)]
  exact hA.isWeakEquivalence_toUnit_obj_zero M

/-- A strict symmetric monoidal functor `α` induces the map of the loopings at `e` and at the image
of `e`. -/
theorem exists_comp_loopedFunctor_ofNatTrans_eq (hF : IsSymmetricMonoidal F)
    (hA : IsSymmetricMonoidal A) (α : F ⟶ A) (e : (F.obj (0 : ℕ)).Obj) :
    ∃ (φ : loopGamma (k + 1) F e ⟶ closedCellsGamma (k + 1) F)
      (ψ : loopGamma (k + 1) A (objMap (α.app (0 : ℕ)) e) ⟶ unitEndomorphisms (k + 1) A),
      (∀ m K, IsWeakEquivalence ((φ.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((ψ.app m).app K)) ∧
          φ ≫ loopedFunctor (k + 1) (symmMonoidalFun.ofNatTrans α) =
            loopGammaMap (k + 1) α rfl ≫ ψ := by
  refine ⟨loopToClosedCells (k + 1) F e, loopToClosedCells (k + 1) A _ ≫
    closedCellsGammaMap (k + 1) (symmMonoidalFun.resolutionUnit A),
    isWeakEquivalence_loopToClosedCells hF e, fun m K =>
      (isWeakEquivalence_loopToClosedCells hA _ m K).comp
        (isWeakEquivalence_closedCellsGammaMap_resolutionUnit hA m K), ?_⟩
  have h : loopedFunctor (k + 1) (symmMonoidalFun.ofNatTrans α) = closedCellsGammaMap (k + 1) α ≫
      closedCellsGammaMap (k + 1) (symmMonoidalFun.resolutionUnit A) :=
    (congrArg _ (symmMonoidalFun.strictify_ofNatTrans α)).trans (closedCellsGammaMap_comp ..)
  exact (congrArg (_ ≫ ·) h).trans ((Category.assoc ..).symm.trans ((congrArg (· ≫ _)
    (loopToClosedCells_comp_closedCellsGammaMap (k + 1) α rfl)).trans (Category.assoc ..)))

end FurtherNotions
