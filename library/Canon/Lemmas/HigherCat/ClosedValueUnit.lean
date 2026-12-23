/-
The value of a homotopy coherent symmetric monoidal functor at the cells of the unit part.
-/
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.ClosedValue

/-!
# The value at the cells of the unit part

For a functor `F` from Segal's category `Γ` to multisimplicial spaces, the image in `F⟨1⟩` of
a cell of the unit part `F⟨0⟩` has unit faces, and the closed cell on it is the closed cell
that the cell of the unit part gives. So every homotopy coherent map of `Γ`-objects into a
target `A` whose unit part has weakly contractible levels has, at such a cell, the iterated
identity of the unit of `A` as its value, in the sense of
`HigherCat.symmMonoidalFun.IsLoopValue`: a field theory sends the empty manifold to the
identity.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- A cell has its own faces. -/
theorem HaveSameFaces.refl (k : ℕ) (X : NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex k K))) _⦋0⦌) :
    HaveSameFaces k X K p p :=
  fun _ _ _ _ _ => rfl

/-- The closed cell on the image of a cell `e` of the source, with the faces of `e` and
constant paths, is the closed cell given by `e`. -/
theorem relLooping.ofParallel_app_eq_ofSource :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (e : (U.obj (op (loopIndex k K))) _⦋0⦌)
      (h : HaveSameFaces k X K ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)
        ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)),
      relLooping.ofParallel k u K ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e) e h =
        ((relLooping.ofSource k u).app (op K)).app (op ⦋0⦌)
          ((onesCells.ofCell k U K).app (op ⦋0⦌) e)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, u, K, e, h =>
      (relLooping.ofParallel_congr k (relUnit u) K (h.relHom u)
        (relUnit_app_app u (loopIndex k K) e).symm rfl).trans
        (relLooping.ofParallel_app_eq_ofSource k (relUnit u) K e _)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The image in `A⟨1⟩` of a cell of the unit part `A⟨0⟩` has unit faces. -/
theorem closedCells.hasUnitFaces_unitHom (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) :
    closedCells.HasUnitFaces k A K
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e) :=
  closedCells.hasUnitFaces_of_haveSameFaces k A K _ e (HaveSameFaces.refl k _ K _)

/-- The closed cell on the image in `A⟨1⟩` of a cell `e` of the unit part is the closed cell
given by `e`. -/
theorem closedCells.ofCell_unitHom (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k A K
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e)) :
    closedCells.ofCell k A K
        (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e) h =
      ((closedCells.ofZero k A).app (op K)).app (op ⦋0⦌)
        ((onesCells.ofCell k (A.obj (0 : ℕ)) K).app (op ⦋0⦌) e) :=
  (closedCells.ofParallel_eq_ofCell k A K _ e (HaveSameFaces.refl k _ K _)).symm.trans
    (relLooping.ofParallel_app_eq_ofSource k (A.map (SegalGamma.unitHom (1 : ℕ))) K e _)

namespace symmMonoidalFun

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- Every homotopy coherent map `Z` from `F` to `A` has, at the image in `F⟨1⟩` of a cell of
the unit part `F⟨0⟩`, the iterated identity of the image of any object of `A⟨0⟩` as its value,
when the levels of `A⟨0⟩` are weakly contractible: a field theory sends the empty manifold to
the identity of the unit. -/
theorem isLoopValue_unitHom_base (Z : (symmMonoidalFun F A).Obj)
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (u : ((F.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) (a : (A.obj (0 : ℕ)).Obj) :
    IsLoopValue k Z
      (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) u)
      a (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A a (1 : ℕ))) :=
  ⟨closedCells.hasUnitFaces_unitHom k F (zeroIndex 0) u,
    (congrArg (fun c => IsClosedValue k Z c _)
      (closedCells.ofCell_unitHom k F (zeroIndex 0) u _)).mpr
      (π₀_mk_closedCellsMap_strictify_ofZero_eq_ofLoop_base k Z cA _ a)⟩

end symmMonoidalFun

end HigherCat
