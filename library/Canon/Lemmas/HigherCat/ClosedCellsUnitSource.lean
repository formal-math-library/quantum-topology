/-
The closed cell given by a cell of the unit part is the closed cell on its image.
-/
import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# Closed cells given by cells of the unit part

A cell of the value at `⟨0⟩` of a functor `A` out of Segal's category `Γ` gives a closed cell
of `A` in two ways: as `closedCells.ofZero`, its image with its own faces and constant paths,
and as the closed cell `closedCells.ofCell` on its image in `A⟨1⟩`, which has unit faces. The
two agree (`closedCells.ofZero_app_app`); the statement for a map of multi-simplicial spaces
is `relLooping.ofSource_app_app`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The closed cell given by a cell `e` of the source of a map `u : U ⟶ X` is the closed cell
on the image of `e`, with the faces of `e` and constant paths. -/
theorem relLooping.ofSource_app_app :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (e : ((onesCells k U).obj (op K)) _⦋0⦌)
      (h : HaveSameFaces k X K
        ((u.app (op (loopIndex k K))).app (op ⦋0⦌) ((onesCells.toCell k U K).app (op ⦋0⦌) e))
        ((u.app (op (loopIndex k K))).app (op ⦋0⦌) ((onesCells.toCell k U K).app (op ⦋0⦌) e))),
      ((relLooping.ofSource k u).app (op K)).app (op ⦋0⦌) e =
        relLooping.ofParallel k u K
          ((u.app (op (loopIndex k K))).app (op ⦋0⦌) ((onesCells.toCell k U K).app (op ⦋0⦌) e))
          ((onesCells.toCell k U K).app (op ⦋0⦌) e) h
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, _, u, K, e, _ =>
      (relLooping.ofSource_app_app k (relUnit u) K e (fun _ _ _ _ _ => rfl)).trans
        (relLooping.ofParallel_congr k (relUnit u) K _
          (relUnit_app_app u (loopIndex k K)
            ((onesCells.toCell k (U.curry _⦋1⦌) K).app (op ⦋0⦌) e)) rfl)

variable {n : ℕ}

/-- The image in `A⟨1⟩` of a cell of the unit part `A⟨0⟩` has unit faces. -/
theorem closedCells.hasUnitFaces_unit (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (e : ((A.obj (0 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) :
    closedCells.HasUnitFaces k A K
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌) e) :=
  closedCells.hasUnitFaces_of_haveSameFaces k A K _ e (fun _ _ _ _ _ => rfl)

/-- The closed cell on a cell with unit faces depends only on the cell. -/
theorem closedCells.ofCell_congr (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) {p p' : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (h : closedCells.HasUnitFaces k A K p) (h' : closedCells.HasUnitFaces k A K p')
    (hp : p = p') : closedCells.ofCell k A K p h = closedCells.ofCell k A K p' h' := by
  subst hp
  rfl

/-- The closed cell given by a cell `e` of the unit part `A⟨0⟩` is the closed cell on the image
of `e` in `A⟨1⟩`. -/
theorem closedCells.ofZero_app_app (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (e : ((onesCells k (A.obj (0 : ℕ))).obj (op K)) _⦋0⦌) :
    ((closedCells.ofZero k A).app (op K)).app (op ⦋0⦌) e =
      closedCells.ofCell k A K
        (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
          ((onesCells.toCell k (A.obj (0 : ℕ)) K).app (op ⦋0⦌) e))
        (closedCells.hasUnitFaces_unit k A K _) :=
  (relLooping.ofSource_app_app k _ K e (fun _ _ _ _ _ => rfl)).trans
    (closedCells.ofParallel_eq_ofCell k A K _ _ (fun _ _ _ _ _ => rfl))

end HigherCat
