import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.PrependIndex
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Diagrams of k-uple simplicial spaces as (n+k)-uple simplicial spaces

An (n+k)-uple simplicial space is a diagram of k-uple simplicial spaces indexed by `n` simplices.

## Main definitions and results

* `HigherCat.appendIndexFunctor`: the entries of two multi-indices, one after the other.
* `HigherCat.joinLevels`, `HigherCat.splitLevels`: the passage in both directions.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (n k : ℕ)

/-- The functor on multi-indices that keeps the first `n` entries of a multi-index of length
`n + k`. -/
def frontIndexFunctor : (Fin (n + k) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.castAdd k i)

/-- The functor that puts a multi-index of length `n` in front of one of length `k`. -/
def appendIndexFunctor :
    (Fin n → SimplexCategory) × (Fin k → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory) :=
  Functor.pi' fun i => Fin.addCases
    (motive := fun _ => (Fin n → SimplexCategory) × (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun i => CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) i)
    (fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin k => SimplexCategory) j) i

variable {n k}

/-- The first entries. -/
theorem appendIndexFunctor_comp_eval_castAdd (i : Fin n) :
    appendIndexFunctor n k ⋙ Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.castAdd k i) =
      CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) i := by
  change Fin.addCases
    (motive := fun _ => (Fin n → SimplexCategory) × (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun i => CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) i)
    (fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin k => SimplexCategory) j)
    (Fin.castAdd k i) = _
  rw [Fin.addCases_left]

/-- The last entries. -/
theorem appendIndexFunctor_comp_eval_natAdd (j : Fin k) :
    appendIndexFunctor n k ⋙ Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.natAdd n j) =
      CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin k => SimplexCategory) j := by
  change Fin.addCases
    (motive := fun _ => (Fin n → SimplexCategory) × (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun i => CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) i)
    (fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin k => SimplexCategory) j)
    (Fin.natAdd n j) = _
  rw [Fin.addCases_right]

/-- The first part of two multi-indices, one after the other, is the first one. -/
theorem appendIndexFunctor_comp_frontIndexFunctor :
    appendIndexFunctor n k ⋙ frontIndexFunctor n k = CategoryTheory.Prod.fst _ _ :=
  Functor.pi_ext _ _ fun i => appendIndexFunctor_comp_eval_castAdd i

/-- The last part of two multi-indices, one after the other, is the second one. -/
theorem appendIndexFunctor_comp_dropIndexFunctor :
    appendIndexFunctor n k ⋙ dropIndexFunctor n k = CategoryTheory.Prod.snd _ _ :=
  Functor.pi_ext _ _ fun j => appendIndexFunctor_comp_eval_natAdd j

/-- A multi-index is its two parts, one after the other. -/
theorem prod'_comp_appendIndexFunctor :
    (frontIndexFunctor n k).prod' (dropIndexFunctor n k) ⋙ appendIndexFunctor n k = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, appendIndexFunctor_comp_eval_castAdd]
    rfl
  | right j =>
    rw [Functor.assoc, appendIndexFunctor_comp_eval_natAdd]
    rfl

/-- Putting a fixed multi-index in front. -/
theorem sectR_comp_appendIndexFunctor (a : Fin n → SimplexCategory) :
    CategoryTheory.Prod.sectR a _ ⋙ appendIndexFunctor n k = prependIndexFunctor a k := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [prependIndexFunctor_comp_eval_castAdd, Functor.assoc, appendIndexFunctor_comp_eval_castAdd]
    rfl
  | right j =>
    rw [prependIndexFunctor_comp_eval_natAdd, Functor.assoc, appendIndexFunctor_comp_eval_natAdd]
    rfl

variable (n k) in
/-- A diagram of k-uple simplicial spaces indexed by `n` simplices, as an (n+k)-uple simplicial
space. -/
def joinLevels : ((Fin n → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} k) ⥤
    NUpleSimplicialSpace.{u} (n + k) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((frontIndexFunctor n k).op.prod' (dropIndexFunctor n k).op)

/-- An (n+k)-uple simplicial space, as a diagram of k-uple simplicial spaces indexed by `n`
simplices. -/
def splitLevels (Y : NUpleSimplicialSpace.{u} (n + k)) :
    (Fin n → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} k :=
  Functor.curry.obj ((prodOpEquiv _).inverse ⋙ (appendIndexFunctor n k).op ⋙ Y)

/-- Splitting and joining gives back an (n+k)-uple simplicial space. -/
theorem joinLevels_obj_splitLevels (Y : NUpleSimplicialSpace.{u} (n + k)) :
    (joinLevels n k).obj (splitLevels Y) = Y := by
  change _ ⋙ Functor.uncurry.obj (Functor.curry.obj _) = _
  rw [Functor.uncurry_obj_curry_obj]
  change ((frontIndexFunctor n k).prod' (dropIndexFunctor n k) ⋙ appendIndexFunctor n k).op ⋙ Y = Y
  rw [prod'_comp_appendIndexFunctor]
  rfl

/-- Joining and splitting gives back a diagram. -/
theorem splitLevels_joinLevels_obj
    (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} k) :
    splitLevels ((joinLevels n k).obj F) = F := by
  change Functor.curry.obj ((prodOpEquiv _).inverse ⋙
    (appendIndexFunctor n k ⋙ frontIndexFunctor n k).op.prod'
      (appendIndexFunctor n k ⋙ dropIndexFunctor n k).op ⋙ Functor.uncurry.obj F) = F
  rw [appendIndexFunctor_comp_frontIndexFunctor, appendIndexFunctor_comp_dropIndexFunctor]
  exact Functor.curry_obj_uncurry_obj F

/-- The levels in the first `n` directions. -/
theorem splitLevels_obj (Y : NUpleSimplicialSpace.{u} (n + k)) (a : Fin n → SimplexCategory) :
    (splitLevels Y).obj (op a) = (prependIndexFunctor a k).op ⋙ Y := by
  rw [← sectR_comp_appendIndexFunctor]
  rfl

/-- Inserting a simplex among the first `n` entries, seen on these. -/
theorem sliceFunctor_comp_frontIndexFunctor (i : Fin n) (x : Fin (n + k) → SimplexCategory) :
    sliceFunctor (Fin.castAdd k i) x ⋙ frontIndexFunctor n k =
      sliceFunctor i fun j => x (Fin.castAdd k j) := by
  refine Functor.pi_ext _ _ fun j => ?_
  change (if Fin.castAdd k j = Fin.castAdd k i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (x (Fin.castAdd k j))) =
    if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (x (Fin.castAdd k j))
  simp only [Fin.castAdd_inj]

/-- Inserting a simplex among the first `n` entries leaves the others fixed. -/
theorem sliceFunctor_comp_dropIndexFunctor (i : Fin n) (x : Fin (n + k) → SimplexCategory) :
    sliceFunctor (Fin.castAdd k i) x ⋙ dropIndexFunctor n k =
      (Functor.const _).obj fun j => x (Fin.natAdd n j) := by
  refine Functor.pi_ext _ _ fun j => ?_
  change (if Fin.natAdd n j = Fin.castAdd k i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (x (Fin.natAdd n j))) = _
  rw [if_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]
  rfl

/-- In its first `n` directions the (n+k)-uple simplicial space of a diagram has the slices of the
levels of the diagram. -/
theorem slice_joinLevels_obj (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} k)
    (i : Fin n) (x : Fin (n + k) → SimplexCategory) :
    ((joinLevels n k).obj F).slice (Fin.castAdd k i) x =
      (sliceFunctor i fun j => x (Fin.castAdd k j)).op ⋙ F ⋙
        (evaluation _ _).obj (op fun j => x (Fin.natAdd n j)) := by
  change (sliceFunctor (Fin.castAdd k i) x ⋙ frontIndexFunctor n k).op.prod'
    (sliceFunctor (Fin.castAdd k i) x ⋙ dropIndexFunctor n k).op ⋙ Functor.uncurry.obj F = _
  rw [sliceFunctor_comp_frontIndexFunctor, sliceFunctor_comp_dropIndexFunctor]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  simp

end HigherCat
