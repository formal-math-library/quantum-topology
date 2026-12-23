import Canon.HigherCat.EnMonoidal
import Canon.Lemmas.HigherCat.Contractible

/-!
# Multi-indices with fixed entries in front

Facts about `HigherCat.prependIndexFunctor a k`, the functor `b ↦ (a, b)` on multi-indices: its
entries, and how it commutes with inserting a simplex at a place, with freezing the entries up to
a place and with putting zeros after a place. They compare the levels `Y_{a, •}` of an
(n+k)-uple simplicial space `Y`, which are k-uple simplicial spaces, with `Y` in its last `k`
directions: the levels are complete k-fold Segal spaces as soon as `Y` is a Segal space,
globular and complete in its last `k` directions and has Kan levels, and conversely their
slices and their essential constancy behind a `0` are those of `Y`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The first `n` entries of `(a, b)` are constant at the entries of `a`. -/
theorem prependIndexFunctor_comp_eval_castAdd (a : Fin n → SimplexCategory) (k : ℕ) (i : Fin n) :
    prependIndexFunctor a k ⋙ Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.castAdd k i) =
      (Functor.const _).obj (a i) := by
  show Fin.addCases (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun i => (Functor.const _).obj (a i)) (fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j)
    (Fin.castAdd k i) = _
  rw [Fin.addCases_left]

/-- The last `k` entries of `(a, b)` are the entries of `b`, and a morphism of multi-indices acts
on them as before. -/
theorem prependIndexFunctor_comp_eval_natAdd (a : Fin n → SimplexCategory) (k : ℕ) (j : Fin k) :
    prependIndexFunctor a k ⋙ Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.natAdd n j) =
      Pi.eval (fun _ : Fin k => SimplexCategory) j := by
  show Fin.addCases (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun i => (Functor.const _).obj (a i)) (fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j)
    (Fin.natAdd n j) = _
  rw [Fin.addCases_right]

/-- The entry `i < n` of `(a, b)` is the entry `i` of `a`. -/
theorem prependIndexFunctor_obj_castAdd (a : Fin n → SimplexCategory) {k : ℕ}
    (b : Fin k → SimplexCategory) (i : Fin n) :
    (prependIndexFunctor a k).obj b (Fin.castAdd k i) = a i :=
  congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory => F.obj b)
    (prependIndexFunctor_comp_eval_castAdd a k i)

/-- The entry `n + j` of `(a, b)` is the entry `j` of `b`. -/
theorem prependIndexFunctor_obj_natAdd (a : Fin n → SimplexCategory) {k : ℕ}
    (b : Fin k → SimplexCategory) (j : Fin k) :
    (prependIndexFunctor a k).obj b (Fin.natAdd n j) = b j :=
  congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory => F.obj b)
    (prependIndexFunctor_comp_eval_natAdd a k j)

/-- Every multi-index of length `n + k` is its first `n` entries followed by its last `k`. -/
theorem prependIndexFunctor_obj_comp {k : ℕ} (x : Fin (n + k) → SimplexCategory) :
    (prependIndexFunctor (fun i => x (Fin.castAdd k i)) k).obj (fun j => x (Fin.natAdd n j)) =
      x := by
  funext i
  induction i using Fin.addCases with
  | left i => exact prependIndexFunctor_obj_castAdd _ _ i
  | right j => exact prependIndexFunctor_obj_natAdd _ _ j

/-- Inserting a simplex at a place of `b` and then putting `a` in front is inserting it at the
corresponding place of `(a, b)`. -/
theorem sliceFunctor_comp_prependIndexFunctor (a : Fin n → SimplexCategory) {k : ℕ} (j : Fin k)
    (b : Fin k → SimplexCategory) :
    sliceFunctor j b ⋙ prependIndexFunctor a k =
      sliceFunctor (Fin.natAdd n j) ((prependIndexFunctor a k).obj b) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, prependIndexFunctor_comp_eval_castAdd]
    show _ = (if Fin.castAdd k i = Fin.natAdd n j then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj ((prependIndexFunctor a k).obj b (Fin.castAdd k i)))
    rw [if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega)),
      prependIndexFunctor_obj_castAdd]
    rfl
  | right j' =>
    rw [Functor.assoc, prependIndexFunctor_comp_eval_natAdd]
    show (if j' = j then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (b j')) =
      (if Fin.natAdd n j' = Fin.natAdd n j then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj
          ((prependIndexFunctor a k).obj b (Fin.natAdd n j')))
    rw [prependIndexFunctor_obj_natAdd]
    simp only [Fin.natAdd_inj]

/-- Freezing the entries of `b` up to a place and then putting `a` in front is putting `a` in
front and freezing the entries up to the corresponding place of `(a, b)`. -/
theorem freezeFunctor_comp_prependIndexFunctor (a : Fin n → SimplexCategory) {k : ℕ} (j : Fin k)
    (b : Fin k → SimplexCategory) :
    freezeFunctor j b ⋙ prependIndexFunctor a k =
      prependIndexFunctor a k ⋙
        freezeFunctor (Fin.natAdd n j) ((prependIndexFunctor a k).obj b) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, prependIndexFunctor_comp_eval_castAdd]
    show _ = prependIndexFunctor a k ⋙
      (if Fin.castAdd k i < Fin.natAdd n j then
        (Functor.const _).obj ((prependIndexFunctor a k).obj b (Fin.castAdd k i))
      else if Fin.castAdd k i = Fin.natAdd n j then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.castAdd k i))
    rw [if_pos (Fin.lt_def.2 (by simp; omega)), prependIndexFunctor_obj_castAdd]
    rfl
  | right j' =>
    rw [Functor.assoc, prependIndexFunctor_comp_eval_natAdd]
    show (if j' < j then (Functor.const _).obj (b j')
        else if j' = j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin k => SimplexCategory) j') =
      prependIndexFunctor a k ⋙
        (if Fin.natAdd n j' < Fin.natAdd n j then
          (Functor.const _).obj ((prependIndexFunctor a k).obj b (Fin.natAdd n j'))
        else if Fin.natAdd n j' = Fin.natAdd n j then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.natAdd n j'))
    rw [prependIndexFunctor_obj_natAdd]
    simp only [Fin.natAdd_lt_natAdd_iff, Fin.natAdd_inj]
    by_cases h1 : j' < j
    · rw [if_pos h1, if_pos h1]
      rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j' = j
      · rw [if_pos h2, if_pos h2]
        rfl
      · rw [if_neg h2, if_neg h2, prependIndexFunctor_comp_eval_natAdd]

/-- Putting zeros after a place of `(a, b)` among its last `k` is putting zeros after the
corresponding place of `b`. -/
theorem zeroAfter_natAdd_prependIndexFunctor (a : Fin n → SimplexCategory) {k : ℕ} (j : Fin k)
    (b : Fin k → SimplexCategory) :
    zeroAfter (Fin.natAdd n j) ((prependIndexFunctor a k).obj b) =
      (prependIndexFunctor a k).obj (zeroAfter j b) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    show (if Fin.natAdd n j < Fin.castAdd k i then ⦋0⦌
      else (prependIndexFunctor a k).obj b (Fin.castAdd k i)) = _
    rw [if_neg (fun h => absurd (Fin.lt_def.1 h) (by simp; omega)),
      prependIndexFunctor_obj_castAdd, prependIndexFunctor_obj_castAdd]
  | right j' =>
    show (if Fin.natAdd n j < Fin.natAdd n j' then ⦋0⦌
      else (prependIndexFunctor a k).obj b (Fin.natAdd n j')) = _
    rw [prependIndexFunctor_obj_natAdd, prependIndexFunctor_obj_natAdd]
    show _ = if j < j' then ⦋0⦌ else b j'
    simp only [Fin.natAdd_lt_natAdd_iff]

/-- The slices of the levels `Y_{a, •}` in a direction are the slices of `Y` in the
corresponding direction among its last `k`. -/
theorem slice_prependIndexFunctor_comp {k : ℕ} (Y : NUpleSimplicialSpace.{u} (n + k))
    (a : Fin n → SimplexCategory) (j : Fin k) (b : Fin k → SimplexCategory) :
    NUpleSimplicialSpace.slice ((prependIndexFunctor a k).op ⋙ Y) j b =
      Y.slice (Fin.natAdd n j) ((prependIndexFunctor a k).obj b) := by
  show (sliceFunctor j b ⋙ prependIndexFunctor a k).op ⋙ Y = _
  rw [sliceFunctor_comp_prependIndexFunctor]
  rfl

/-- The functor on multi-indices that keeps the last `k` entries of a multi-index of length
`n + k`. -/
def dropIndexFunctor (n k : ℕ) : (Fin (n + k) → SimplexCategory) ⥤ (Fin k → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.natAdd n j)

/-- Freezing the entries of a multi-index up to a place among its last `k` forgets its first
`n` entries: they may be replaced by those of the frozen multi-index beforehand. -/
theorem dropIndexFunctor_comp_prependIndexFunctor_comp_freezeFunctor
    (a : Fin n → SimplexCategory) {k : ℕ} (j : Fin k) (b : Fin k → SimplexCategory) :
    dropIndexFunctor n k ⋙ prependIndexFunctor a k ⋙
        freezeFunctor (Fin.natAdd n j) ((prependIndexFunctor a k).obj b) =
      freezeFunctor (Fin.natAdd n j) ((prependIndexFunctor a k).obj b) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    show (dropIndexFunctor n k ⋙ prependIndexFunctor a k) ⋙
      (if Fin.castAdd k i < Fin.natAdd n j then
        (Functor.const _).obj ((prependIndexFunctor a k).obj b (Fin.castAdd k i))
      else if Fin.castAdd k i = Fin.natAdd n j then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.castAdd k i)) =
      (if Fin.castAdd k i < Fin.natAdd n j then
        (Functor.const _).obj ((prependIndexFunctor a k).obj b (Fin.castAdd k i))
      else if Fin.castAdd k i = Fin.natAdd n j then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.castAdd k i))
    rw [if_pos (Fin.lt_def.2 (by simp; omega))]
    rfl
  | right j' =>
    show (dropIndexFunctor n k ⋙ prependIndexFunctor a k) ⋙
      (if Fin.natAdd n j' < Fin.natAdd n j then
        (Functor.const _).obj ((prependIndexFunctor a k).obj b (Fin.natAdd n j'))
      else if Fin.natAdd n j' = Fin.natAdd n j then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.natAdd n j')) =
      (if Fin.natAdd n j' < Fin.natAdd n j then
        (Functor.const _).obj ((prependIndexFunctor a k).obj b (Fin.natAdd n j'))
      else if Fin.natAdd n j' = Fin.natAdd n j then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.natAdd n j'))
    simp only [Fin.natAdd_lt_natAdd_iff, Fin.natAdd_inj]
    by_cases h1 : j' < j
    · rw [if_pos h1]
      rfl
    · rw [if_neg h1]
      by_cases h2 : j' = j
      · rw [if_pos h2]
        rfl
      · rw [if_neg h2, Functor.assoc, prependIndexFunctor_comp_eval_natAdd]
        rfl

/-- If a level `Y_{a, •}` of an (n+k)-uple simplicial space `Y` is essentially constant behind a
`0` at one of its places, then `Y` is essentially constant behind the `0` at the corresponding
place among its last `k`. -/
theorem isEssentiallyConstant_freezeFunctor_natAdd {k : ℕ} {Y : NUpleSimplicialSpace.{u} (n + k)}
    (a : Fin n → SimplexCategory) (j : Fin k) (b : Fin k → SimplexCategory)
    (h : IsEssentiallyConstant ((freezeFunctor j b).op ⋙ (prependIndexFunctor a k).op ⋙ Y)) :
    IsEssentiallyConstant
      ((freezeFunctor (Fin.natAdd n j) ((prependIndexFunctor a k).obj b)).op ⋙ Y) := by
  intro L
  rw [← dropIndexFunctor_comp_prependIndexFunctor_comp_freezeFunctor,
    ← freezeFunctor_comp_prependIndexFunctor]
  exact h.isWeakEquivalence_map rfl ((dropIndexFunctor n k).map (toZero L))

/-- The levels `Y_{a, •}` of an (n+k)-uple simplicial space `Y` form a complete k-fold Segal
space when `Y` has Kan levels and, in each of its last `k` directions, satisfies the Segal
condition, is globular and is complete. -/
theorem isCompleteNFoldSegal_prependIndexFunctor_comp {k : ℕ}
    {Y : NUpleSimplicialSpace.{u} (n + k)}
    (hS : ∀ (j : Fin k) (x : Fin (n + k) → SimplexCategory),
      IsSegalSpace (Y.slice (Fin.natAdd n j) x))
    (hE : ∀ (j : Fin k) (x : Fin (n + k) → SimplexCategory),
      IsEssentiallyConstant ((freezeFunctor (Fin.natAdd n j) x).op ⋙ Y))
    (hK : ∀ x : Fin (n + k) → SimplexCategory, SSet.KanComplex (Y.obj (op x)))
    (hC : ∀ j : Fin k, SatisfiesCSS Y (Fin.natAdd n j)) (a : Fin n → SimplexCategory) :
    IsCompleteNFoldSegal ((prependIndexFunctor a k).op ⋙ Y) := by
  refine ⟨⟨fun j b => ?_, fun j b => ?_⟩, fun b => hK _, fun j b => ?_⟩
  · rw [slice_prependIndexFunctor_comp]
    exact hS _ _
  · have hW := hE j ((prependIndexFunctor a k).obj b)
    have e : (freezeFunctor j b).op ⋙ (prependIndexFunctor a k).op ⋙ Y =
        (prependIndexFunctor a k).op ⋙
          (freezeFunctor (Fin.natAdd n j) ((prependIndexFunctor a k).obj b)).op ⋙ Y := by
      show (freezeFunctor j b ⋙ prependIndexFunctor a k).op ⋙ Y = _
      rw [freezeFunctor_comp_prependIndexFunctor]
      rfl
    rw [e]
    intro L
    have h1 := hW ((prependIndexFunctor a k).obj L)
    have h2 := hW ((prependIndexFunctor a k).obj (zeroIndex k))
    have e' : toZero ((prependIndexFunctor a k).obj L) =
        (prependIndexFunctor a k).map (toZero L) ≫
          toZero ((prependIndexFunctor a k).obj (zeroIndex k)) :=
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [e', op_comp, Functor.map_comp] at h1
    exact h2.of_comp_left h1
  · rw [slice_prependIndexFunctor_comp, ← zeroAfter_natAdd_prependIndexFunctor]
    exact hC j _

end HigherCat
