import Canon.HigherCat.KMonoidal
import Canon.HigherFusion.Ribbon.Directions
import Canon.Lemmas.HigherFusion.Ribbon.SegalChains

/-!
# The two products of a connected triple Segal space

A triple Segal space that is connected in its first two directions is, in each of these
directions, a Segal object with a trivial level of points: the levels with a zero in a delooping
direction are weakly contractible.

## Main results

* `HigherFusion.isSegalObject_firstDirection`, `HigherFusion.isSegalObject_secondDirection`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace HigherFusion

variable {Y : NUpleSimplicialSpace.{u} (2 + 1)} (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

/-- A multi-index by its three entries. -/
theorem index_three_ext {k k' : Fin 3 → SimplexCategory} (h₀ : k 0 = k' 0) (h₁ : k 1 = k' 1)
    (h₂ : k 2 = k' 2) : k = k' :=
  funext fun i => by fin_cases i <;> assumption

include hc

/-- The levels `(1, 0, c)` are weakly contractible. -/
theorem isWeakEquivalence_toUnit_one_zero {k : Fin 3 → SimplexCategory} (h₀ : k 0 = ⦋1⦌)
    (h₁ : k 1 = ⦋0⦌) : IsWeakEquivalence (toUnit (Y.obj (op k))) := by
  have h := hc 1 rfl k
  rwa [show (freezeFunctor (1 : Fin 3) fun _ => ⦋1⦌).obj k = k from
    index_three_ext (by rw [freezeFunctor_obj_apply, if_pos (by decide), h₀])
      (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_pos rfl, h₁])
      (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_neg (by decide)])] at h

include hY

/-- The levels `(0, b, c)` are weakly contractible: they are those of the objects, since a fold
Segal space is essentially constant behind a zero. -/
theorem isWeakEquivalence_toUnit_zero {k : Fin 3 → SimplexCategory} (h₀ : k 0 = ⦋0⦌) :
    IsWeakEquivalence (toUnit (Y.obj (op k))) := by
  have hz : IsWeakEquivalence (toUnit (Y.obj (op (zeroIndex 3)))) :=
    isWeakEquivalence_toUnit_of_index_retract Y (q := ![⦋1⦌, ⦋0⦌, ⦋0⦌]) (fun _ => Or.inr rfl)
      (isWeakEquivalence_toUnit_one_zero hc rfl rfl)
  have hw := hY.2 0 k k
  have e₁ : (freezeFunctor (0 : Fin 3) k).obj (zeroIndex 3) = zeroIndex 3 :=
    index_three_ext (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_pos rfl])
      (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_neg (by decide)])
      (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_neg (by decide)])
  have e₂ : (freezeFunctor (0 : Fin 3) k).obj k = k :=
    index_three_ext (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_pos rfl, h₀])
      (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_neg (by decide)])
      (by rw [freezeFunctor_obj_apply, if_neg (by decide), if_neg (by decide)])
  have hz' : IsWeakEquivalence
      (toUnit (Y.obj (op ((freezeFunctor (0 : Fin 3) k).obj (zeroIndex 3))))) := by rwa [e₁]
  have h := (isWeakEquivalence_toUnit_iff hw).1 hz'
  change IsWeakEquivalence (toUnit (Y.obj (op ((freezeFunctor (0 : Fin 3) k).obj k)))) at h
  rwa [e₂] at h

/-- **The first product**: in the first direction a connected triple Segal space is a Segal
object with a trivial level of points. -/
theorem isSegalObject_firstDirection (b : SimplexCategory) :
    IsSegalObject (firstDirection Y b) where
  segal_obj a := ((hY.curry_obj a.unop).curry_obj b).1
  contractible_zero K := isWeakEquivalence_toUnit_zero hY hc
    (k := (consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (b, K.unop))) rfl
  segal K := hY.1.isSegalSpace_curry_comp_evaluation ((consFunctor 1).obj (b, K.unop))

/-- **The second product**: in the second direction the levels with first index one are a Segal
object with a trivial level of points. -/
theorem isSegalObject_secondDirection : IsSegalObject (secondDirection Y ⦋1⦌) where
  segal_obj b := ((hY.curry_obj ⦋1⦌).curry_obj b.unop).1
  contractible_zero K := isWeakEquivalence_toUnit_one_zero hc
    (k := (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, K.unop))) rfl rfl
  segal K := (hY.curry_obj ⦋1⦌).1.isSegalSpace_curry_comp_evaluation K.unop

end HigherFusion

end
