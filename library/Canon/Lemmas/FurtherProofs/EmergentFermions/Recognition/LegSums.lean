import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Sums of 2-morphisms between the legs of squares
-/

universe w w₂ v₂ u₂

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable (k : Type w) [Field k] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

include k in
/-- Sums of commuting pairs of 2-morphisms between legs commute. -/
theorem legsComm_sum {a b a' b' : D} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {J : Type*} (S : Finset J) {f : J → (u ⟶ u₂)}
    {g : J → (v ⟶ v₂)} (h : ∀ j ∈ S, LegsComm n m (f j) (g j)) :
    LegsComm n m (∑ j ∈ S, f j) (∑ j ∈ S, g j) := by
  unfold LegsComm
  rw [LocallyLinear.sum_whiskerRight (k := k), LocallyLinear.whiskerLeft_sum (k := k),
    Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl h

end FurtherProofs.EmergentFermions
