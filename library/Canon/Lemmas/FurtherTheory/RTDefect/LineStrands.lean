/-
Strands at spheres with one mark in each row.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.StrandEnds

/-!
# Strands between two marks

If there is one mark in each row, a strand from one to the other gives the same below and above a
morphism exactly when the morphism commutes with the actions, in either half.

## Main results

* `FurtherTheory.RTDefect.withStrand_eq_iff`: the two strands agree for module maps alone.
* `FurtherTheory.RTDefect.regularAct_comm_iff`: at the negative end of a wall its algebra multiplies
  from the right.
-/

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace FurtherTheory.RTDefect

open DefectTQFT.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {A : B}

/-- A strand between the rows gives the same at both ends exactly when the morphism commutes with
the actions.  It makes no turn. -/
theorem withStrand_eq_iff (θ : 𝟭 B ≅ 𝟭 B) {X : Bool → B} (g : X false ⟶ X true) (behind : Bool)
    (s s' : ℤˣ) {b b' : Bool} (hb : b ≠ b') (i i' : ℕ) (a : ∀ b, A ⊗ X b ⟶ X b) :
    withStrand (n := fun _ => 1) (X := fun b _ => X b) (g ▷ 𝟙_ B) behind b 0
          (strandTurn θ behind s b b' i i' A ▷ X b ≫ a b) =
        withStrand (n := fun _ => 1) (X := fun b _ => X b) (g ▷ 𝟙_ B) behind b' 0
          (strandTurn θ behind s' b' b i' i A ▷ X b' ≫ a b') ↔
      A ◁ g ≫ a true = a false ≫ g := by
  rw [strandTurn, if_neg fun h => hb h.2.1, strandTurn, if_neg fun h => hb h.2.1.symm,
    id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp]
  have key :
      withStrand (n := fun _ => 1) (X := fun b _ => X b) (g ▷ 𝟙_ B) behind false 0 (a false) =
        withStrand (n := fun _ => 1) (X := fun b _ => X b) (g ▷ 𝟙_ B) behind true 0 (a true) ↔
        A ◁ g ≫ a true = a false ≫ g := by
    change ((α_ A (X false) (𝟙_ B)).inv ≫ a false ▷ 𝟙_ B) ≫ g ▷ 𝟙_ B =
      A ◁ g ▷ 𝟙_ B ≫ (α_ A (X true) (𝟙_ B)).inv ≫ a true ▷ 𝟙_ B ↔ _
    rw [associator_inv_naturality_middle_assoc, Category.assoc, cancel_epi, ← comp_whiskerRight,
      ← comp_whiskerRight, whiskerRight_iff, eq_comm]
  cases b <;> cases b'
  exacts [absurd rfl hb, key, eq_comm.trans key, absurd rfl hb]

/-- To commute with the action of an algebra on itself at the negative end of a wall is to commute
with the multiplication from the right. -/
theorem regularAct_comm_iff (θ : 𝟭 B ≅ 𝟭 B) (first : Bool) {A : Mon B} (f : A.X ⟶ A.X) :
    A.X ◁ f ≫ regularAct θ first (-1) A = regularAct θ first (-1) A ≫ f ↔
      f ▷ A.X ≫ μ = μ ≫ f := by
  have key (t : A.X ⟶ A.X) [IsIso t] : A.X ◁ f ≫ t ▷ A.X ≫ strandCrossing first A.X A.X ≫ μ =
      (t ▷ A.X ≫ strandCrossing first A.X A.X ≫ μ) ≫ f ↔ f ▷ A.X ≫ μ = μ ≫ f := by
    rw [whisker_exchange_assoc, Category.assoc, Category.assoc, cancel_epi]
    cases first
    · change A.X ◁ f ≫ (β_ A.X A.X).hom ≫ μ = (β_ A.X A.X).hom ≫ μ ≫ f ↔ _
      rw [BraidedCategory.braiding_naturality_right_assoc, cancel_epi]
    · change A.X ◁ f ≫ (β_ A.X A.X).inv ≫ μ = (β_ A.X A.X).inv ≫ μ ≫ f ↔ _
      rw [BraidedCategory.braiding_inv_naturality_right_assoc, cancel_epi]
  cases first
  · exact key (𝟙 _)
  · exact key (θ.inv.app A.X)

end FurtherTheory.RTDefect
