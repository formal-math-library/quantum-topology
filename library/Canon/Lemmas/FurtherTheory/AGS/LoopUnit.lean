import Canon.Lemmas.FurtherTheory.AGS.FactorIncl

/-!
# The matrices of a loop are invertible

A map of algebras acts on matrices, entry by entry, and the matrices of every loop of every pattern
form a unit.

## Main results

* `FurtherTheory.AGS.pushHom`: a map of algebras acts on matrices, entry by entry.
* `FurtherTheory.AGS.isUnit_generator`, `FurtherTheory.AGS.isUnit_loopMonodromy`: the matrices
  of a loop form a unit, and so do the normalised ones.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A map of algebras acts on matrices, entry by entry. -/
def pushHom {A B : C} [MonObj A] [MonObj B] (φ : A ⟶ B) [IsMonHom φ] :
    Monodromy A →* Monodromy B where
  toFun M := fun V => M V ≫ φ
  map_one' := funext fun V => by
    show (ε_ V (Vᘁ : C) ≫ η[A]) ≫ φ = ε_ V (Vᘁ : C) ≫ η[B]
    rw [Category.assoc, IsMonHom.one_hom]
  map_mul' M N := funext fun V => by
    have key : ∀ {X Y Z : C} (d : X ⟶ Y ⊗ Z) (f : Y ⟶ A) (g : Z ⟶ A),
        (d ≫ f ▷ Z ≫ A ◁ g ≫ μ[A]) ≫ φ = d ≫ (f ≫ φ) ▷ Z ≫ B ◁ (g ≫ φ) ≫ μ[B] :=
      fun {X Y Z} d f g => by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, IsMonHom.mul_hom,
          MonoidalCategory.tensorHom_def]
        rw [whisker_exchange_assoc]
    exact key (matrixComonoid V).comul (M V) (N V)

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The normalised matrices of a loop form a unit.** -/
theorem isUnit_loopMonodromy {n : ℕ} (κ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n) (F : CoendAlgebra C)
    (i : Fin n) : IsUnit (loopMonodromy κ P F i) :=
  _root_.AGS.isUnit_loopMonodromy κ P F i

/-- **The matrices of a loop form a unit.** -/
theorem isUnit_generator {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C) (i : Fin n) :
    IsUnit (generator P F i) := by
  obtain ⟨N, h⟩ := exists_inverseMatrix P F (f := factorIncl F.one) (fun _ => rfl)
    (c := fun V => 𝟙 V) (M := generator P F i) fun V => by
      rw [whiskerLeft_id, Category.id_comp]
      rfl
  exact ⟨⟨_, N, funext fun V => (h V).1, funext fun V => (h V).2⟩, rfl⟩

end FurtherTheory.AGS
