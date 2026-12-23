import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Categories whose addition is determined

A category in which every object occurs twice in another one has at most one preadditive
structure.  No direct sums are needed: in a linear category it is enough that a circle has the
value two and can be joined to its neighbour.

* `FurtherNotions.DoubledObjects.subsingleton_preadditive`: the addition is determined.
* `FurtherNotions.DoubledObjects.exists_double_of_circles`: two copies of an object from circles.
-/

namespace FurtherNotions.DoubledObjects

open CategoryTheory Limits

variable {C : Type*} [Category* C]

/-- A sum of morphisms out of an object that occurs twice in another one is a composite in which
each of two additions can be used. -/
theorem add_eq_add (P Q : Preadditive C) [HasZeroMorphisms C] {X Y Z : C} {i j : X ⟶ Z}
    {p q : Z ⟶ X} (hip : i ≫ p = 𝟙 X) (hjq : j ≫ q = 𝟙 X) (hiq : i ≫ q = 0) (hjp : j ≫ p = 0)
    (f g : X ⟶ Y) : (P.homGroup X Y).add f g = (Q.homGroup X Y).add f g := by
  have hP : ‹HasZeroMorphisms C› = P.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have hQ : ‹HasZeroMorphisms C› = Q.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have h : (P.homGroup X Z).add i j ≫ (Q.homGroup Z Y).add (p ≫ f) (q ≫ g) =
      (P.homGroup X Y).add f g := by
    refine (P.add_comp _ _ _ _ _ _).trans (congrArg₂ _ ?_ ?_) <;>
      refine (Q.comp_add _ _ _ _ _ _).trans ?_ <;> subst hQ
    · rw [reassoc_of% hip, reassoc_of% hiq, zero_comp]
      exact add_zero f
    · rw [reassoc_of% hjp, reassoc_of% hjq, zero_comp]
      exact zero_add g
  refine h.symm.trans ((Q.comp_add _ _ _ _ _ _).trans (congrArg₂ _ ?_ ?_)) <;>
    rw [← Category.assoc] <;> refine (congrArg (· ≫ _) (P.add_comp _ _ _ _ _ _)).trans ?_ <;>
    subst hP
  · rw [hip, hjp]
    exact (congrArg (· ≫ f) ((P.homGroup X X).add_zero _)).trans (Category.id_comp f)
  · rw [hiq, hjq]
    exact (congrArg (· ≫ g) ((P.homGroup X X).zero_add _)).trans (Category.id_comp g)

attribute [local ext] Preadditive

/-- A category in which every object occurs twice in another one has at most one preadditive
structure. -/
theorem subsingleton_preadditive [HasZeroMorphisms C]
    (h : ∀ X : C, ∃ (Z : C) (i j : X ⟶ Z) (p q : Z ⟶ X),
      i ≫ p = 𝟙 X ∧ j ≫ q = 𝟙 X ∧ i ≫ q = 0 ∧ j ≫ p = 0) : Subsingleton (Preadditive C) := by
  refine ⟨fun P Q => Preadditive.ext ?_⟩
  funext X Y
  obtain ⟨Z, i, j, p, q, hip, hjq, hiq, hjp⟩ := h X
  exact AddCommGroup.ext (funext₂ fun f g => add_eq_add P Q hip hjq hiq hjp f g)

/-- Two circles beside an object, closed as they are or joined to one, give two copies of it. -/
theorem exists_double_of_circles {k : Type*} [Field k] [CharZero k] [Preadditive C] [Linear k C]
    {A B D : C} {u : A ⟶ B} {c : B ⟶ A} {u₀ u₁ : B ⟶ D} {c₀ c₁ : D ⟶ B}
    (h : u ≫ c = (2 : k) • 𝟙 A) (h₀₀ : u₀ ≫ c₀ = (2 : k) • 𝟙 B) (h₁₁ : u₁ ≫ c₁ = (2 : k) • 𝟙 B)
    (h₀₁ : u₀ ≫ c₁ = 𝟙 B) (h₁₀ : u₁ ≫ c₀ = 𝟙 B) :
    ∃ (i j : A ⟶ D) (p q : D ⟶ A), i ≫ p = 𝟙 A ∧ j ≫ q = 𝟙 A ∧ i ≫ q = 0 ∧ j ≫ p = 0 := by
  have three : (2 * 2 : k) • 𝟙 B - 𝟙 B = (3 : k) • 𝟙 B := by
    conv_lhs => rw [← one_smul k (𝟙 B), smul_smul, ← sub_smul]
    norm_num
  have e₀ : u₀ ≫ ((2 : k) • c₀ - c₁) = (3 : k) • 𝟙 B := by
    rw [Preadditive.comp_sub, Linear.comp_smul, h₀₀, h₀₁, smul_smul, three]
  have e₁ : u₁ ≫ ((2 : k) • c₁ - c₀) = (3 : k) • 𝟙 B := by
    rw [Preadditive.comp_sub, Linear.comp_smul, h₁₁, h₁₀, smul_smul, three]
  have e₂ : u₀ ≫ ((2 : k) • c₁ - c₀) = 0 := by
    rw [Preadditive.comp_sub, Linear.comp_smul, h₀₀, h₀₁, sub_self]
  have e₃ : u₁ ≫ ((2 : k) • c₀ - c₁) = 0 := by
    rw [Preadditive.comp_sub, Linear.comp_smul, h₁₁, h₁₀, sub_self]
  have six : (6 : k)⁻¹ * (3 * 2) = 1 := by norm_num
  refine ⟨u ≫ u₀, u ≫ u₁, (6 : k)⁻¹ • ((2 : k) • c₀ - c₁) ≫ c,
    (6 : k)⁻¹ • ((2 : k) • c₁ - c₀) ≫ c, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Category.assoc, Linear.comp_smul]
  · rw [reassoc_of% e₀, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h, smul_smul,
      smul_smul, mul_assoc, six, one_smul]
  · rw [reassoc_of% e₁, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h, smul_smul,
      smul_smul, mul_assoc, six, one_smul]
  · rw [reassoc_of% e₂, zero_comp, comp_zero, smul_zero]
  · rw [reassoc_of% e₃, zero_comp, comp_zero, smul_zero]

end FurtherNotions.DoubledObjects
