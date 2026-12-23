/-
A self-dual object with two summands in its square has the braiding of the Kauffman bracket.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualCrossing
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Kauffman bracket form of a braiding

Let the self-dual object `X` have a braiding with itself that is a combination of the identity
and the cup over a cap, the two being independent.

* `KazhdanWenzl.SelfDual.exists_bracket`: the braiding is `a + a⁻¹ e`, its inverse `a⁻¹ + a e`,
  the loop value is `-(a ^ 2 + a⁻¹ ^ 2)` and the kink is `-a⁻¹ ^ 3`.
-/

open CategoryTheory MonoidalCategory
open TubaWenzl (cupcap)

namespace KazhdanWenzl.SelfDual

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} [ExactPairing X X]

/-- Contracting a morphism `X ⟶ X ⊗ X ⊗ X` with a further strand on the left. -/
def contractLeft (h : X ⟶ (X ⊗ X) ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  X ◁ h ≫ (α_ X (X ⊗ X) X).inv ≫ (α_ X X X).inv ▷ X ≫ (ε_ X X ▷ X) ▷ X ≫ (λ_ X).hom ▷ X

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The cup and cap on the first two factors contract to the identity. -/
theorem contractLeft_capFirst : contractLeft (capFirst X) = 𝟙 (X ⊗ X) := by
  calc contractLeft (capFirst X)
      = 𝟙 _ ⊗≫ (X ◁ η_ X X ≫ (α_ X X X).inv ≫ ε_ X X ▷ X) ▷ X ⊗≫ 𝟙 _ := by
        simp only [contractLeft, capFirst]
        monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ X).hom ≫ (λ_ X).inv) ▷ X ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation]
    _ = 𝟙 _ := by monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The cup and cap on the last two factors contract to the cup over the cap. -/
theorem contractLeft_capLast : contractLeft (capLast X) = cupcap X := by
  calc contractLeft (capLast X)
      = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ η_ X X ≫ ε_ X X ▷ (X ⊗ X)) ⊗≫ 𝟙 _ := by
        simp only [contractLeft, capLast]
        monoidal
    _ = 𝟙 _ ⊗≫ (ε_ X X ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ X X) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [cupcap]; monoidal

/-- The two ways to cap two of three strands are independent when the identity and the cup over
a cap are. -/
theorem eq_zero_of_smul_capFirst_add_smul_capLast {s t : k}
    (hind : ∀ s t : k, s • 𝟙 (X ⊗ X) + t • cupcap X = 0 → s = 0 ∧ t = 0)
    (h : s • capFirst X + t • capLast X = 0) : s = 0 ∧ t = 0 := by
  refine hind s t ?_
  have e := congrArg contractLeft h
  rw [← contractLeft_capFirst, ← contractLeft_capLast]
  simpa [contractLeft, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    Preadditive.add_comp, Linear.smul_comp] using e

variable [BraidedCategory C]

/-- **The Kauffman bracket.** A braiding `a + b e` with the identity and `e` independent and
loop value `d` has `b = a⁻¹`, `d = -(a ^ 2 + a⁻¹ ^ 2)` and inverse `a⁻¹ + a e`. -/
theorem exists_bracket (hind : ∀ s t : k, s • 𝟙 (X ⊗ X) + t • cupcap X = 0 → s = 0 ∧ t = 0)
    {a b d : k} (hd : η_ X X ≫ ε_ X X = d • 𝟙 (𝟙_ C))
    (hβ : (β_ X X).hom = a • 𝟙 (X ⊗ X) + b • cupcap X) :
    a ≠ 0 ∧ b = a⁻¹ ∧ d = -(a ^ 2 + a⁻¹ ^ 2) ∧
      (β_ X X).inv = a⁻¹ • 𝟙 (X ⊗ X) + a • cupcap X ∧
      η_ X X ≫ (β_ X X).hom = (-(a⁻¹ ^ 3)) • η_ X X ∧
      (β_ X X).hom ≫ ε_ X X = (-(a⁻¹ ^ 3)) • ε_ X X := by
  have hee : cupcap X ≫ cupcap X = d • cupcap X := by
    simp only [cupcap, Category.assoc]
    rw [reassoc_of% hd, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  have hηe : η_ X X ≫ cupcap X = d • η_ X X := by
    rw [cupcap, reassoc_of% hd, Linear.smul_comp, Category.id_comp]
  have heε : cupcap X ≫ ε_ X X = d • ε_ X X := by
    rw [cupcap, Category.assoc, hd, Linear.comp_smul, Category.comp_id]
  have hone : ∀ f : X ⊗ X ⟶ X ⊗ X, (a • 𝟙 (X ⊗ X) + b • cupcap X) ≫ f = 𝟙 _ →
      f = (β_ X X).inv := fun f hf => by
    rw [← hβ] at hf
    exact (cancel_epi (β_ X X).hom).1 (hf.trans (β_ X X).hom_inv_id.symm)
  have hF : onFirst (β_ X X).hom = a • 𝟙 _ + b • (cupFirst X ≫ capFirst X) := by
    rw [hβ, ← onFirst_cupCap]
    simp only [onFirst, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight]
  have hL : onLast (β_ X X).hom = a • 𝟙 _ + b • (cupLast X ≫ capLast X) := by
    rw [hβ, ← onLast_cupCap]
    simp [onLast, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      Preadditive.add_comp, Preadditive.comp_add]
  have hcF : capFirst X ≫ cupFirst X = d • 𝟙 X := by
    simp only [capFirst, cupFirst, Category.assoc]
    rw [← comp_whiskerRight_assoc, hd, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  have step : capFirst X ≫ onLast (β_ X X).hom = a • capFirst X + b • capLast X := by
    simp [hL]
  have h : (a * (a + b * d) + b * b) • capFirst X + (a * b - 1) • capLast X = 0 := by
    have e := SelfDual.capFirst_braiding X
    rw [← Category.assoc, step, hF] at e
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, reassoc_of% hcF, Category.id_comp, capLast_cupFirst_assoc] at e
    linear_combination (norm := module) e
  obtain ⟨e1, e2⟩ := eq_zero_of_smul_capFirst_add_smul_capLast hind h
  have hab : a * b = 1 := sub_eq_zero.1 e2
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  subst hb
  have hd' : d = -(a ^ 2 + a⁻¹ ^ 2) := by linear_combination e1 - d * hab
  have hkink : a + a⁻¹ * d = -(a⁻¹ ^ 3) := by
    rw [hd']
    field_simp
    ring
  have h0 : a * a + a⁻¹ * a⁻¹ + d = 0 := by linear_combination hd'
  refine ⟨ha, rfl, hd', (hone _ ?_).symm, ?_, ?_⟩
  · simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hee, smul_smul, smul_add]
    match_scalars
    · field_simp
    · linear_combination h0 + d * hab
  · rw [hβ, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, Category.comp_id, hηe,
      smul_smul, ← add_smul, hkink]
  · rw [hβ, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Category.id_comp, heε,
      smul_smul, ← add_smul, hkink]

end KazhdanWenzl.SelfDual
