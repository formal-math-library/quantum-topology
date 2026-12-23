/-
The trace of an endomorphism of a dualisable object of a braided category, closed by the braiding.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Ring

/-!
# The braided trace

For an exact pairing of `Z` with `Z'` in a braided category, closing `f : Z ⟶ Z` with the
coevaluation, the braiding and the evaluation gives an endomorphism of the unit object. No twist
is used, so it is not multiplicative, but it is cyclic, and it is multiplicative over a factor
whose monodromy with the other one is a scalar.

* `TubaWenzl.braidTrace`: the trace.
* `TubaWenzl.braidTrace_comp_comm`: it is cyclic, also between different objects and pairings.
* `TubaWenzl.braidTrace_tensor_id`: its value on `Z ⊗ X` for self-dual `X` with scalar monodromy.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The coevaluation, the endomorphism, the braiding and the evaluation. -/
def braidTrace (Z Z' : C) [ExactPairing Z Z'] (f : Z ⟶ Z) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ Z Z' ≫ f ▷ Z' ≫ (β_ Z Z').hom ≫ ε_ Z Z'

/-- The braided trace is cyclic. -/
theorem braidTrace_comp_comm {Z Z' W W' : C} [ExactPairing Z Z'] [ExactPairing W W']
    (f : Z ⟶ W) (g : W ⟶ Z) : braidTrace Z Z' (f ≫ g) = braidTrace W W' (g ≫ f) := by
  let : HasRightDual Z := ⟨Z'⟩
  let : HasRightDual W := ⟨W'⟩
  obtain ⟨φ, h1, h2⟩ : ∃ φ : W' ⟶ Z', η_ W W' ≫ W ◁ φ = η_ Z Z' ≫ f ▷ Z' ∧
      φ ▷ Z ≫ ε_ Z Z' = W' ◁ f ≫ ε_ W W' :=
    ⟨fᘁ, coevaluation_comp_rightAdjointMate f, rightAdjointMate_comp_evaluation f⟩
  simp only [braidTrace, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% h1, whisker_exchange_assoc, braiding_naturality_right_assoc, h2,
    ← braiding_naturality_left_assoc]

/-- The braided trace of the unit object. -/
theorem braidTrace_unit : braidTrace (𝟙_ C) (𝟙_ C) (𝟙 _) = 𝟙 _ := by
  show (ρ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom = _
  simp [unitors_inv_equal]

variable [Preadditive C]

/-- The braided trace of a sum. -/
theorem braidTrace_sum [MonoidalPreadditive C] {Z Z' : C} [ExactPairing Z Z'] {ι : Type*}
    (s : Finset ι) (f : ι → (Z ⟶ Z)) :
    braidTrace Z Z' (∑ i ∈ s, f i) = ∑ i ∈ s, braidTrace Z Z' (f i) := by
  simp only [braidTrace, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The trace of `Z ⊗ X`**: for `X` dual to itself with loop value `δ`, with braiding eigenvalue
`l` on the coevaluation and with scalar monodromy `σ` with `Z`, it is `σ⁻¹ l δ` times that of
`Z`. -/
theorem braidTrace_tensor_id {Z Z' X : C} [ExactPairing Z Z'] [ExactPairing X X] {σ l δ t : k}
    (hσ : σ ≠ 0) (hm : (β_ Z X).hom ≫ (β_ X Z).hom = σ • 𝟙 (Z ⊗ X))
    (hl : η_ X X ≫ (β_ X X).hom = l • η_ X X) (hd : η_ X X ≫ ε_ X X = δ • 𝟙 (𝟙_ C))
    (ht : braidTrace Z Z' (𝟙 Z) = t • 𝟙 (𝟙_ C)) :
    braidTrace (Z ⊗ X) (X ⊗ Z') (𝟙 (Z ⊗ X)) = (σ⁻¹ * l * δ * t) • 𝟙 (𝟙_ C) := by
  have hβ : (β_ Z X).hom = σ • (β_ X Z).inv := by
    rw [← cancel_mono (β_ X Z).hom, hm, Linear.smul_comp, Iso.inv_hom_id]
  have hz : (η_ Z Z' ≫ (β_ Z Z').hom ≫ ε_ Z Z') = t • 𝟙 (𝟙_ C) := by
    simpa [braidTrace] using ht
  have k1 : Z ◁ η_ X X ≫ (α_ Z X X).inv ≫ (β_ Z X).hom ▷ X =
      σ⁻¹ • ((ρ_ Z).hom ≫ (λ_ Z).inv ≫ η_ X X ▷ Z ≫ (α_ X X Z).hom ≫ X ◁ (β_ X Z).hom ≫
        (α_ X Z X).inv) := by
    have n := braiding_naturality_right Z (η_ X X)
    rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at n
    simp only [Category.assoc] at n
    rw [← reassoc_of% n, Iso.inv_hom_id_assoc, hβ]
    simp [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, smul_smul, hσ]
  have k2 : X ◁ η_ Z Z' ≫ (β_ X (Z ⊗ Z')).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ η_ Z Z' ▷ X := by
    rw [braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  rw [braidTrace, id_whiskerRight, Category.id_comp, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation, braiding_tensor_left_hom, braiding_tensor_right_hom,
    braiding_tensor_right_hom]
  calc _ = η_ Z Z' ⊗≫ (Z ◁ (η_ X X ≫ (β_ X X).hom)) ▷ Z' ⊗≫
        ((Z ⊗ X) ◁ (β_ X Z').hom ≫ (β_ Z X).hom ▷ (Z' ⊗ X)) ⊗≫
        X ◁ ((β_ Z Z').hom ≫ ε_ Z Z') ▷ X ⊗≫ ε_ X X := by monoidal
    _ = l • (η_ Z Z' ⊗≫ (Z ◁ η_ X X ≫ (α_ Z X X).inv ≫ (β_ Z X).hom ▷ X) ▷ Z' ⊗≫
        X ◁ Z ◁ (β_ X Z').hom ⊗≫ X ◁ ((β_ Z Z').hom ≫ ε_ Z Z') ▷ X ⊗≫ ε_ X X) := by
      rw [whisker_exchange, hl]
      simp only [monoidalComp, Linear.comp_smul, Linear.smul_comp,
        MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
      congr 1
      monoidal
    _ = (l * σ⁻¹) • (𝟙 _ ⊗≫ (η_ Z Z' ▷ 𝟙_ C ≫ (Z ⊗ Z') ◁ 𝟙 (𝟙_ C)) ⊗≫ η_ X X ▷ (Z ⊗ Z') ⊗≫
        X ◁ (β_ X (Z ⊗ Z')).hom ⊗≫ X ◁ ((β_ Z Z').hom ≫ ε_ Z Z') ▷ X ⊗≫ ε_ X X) := by
      rw [k1, braiding_tensor_right_hom]
      simp only [monoidalComp, Linear.comp_smul, Linear.smul_comp,
        MonoidalLinear.smul_whiskerRight, smul_smul]
      congr 1
      monoidal
    _ = (l * σ⁻¹) • (𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ Z Z' ≫ η_ X X ▷ (Z ⊗ Z')) ⊗≫
        X ◁ (β_ X (Z ⊗ Z')).hom ⊗≫ X ◁ ((β_ Z Z').hom ≫ ε_ Z Z') ▷ X ⊗≫ ε_ X X) := by
      congr 1
      monoidal
    _ = (l * σ⁻¹) • (η_ X X ⊗≫ X ◁ (X ◁ η_ Z Z' ≫ (β_ X (Z ⊗ Z')).hom) ⊗≫
        X ◁ ((β_ Z Z').hom ≫ ε_ Z Z') ▷ X ⊗≫ ε_ X X) := by
      rw [whisker_exchange]
      congr 1
      monoidal
    _ = (l * σ⁻¹) • (η_ X X ⊗≫ X ◁ (η_ Z Z' ≫ (β_ Z Z').hom ≫ ε_ Z Z') ▷ X ⊗≫ ε_ X X) := by
      rw [k2]
      congr 1
      monoidal
    _ = (l * σ⁻¹) • (t • (η_ X X ≫ ε_ X X)) := by
      rw [hz]
      simp [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
    _ = _ := by
      rw [hd, smul_smul, smul_smul]
      congr 1
      ring

end TubaWenzl
