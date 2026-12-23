/-
Rescaling the weights of a special orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Mathlib.Tactic.FieldSimp

/-!
# Rescaling a special orbifold datum

The weights of a special orbifold datum are determined up to a scalar: for every `c ≠ 0` the maps
`c⁻² α`, `c⁻² ᾱ` with the weights `c ψ` and `c⁻¹ φ` satisfy the same moves.

## Main definition

* `FurtherTheory.rescaledDatum D c`: the rescaled datum.
-/

universe w v u

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The action by a multiple from the left is the multiple of the action. -/
theorem actLeftBy_smul {A M : C} [MonObj A] (l : A ⊗ M ⟶ M) (c : k) (f : A ⟶ A) :
    actLeftBy l (c • f) = c • actLeftBy l f := by
  simp [actLeftBy]

/-- The action by a multiple from the right is the multiple of the action. -/
theorem actRightBy_smul {A M : C} [MonObj A] (r : M ⊗ A ⟶ M) (c : k) (f : A ⟶ A) :
    actRightBy r (c • f) = c • actRightBy r f := by
  simp [actRightBy]

variable [RightRigidCategory C] {T : C} (c : k) (f : T ⊗ T ⟶ T ⊗ T)

theorem bentLeftTop_smul : bentLeftTop (c • f) = c • bentLeftTop f := by
  simp [bentLeftTop, monoidalComp]

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

theorem crossedCap_smul : crossedCap θ (c • f) = c • crossedCap θ f := by
  simp [crossedCap, monoidalComp]

theorem crossedCup_smul : crossedCup θ (c • f) = c • crossedCup θ f := by
  simp [crossedCup, monoidalComp]

theorem bentLeftBottom_smul : bentLeftBottom θ (c • f) = c • bentLeftBottom θ f := by
  simp [bentLeftBottom, monoidalComp]

variable {θ}

/-- The datum with the weights `c ψ` and `c⁻¹ φ`. -/
def rescaledDatum (D : SpecialOrbifoldDatum k θ) (c : kˣ) : SpecialOrbifoldDatum k θ where
  exists_mulEquiv_end := D.exists_mulEquiv_end
  isRibbon := D.isRibbon
  A := D.A
  comul_mul := D.comul_mul
  symmetric := D.symmetric
  T := D.T
  bimodule := D.bimodule
  alpha := ((c ^ (-2 : ℤ) : kˣ) : k) • D.alpha
  alphaBar := ((c ^ (-2 : ℤ) : kˣ) : k) • D.alphaBar
  psi :=
    { hom := (c : k) • D.psi.hom
      inv := ((c⁻¹ : kˣ) : k) • D.psi.inv
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  phi := c⁻¹ * D.phi
  psi_mul_left := by simp [D.psi_mul_left]
  psi_mul_right := by simp [D.psi_mul_right]
  contraction_alpha := by simp [D.contraction_alpha]
  alpha_contraction := by simp [D.alpha_contraction]
  contraction_alphaBar := by simp [D.contraction_alphaBar]
  alphaBar_contraction := by simp [D.alphaBar_contraction]
  alpha_left := by simp [D.alpha_left]
  alpha_right_first := by simp [D.alpha_right_first]
  alpha_right_second := by simp [D.alpha_right_second]
  alpha_right_third := by simp [D.alpha_right_third]
  alphaBar_left := by simp [D.alphaBar_left]
  alphaBar_right_first := by simp [D.alphaBar_right_first]
  alphaBar_right_second := by simp [D.alphaBar_right_second]
  alphaBar_right_third := by simp [D.alphaBar_right_third]
  pentagon := by
    have h := D.pentagon
    simp only [actLeftBy_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  alphaBar_alpha := by
    have h := D.alphaBar_alpha
    simp only [actLeftBy_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  alpha_alphaBar := by
    have h := D.alpha_alphaBar
    simp only [actLeftBy_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  crossed_alpha_alphaBar := by
    have h := D.crossed_alpha_alphaBar
    simp only [actRightBy_smul, crossedCap_smul, crossedCup_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, MonoidalLinear.smul_whiskerRight] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  crossed_alphaBar_alpha := by
    have h := D.crossed_alphaBar_alpha
    simp only [actRightBy_smul, crossedCap_smul, crossedCup_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, MonoidalLinear.smul_whiskerRight] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  bent_alpha_alphaBar := by
    have h := D.bent_alpha_alphaBar
    simp only [actLeftBy_smul, actRightBy_smul, bentLeftTop_smul, bentLeftBottom_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  bent_alphaBar_alpha := by
    have h := D.bent_alphaBar_alpha
    simp only [actLeftBy_smul, actRightBy_smul, bentLeftTop_smul, bentLeftBottom_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h]
    congr 1
    push_cast [zpow_neg]
    field_simp
  loop_fst_snd := by
    refine Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
    have h := D.bubble_fst_snd
    simp only [actRightBy_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h, smul_smul]
    congr 1
    push_cast [zpow_neg, mul_zpow, inv_zpow]
    field_simp
  loop_zero_fst := by
    refine Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
    have h := D.bubble_zero_fst
    simp only [actLeftBy_smul, actRightBy_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h, smul_smul]
    congr 1
    push_cast [zpow_neg, mul_zpow, inv_zpow]
    field_simp
  loop_zero_snd := by
    refine Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
    have h := D.bubble_zero_snd
    simp only [actLeftBy_smul, actRightBy_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul] at h ⊢
    rw [h, smul_smul]
    congr 1
    push_cast [zpow_neg, mul_zpow, inv_zpow]
    field_simp

end FurtherTheory
