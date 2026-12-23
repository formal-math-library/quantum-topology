import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Other.Proofs.Category.Modular.CentralCharge

/-!
# The central charges of a ribbon fusion category

For a ribbon fusion category over `ℂ` the proofs call a rational number `c` an additive central
charge when the multiplicative central charge is `exp (2 π i c / 8)`.  The official additive central
charge is the class in `ℚ / 8ℤ` with this property, and zero when there is none.  So a rational
number is an additive central charge of the proofs exactly when its class is the official one and
the multiplicative central charge is a root of unity.  The latter always holds in a modular
category.

## Main results

* `multiplicativeCentralCharge_eq`: the multiplicative central charges are equal.
* `isAdditiveCentralCharge_iff`: the additive central charges of a ribbon fusion category.
* `isAdditiveCentralCharge_iff_of_isModular`: the additive central charges of a modular category.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace Published2.Links.CentralCharge

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C]

/-- The multiplicative central charge of a ribbon fusion category over `ℂ` is the official one, for
the twist of the category and the identity embedding of `ℂ`. -/
theorem multiplicativeCentralCharge_eq [Canon.IsFusionCategory ℂ C] :
    Canon.multiplicativeCentralCharge C = centralCharge (RingHom.id ℂ) (otherTwist C) := by
  have hF : IsFusion ℂ C := IsFusion.of_otherFusionCategory ℂ C
  have hθ := isRibbon_otherTwist C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  have h₁ := otherGaussSum_eq ℂ hθ ⟨hF, hθ⟩
  have h₂ := otherSphericalDim_eq ℂ hθ ⟨hF, hθ⟩
  rw [toOtherRibbonCategory_otherTwist] at h₁ h₂
  rw [centralCharge_id, ← h₁, ← h₂]
  rfl

/-- **Additive central charges agree**: a rational number `c` is an additive central charge of a
ribbon fusion category over `ℂ` exactly when the multiplicative central charge is a root of unity
and the official additive central charge is the class of `c` modulo `8`. -/
theorem isAdditiveCentralCharge_iff [Canon.IsFusionCategory ℂ C] (c : ℚ) :
    Canon.IsAdditiveCentralCharge C c ↔
      IsOfFinOrder (centralCharge (RingHom.id ℂ) (otherTwist C)) ∧
        additiveCentralCharge (otherTwist C) = (c : AddCircle (8 : ℚ)) := by
  rw [Canon.IsAdditiveCentralCharge, multiplicativeCentralCharge_eq, ← chargePhase_coe]
  constructor
  · intro h
    refine ⟨?_, additiveCentralCharge_eq_of_chargePhase_eq _ h.symm⟩
    obtain ⟨n, hn, h1⟩ := (mem_range_chargePhase_iff _).1 ⟨_, h.symm⟩
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h1⟩
  · rintro ⟨h, hc⟩
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← hc, chargePhase_additiveCentralCharge _ hn.ne' h1]

/-- In a modular category over `ℂ` a rational number is an additive central charge exactly when its
class modulo `8` is the official additive central charge. -/
theorem isAdditiveCentralCharge_iff_of_isModular [Canon.IsModularCategory ℂ C] (c : ℚ) :
    Canon.IsAdditiveCentralCharge C c ↔
      additiveCentralCharge (otherTwist C) = (c : AddCircle (8 : ℚ)) := by
  rw [isAdditiveCentralCharge_iff, and_iff_right]
  exact (isModular_of_otherModular ℂ).isOfFinOrder_centralCharge_map (RingHom.id ℂ)

end Published2.Links.CentralCharge
