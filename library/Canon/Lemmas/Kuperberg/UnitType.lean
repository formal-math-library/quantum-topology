/-
The laws of integrals with values in the unit object, with and without the unit isomorphisms.
-/
import Canon.Kuperberg.HopfObject

/-!
# The laws of integrals with values in the unit object

The law of an integral `H ⟶ L` of a Hopf object is an equation of morphisms `H ⟶ L ⊗ H`. For the
unit object `L` it can be written as an equation of endomorphisms of `H`, with a unit isomorphism at
the end; so can the laws of left integrals and of cointegrals.

* `Kuperberg.comul_whiskerRight_iff`, `Kuperberg.comul_whiskerLeft_iff`: the laws of integrals.
* `Kuperberg.whiskerRight_mul_iff`, `Kuperberg.whiskerLeft_mul_iff`: the laws of cointegrals.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H]

/-- The law of a right integral with values in the unit object. -/
theorem comul_whiskerRight_iff (f : H ⟶ 𝟙_ C) :
    Δ ≫ f ▷ H = f ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η ↔ Δ ≫ f ▷ H ≫ (λ_ H).hom = f ≫ η := by
  rw [← cancel_mono (λ_ H).hom]
  simp [← unitors_inv_equal]

/-- The law of a left integral with values in the unit object. -/
theorem comul_whiskerLeft_iff (f : H ⟶ 𝟙_ C) :
    Δ ≫ H ◁ f = f ≫ (λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ↔ Δ ≫ H ◁ f ≫ (ρ_ H).hom = f ≫ η := by
  rw [← cancel_mono (ρ_ H).hom]
  simp [← unitors_equal]

/-- The law of a right cointegral which is a vector. -/
theorem whiskerRight_mul_iff (e : 𝟙_ C ⟶ H) :
    e ▷ H ≫ μ = 𝟙_ C ◁ ε ≫ (ρ_ (𝟙_ C)).hom ≫ e ↔ (λ_ H).inv ≫ e ▷ H ≫ μ = ε ≫ e := by
  rw [← cancel_epi (λ_ H).inv]
  simp [← unitors_equal]

/-- The law of a left cointegral which is a vector. -/
theorem whiskerLeft_mul_iff (e : 𝟙_ C ⟶ H) :
    H ◁ e ≫ μ = ε ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ e ↔ (ρ_ H).inv ≫ H ◁ e ≫ μ = ε ≫ e := by
  rw [← cancel_epi (ρ_ H).inv]
  simp [← unitors_inv_equal]

end Kuperberg
