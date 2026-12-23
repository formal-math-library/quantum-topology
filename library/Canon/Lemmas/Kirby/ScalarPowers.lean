/-
Morphisms of a linear category up to the powers of a scalar.
-/
import Canon.Kirby.SignedCobordismCategory

/-!
# Morphisms up to powers of a scalar

Dividing a linear category by the powers of a scalar identifies two morphisms exactly when one is
an integer power of the scalar times the other.

## Main results

* `Kirby.unitMultiple_congruence`: multiples by the units of a subgroup are a congruence.
* `Kirby.quotient_scalarPowerRel_map_eq_iff`: when two morphisms agree in the quotient.
-/

namespace Kirby

open CategoryTheory

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- To be multiples of each other by units in a given subgroup is a congruence. -/
theorem unitMultiple_congruence (S : Subgroup kˣ) :
    Congruence (fun _ _ f g => ∃ u ∈ S, g = (u : k) • f : HomRel C) where
  equivalence := by
    refine ⟨fun f => ⟨1, S.one_mem, by simp⟩, ?_, ?_⟩
    · rintro f _ ⟨u, hu, rfl⟩
      exact ⟨u⁻¹, S.inv_mem hu, by simp [smul_smul]⟩
    · rintro f _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨v * u, S.mul_mem hv hu, by simp [smul_smul]⟩
  comp_left := by
    rintro _ _ _ f g _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, Linear.comp_smul _ _ _ _ _ _⟩
  comp_right := by
    rintro _ _ _ f _ g ⟨u, hu, rfl⟩
    exact ⟨u, hu, Linear.smul_comp _ _ _ _ _ _⟩

/-- In the quotient by `scalarPowerRel δ` two morphisms agree exactly when the second is an integer
power of `δ` times the first, where only the power `0` is allowed if `δ = 0`. -/
theorem quotient_scalarPowerRel_map_eq_iff (δ : k) {X Y : C} (f g : X ⟶ Y) :
    (Quotient.functor (scalarPowerRel δ : HomRel C)).map f =
        (Quotient.functor (scalarPowerRel δ : HomRel C)).map g ↔
      ∃ n : ℤ, (δ ≠ 0 ∨ n = 0) ∧ g = δ ^ n • f := by
  obtain ⟨S, hS⟩ : ∃ S : Subgroup kˣ, (scalarPowerRel δ : HomRel C) =
      fun _ _ f g => ∃ u ∈ S, g = (u : k) • f := by
    rcases eq_or_ne δ 0 with rfl | hδ
    · refine ⟨⊥, ?_⟩
      funext X Y f g
      simp [scalarPowerRel]
    · refine ⟨Subgroup.zpowers (Units.mk0 δ hδ), ?_⟩
      funext X Y f g
      simp [scalarPowerRel, hδ, Subgroup.mem_zpowers_iff]
  have : Congruence (scalarPowerRel δ : HomRel C) := hS ▸ unitMultiple_congruence S
  exact Quotient.functor_map_eq_iff _ f g

end Kirby
