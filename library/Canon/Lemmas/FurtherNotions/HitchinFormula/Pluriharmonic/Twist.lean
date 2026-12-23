/-
The twists of the representations of a surface group of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Partner
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Symmetry

/-!
# Twists in genus two

The twist of a class for `(2, 2, 0)` by a character is unique, and multiplies the quadruple of unit
quaternions of a representation by signs.

## Main result

* `FurtherNotions.HitchinFormula.exists_twistRep`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- **The twist by a character on representations** multiplies the quadruples by signs, and gives
the twist of the classes in both directions. -/
theorem exists_twistRep (χ : Fin 2 × Fin 2 → ZMod 2) :
    ∃ (σ : Fin 2 × Fin 2 → ℝ) (hσ : ∀ x, σ x * σ x = 1) (T : Tip.Rep → Tip.Rep),
      (∀ ρ, Tip.quad (T ρ) = Tip.shift hσ 0 (Tip.quad ρ)) ∧
        ∀ (m : SpecialUnitaryModuli 2 2 0) ρ,
          (QuantumModuli.IsTwist χ m (Quotient.mk'' ρ) → m = Quotient.mk'' (T ρ)) ∧
            (QuantumModuli.IsTwist χ (Quotient.mk'' ρ) m → m = Quotient.mk'' (T ρ)) := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  let σ : Fin 2 × Fin 2 → ℝ := fun x => if χ x = 0 then 1 else -1
  have hσ : ∀ x, σ x * σ x = 1 := fun x => by by_cases h0 : χ x = 0 <;> simp [σ, h0]
  have hs := Tip.isSymmetry_shift hσ 0
  have hss : ∀ a, Tip.shift hσ 0 (Tip.shift hσ 0 a) = a := fun a => funext fun x => by
    rw [Tip.shift_apply, Tip.shift_apply, smul_smul, add_zero, add_zero, hσ, one_smul]
  have key : ∀ {ρ ρ' : Tip.Rep}, (∀ x, ρ'.1 (some x) =
      (specialUnitaryCentre 2 (χ x)).1 * ρ.1 (some x)) →
        Tip.quad ρ' = Tip.shift hσ 0 (Tip.quad ρ) := fun {ρ ρ'} h => funext fun x => by
    refine Quaternion.toMatrix_injective ?_
    rw [Tip.shift_apply, add_zero]
    rcases h01 (χ x) with h0 | h0
    · rw [show σ x = 1 from if_pos h0, one_smul, Tip.quad, Tip.quad, Tip.toMatrix_quat,
        Tip.toMatrix_quat, h, h0, Submonoid.coe_mul, specialUnitaryCentre_two_zero, one_mul]
    · rw [show σ x = -1 from if_neg (by rw [h0]; decide), neg_one_smul, map_neg, Tip.quad, Tip.quad,
        Tip.toMatrix_quat, Tip.toMatrix_quat, h, h0, Submonoid.coe_mul,
        specialUnitaryCentre_two_one, neg_one_mul]
  choose T hT using fun ρ : Tip.Rep => Tip.exists_quad_eq
    ((hs.isUnitary_iff _).2 (Tip.isUnitary_quad ρ))
    ((hs.relator_iff _ (Tip.isUnitary_quad ρ)).2 (Tip.relator_quad ρ))
  refine ⟨σ, hσ, T, hT, fun m ρ => ⟨?_, ?_⟩⟩
  · rintro ⟨ρ₁, ρ₂, rfl, h2, h⟩
    obtain ⟨k, hk, hkq⟩ := Tip.mk_eq_iff.1 h2
    refine Tip.mk_eq_iff.2 ⟨k, hk, ?_⟩
    rw [hT, ← hkq, key h, ← hs.conjQuad, hss]
  · rintro ⟨ρ₁, ρ₂, h1, rfl, h⟩
    obtain ⟨k, hk, hkq⟩ := Tip.mk_eq_iff.1 h1
    refine Tip.mk_eq_iff.2 ⟨k, hk, ?_⟩
    rw [hT, ← hkq, key h, ← hs.conjQuad]

end FurtherNotions.HitchinFormula
