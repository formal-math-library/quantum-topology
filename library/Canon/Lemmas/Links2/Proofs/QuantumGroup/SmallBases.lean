/-
The bases of the small quantum group of `sl₂` in the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SmallSlTwo
import Canon.Models.QuantumSl2.SmallWeightBasis
import Canon.Published2.SmallSlTwo.WeightMonomial
import Canon.Published2.SmallSlTwoPBW

/-!
# Bases of the small quantum group of `sl₂`

In the proofs the small quantum group is the quotient `UqSl2.SmallU ζ ℓ` of `U_ζ(sl₂)`. An
isomorphism from it to the official `QuantumGroup.SmallSlTwo ζ ℓ` that matches the generators exists
except for `ζ² = 1` and `ℓ ≥ 2` (`Published2.Links.QuantumGroup.exists_algEquiv_smallSlTwo_iff`).
Every such isomorphism sends the two bases of the proofs to the official ones.

## Main statements

* `map_smallPbw`, `map_smallPbwBasis`: the monomials `F ^ a K ^ b E ^ c`.
* `map_weightIdem`, `map_weightBasis`: the weight idempotents, and the monomials `F ^ a π E ^ c`.
* `exists_weight_eq`: for odd `ℓ` every weight belongs to an official weight idempotent.
-/

noncomputable section

universe u

namespace Published2.Links.SmallBases

open _root_.QuantumGroup UqSl2 HenningsSmall

variable {k : Type u} [Field k] {ζ : kˣ} {ℓ : ℕ} [NeZero ℓ]
  {e : SmallU ζ ℓ ≃ₐ[k] SmallSlTwo ζ ℓ} (hE : e (toSmall ζ ℓ (gen .E)) = SmallSlTwo.E ζ ℓ)
  (hF : e (toSmall ζ ℓ (gen .F)) = SmallSlTwo.F ζ ℓ)
  (hK : e (toSmall ζ ℓ (gen .K)) = SmallSlTwo.K ζ ℓ)

include hE hF hK in
/-- **The PBW monomials** of the proofs are the members of the official PBW basis, for every `ζ` for
which the official basis is defined. -/
theorem map_smallPbw (h : (ζ : k) ^ (2 * ℓ) = 1) (a c : Fin ℓ) (b : ZMod ℓ) :
    e (smallPbw ζ ℓ (a, b, c)) = SmallSlTwoPBW.basis ζ ℓ h (a, ⟨b.val, b.val_lt⟩, c) := by
  simp only [smallPbw, map_mul, map_pow, hE, hF, hK, SmallSlTwoPBW.basis, Module.Basis.mk_apply]

include hE hF hK in
/-- **The PBW basis** of the proofs is the official PBW basis. -/
theorem map_smallPbwBasis [IsSmallRoot ζ ℓ] (h : (ζ : k) ^ (2 * ℓ) = 1) (a c : Fin ℓ)
    (b : ZMod ℓ) : (smallPbwBasis ζ ℓ).map e.toLinearEquiv (a, b, c) =
      SmallSlTwoPBW.basis ζ ℓ h (a, ⟨b.val, b.val_lt⟩, c) := by
  rw [Module.Basis.map_apply, smallPbwBasis_eq]
  exact map_smallPbw hE hF hK h a c b

include hK in
/-- **The weight idempotents** of the proofs are the official ones, for every `ℓ`-th root of unity
`ζ`: the idempotent with index `j` belongs to the weight `-2j`. -/
theorem map_weightIdem (h : (ζ : k) ^ ℓ = 1) (j : ℤ) :
    e (weightIdem ζ ((-2 * j : ℤ) : ZMod ℓ)) = SmallSlTwo.weightIdempotent ζ ℓ j := by
  rw [weightIdem, map_smul, map_sum, SmallSlTwo.weightIdempotent]
  congr 1
  refine (Finset.sum_nbij (fun i : ℕ => (i : ZMod ℓ)) (fun _ _ => Finset.mem_univ _)
    (fun i hi i' hi' h' => ?_) (fun b _ => ?_) fun i _ => ?_).symm
  · rw [Finset.mem_coe, Finset.mem_Icc] at hi hi'
    have h₁ := (ZMod.natCast_eq_natCast_iff i i' ℓ).1 h'
    have h₂ := Int.eq_zero_of_abs_lt_dvd h₁.dvd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · by_cases hb : b = 0
    · exact ⟨ℓ, by simp [Nat.one_le_iff_ne_zero, NeZero.ne], by simp [hb]⟩
    · refine ⟨b.val, ?_, ZMod.natCast_zmod_val b⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.one_le_iff_ne_zero.2 fun h' => hb ((ZMod.val_eq_zero b).1 h'), b.val_lt.le⟩
  · have h₁ : -((i : ZMod ℓ) * ((-2 * j : ℤ) : ZMod ℓ)) = ((2 * i * j : ℤ) : ZMod ℓ) := by
      push_cast
      ring
    rw [map_smul, map_pow, hK, h₁, TruncU.rootExp_intCast h, ZMod.val_natCast,
      ← pow_eq_pow_mod i (SmallSlTwo.K_pow ζ ℓ)]

/-- For odd `ℓ` every weight belongs to an official weight idempotent. -/
theorem exists_weight_eq (hℓ : Odd ℓ) (h : ZMod ℓ) : ∃ j : ℤ, ((-2 * j : ℤ) : ZMod ℓ) = h := by
  obtain ⟨m, hm⟩ := hℓ
  refine ⟨m * h.val, ?_⟩
  have h₁ : ((2 * m + 1 : ℕ) : ZMod ℓ) = 0 := hm ▸ ZMod.natCast_self ℓ
  push_cast at h₁ ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination (-h) * h₁

include hE hF hK in
/-- **The weight basis** of the proofs consists of the official weight monomials. -/
theorem map_weightBasis [IsSmallRoot ζ ℓ] (h : IsPrimitiveRoot (ζ : k) ℓ) (a c : Fin ℓ) (j : ℤ) :
    e (weightBasis h (a, ((-2 * j : ℤ) : ZMod ℓ), c)) = SmallSlTwo.weightMonomial ζ ℓ a j c := by
  rw [weightBasis, coe_basisOfTopLeSpanOfCardEqFinrank, weightFamily, weightMon, map_mul, map_mul,
    map_pow, map_pow, hE, hF, map_weightIdem hK h.pow_eq_one, SmallSlTwo.weightMonomial]

end Published2.Links.SmallBases

end
