/-
Alternating sums of monodromy characters and the numerator of the S-matrix.
-/
import Canon.Lemmas.Links.Proofs.QuantumGroup.FiniteWeylGroup
import Canon.Lemmas.Links.Proofs.QuantumGroup.WeightDenominator
import Canon.Lemmas.Links.Proofs.QuantumGroup.WeylCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.AlternatingCharacter
import Canon.Published.QuantumGroup.SMatrixNumerator
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Alternating sums of monodromy characters

The alternating sums over the Weyl group that form the `S`-matrix of a quantum group are defined
twice, as `Canon.CartanDatum.alternatingCharacter` and as
`Published.QuantumGroup.sMatrixNumerator`.  Both need a root of the parameter `q`: the first an
`L`-th root, `L` the denominator of the invariant form on the weights, the second a `D`-th root, `D`
the determinant of the Cartan matrix.  In finite type `L` divides `D`, and the `(D / L)`-th power
turns a root of the second kind into one of the first.

## Main results

* `Published.Links.AlternatingCharacter.weightDenominator_dvd_index`: `L` divides `D`.
* `Published.Links.AlternatingCharacter.alternatingCharacter_eq_sMatrixNumerator`: the two sums
  agree, for every Cartan datum.
* `Published.Links.AlternatingCharacter.exists_alternatingCharacter_eq`: over an algebraically
  closed field every value of the first sum is a value of the second.
-/

namespace Published.Links.AlternatingCharacter

open _root_.QuantumGroup

/-- The least denominator of the invariant form divides every other. -/
theorem weightDenominator_dvd {I : Type*} [Fintype I] (D : Canon.CartanDatum I) {n : ℕ}
    (h : ∀ x y : I → ℤ, ∃ m : ℤ, (n : ℚ) * D.weightForm x y = m) : D.weightDenominator ∣ n := by
  have hL := Nat.sInf_mem (Canon.CartanDatum.exists_mul_weightForm_eq D)
  refine Nat.dvd_of_mod_eq_zero (by_contra fun hne => ?_)
  refine Nat.notMem_of_lt_sInf (Nat.mod_lt n hL.1) ⟨Nat.pos_of_ne_zero hne, fun x y => ?_⟩
  obtain ⟨m, hm⟩ := h x y
  obtain ⟨k, hk : (D.weightDenominator : ℚ) * D.weightForm x y = k⟩ := hL.2 x y
  refine ⟨m - (n / D.weightDenominator : ℕ) * k, ?_⟩
  have e : ((n % D.weightDenominator : ℕ) : ℚ) =
      n - D.weightDenominator * (n / D.weightDenominator : ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div n D.weightDenominator
  show ((n % D.weightDenominator : ℕ) : ℚ) * _ = _
  rw [e, sub_mul, hm, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hk]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The greatest common divisor of the symmetrizers divides the scaled form. -/
theorem symmetriserGcd_dvd_scaledWeightForm (x y : I → ℤ) :
    (C.toOther.symmetriserGcd : ℤ) ∣ C.scaledWeightForm x y := by
  rw [CartanDatum.scaledWeightForm_eq_sum]
  refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_
  have h : (C.toOther.symmetriserGcd : ℤ) ∣ C.d i :=
    Int.natCast_dvd_natCast.2 (C.toOther.symmetriserGcd_dvd i)
  exact ((h.mul_right _).mul_left _).mul_right _

variable {C}

/-- The two invariant forms on the weights, up to their scales. -/
theorem index_mul_symmetriserGcd_mul_weightForm (hC : C.IsFiniteType) (x y : I → ℤ) :
    (C.index : ℚ) * (C.toOther.symmetriserGcd * C.toOther.weightForm x y) =
      C.scaledWeightForm x y := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Canon.CartanDatum.weightForm, CartanDatum.scaledWeightForm, dotProduct]
  have h1 : (C.index : ℚ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC).ne'
  have h2 : ((⨅ i, C.d i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 C.iInf_d_pos.ne'
  rw [WeightDenominator.symmetriserGcd_mul_weightForm, CartanDatum.weightForm]
  field_simp

/-- In finite type the denominator `Canon.CartanDatum.weightDenominator` of the invariant form
divides the determinant `QuantumGroup.CartanDatum.index` of the Cartan matrix. -/
theorem weightDenominator_dvd_index (hC : C.IsFiniteType) :
    (C.toOther.weightDenominator : ℤ) ∣ C.index := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (C.index_pos hC).le
  rw [hn, Int.natCast_dvd_natCast]
  refine weightDenominator_dvd _ fun x y => ?_
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨0, by simp [Canon.CartanDatum.weightForm, dotProduct]⟩
  obtain ⟨m, hm⟩ := symmetriserGcd_dvd_scaledWeightForm C x y
  have hg : (C.toOther.symmetriserGcd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 C.toOther.symmetriserGcd_pos.ne'
  refine ⟨m, mul_left_cancel₀ hg ?_⟩
  have h := index_mul_symmetriserGcd_mul_weightForm hC x y
  rw [hm, hn] at h
  push_cast at h
  linarith

/-- The exponents of the two sums. -/
theorem index_div_mul_weightExponent (hC : C.IsFiniteType) (x y : I → ℤ) :
    C.index / C.toOther.weightDenominator *
        (C.toOther.symmetriserGcd * C.toOther.weightExponent x y) = C.scaledWeightForm x y := by
  obtain ⟨m, hm⟩ := weightDenominator_dvd_index hC
  have hL : (C.toOther.weightDenominator : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 Canon.CartanDatum.weightDenominator_pos.ne'
  have h := index_mul_symmetriserGcd_mul_weightForm hC x y
  rw [hm] at h ⊢
  rw [Int.mul_ediv_cancel_left _ hL]
  apply Int.cast_injective (α := ℚ)
  rw [← h]
  push_cast
  rw [Canon.CartanDatum.weightExponent_cast]
  ring

variable {k : Type*} [Field k]

variable (C) in
/-- **The alternating sums agree.**  For every Cartan datum, every unit `t` of a field and all
weights `x` and `y`, the sum `Published.QuantumGroup.sMatrixNumerator` with the root `t` is the sum
`Canon.CartanDatum.alternatingCharacter` with the root `t ^ (D / L)`, where `D` is the determinant
of the Cartan matrix and `L` the denominator of the invariant form. -/
theorem alternatingCharacter_eq_sMatrixNumerator (t : kˣ) (x y : I → ℤ) :
    C.toOther.alternatingCharacter (t ^ (C.index / C.toOther.weightDenominator)) x y =
      Published.QuantumGroup.sMatrixNumerator C t x y := by
  have hW := WeylCharacter.weylGroup_toOther C
  have hdet (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ((LinearEquiv.det w : ℤ) : k) ≠ 0 := by
    rcases Int.units_eq_one_or (LinearEquiv.det w) with h | h <;> simp [h]
  by_cases hC : C.IsFiniteType
  · rw [Canon.CartanDatum.alternatingCharacter, Published.QuantumGroup.sMatrixNumerator,
      ← finsum_comp_equiv (MulEquiv.subgroupCongr hW).toEquiv]
    refine finsum_congr fun w => congrArg _ ?_
    show (((t ^ (C.index / C.toOther.weightDenominator)) ^ (2 * ((C.toOther.symmetriserGcd : ℤ) *
      C.toOther.weightExponent x (w.1 y))) : kˣ) : k) =
        ((t ^ (2 * C.scaledWeightForm x (w.1 y)) : kˣ) : k)
    rw [← index_div_mul_weightExponent hC, ← zpow_mul, mul_left_comm]
  · -- for an infinite Weyl group both sums are zero
    have hinf : Infinite C.weylGroup := not_finite_iff_infinite.1 fun h =>
      hC (FiniteWeylGroup.isFiniteType_iff_finite_weylGroup.2 h)
    have hinf' : Infinite C.toOther.weightLattice.weylGroup := hW ▸ hinf
    rw [Canon.CartanDatum.alternatingCharacter, Published.QuantumGroup.sMatrixNumerator,
      finsum_of_infinite_support, finsum_of_infinite_support]
    · exact Set.infinite_univ.mono fun w _ => mul_ne_zero (hdet w) (Units.ne_zero _)
    · exact Set.infinite_univ.mono fun w _ => mul_ne_zero (hdet w) (Units.ne_zero _)

/-- Over an algebraically closed field every unit `s` is the `(D / L)`-th power of some `t`, so in
finite type each sum `Canon.CartanDatum.alternatingCharacter` is a sum
`Published.QuantumGroup.sMatrixNumerator`. -/
theorem exists_alternatingCharacter_eq [IsAlgClosed k] (hC : C.IsFiniteType) (s : kˣ) :
    ∃ t : kˣ, t ^ (C.index / C.toOther.weightDenominator) = s ∧ ∀ x y,
      C.toOther.alternatingCharacter s x y = Published.QuantumGroup.sMatrixNumerator C t x y := by
  obtain ⟨m, hm⟩ := weightDenominator_dvd_index hC
  have hL : 0 < (C.toOther.weightDenominator : ℤ) :=
    Int.natCast_pos.2 Canon.CartanDatum.weightDenominator_pos
  have hm0 : 0 < m := pos_of_mul_pos_right (hm ▸ C.index_pos hC) hL.le
  lift m to ℕ using hm0.le
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s : k) (Int.natCast_pos.1 hm0)
  have ht0 : t ≠ 0 := fun h => s.ne_zero (by rw [← ht, h, zero_pow (Int.natCast_pos.1 hm0).ne'])
  have hts : Units.mk0 t ht0 ^ (C.index / C.toOther.weightDenominator) = s := by
    rw [hm, Int.mul_ediv_cancel_left _ hL.ne', zpow_natCast]
    exact Units.ext ht
  exact ⟨Units.mk0 t ht0, hts, fun x y => by
    rw [← alternatingCharacter_eq_sMatrixNumerator, hts]⟩

end Published.Links.AlternatingCharacter
