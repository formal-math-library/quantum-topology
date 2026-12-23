/-
The twist of a highest weight at a level.
-/
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure

/-!
# The twist of a highest weight at a level

The official twist scalar of the simple module of highest weight `λ` is `s ^ (D (λ, λ + 2ρ))`, where
`s ^ D = v` and `D` is the determinant of the Cartan matrix.  `Canon.CartanDatum.levelTwist ℓ λ` is
the number `exp (πi (λ, λ + 2ρ) / ℓ)`, for the form whose symmetrisers have greatest common divisor
one.  It is the official twist scalar at `s = exp (πi / (ℓ D))`.

## Main results

* `Published2.Links.LevelTwist.levelTwist_eq`: for all Cartan data of finite type.
* `Published2.Links.LevelTwist.levelTwist_eq_of_isSimple`: for simple Lie algebras.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Published2.Links.LevelTwist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The numerator of the official form on weights, for all Cartan data of finite type. -/
theorem scaledWeightForm_eq (hC : C.IsFiniteType) (x y : I → ℤ) :
    (C.scaledWeightForm x y : ℚ) =
      C.index * C.toOther.symmetriserGcd * C.toOther.weightForm x y := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [scaledWeightForm, Canon.CartanDatum.symmetriserGcd]
  have hm : ((⨅ i, C.d i : ℕ) : ℚ) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := C.d)
    rw [← hi]
    exact_mod_cast (C.d_pos i).ne'
  have hD : (C.index : ℚ) ≠ 0 := by exact_mod_cast (C.index_pos hC).ne'
  rw [mul_assoc, ← SharedLemmasB.iInf_mul_weightForm C hC, weightForm]
  field_simp

/-- For a Cartan datum of finite type whose symmetrisers have the greatest common divisor `g`, the
twist `Canon.CartanDatum.levelTwist ℓ n` is the official twist scalar at
`s = exp (πi / (ℓ D g))`, for every `ℓ` and every dominant weight `n`. -/
theorem levelTwist_eq (hC : C.IsFiniteType) (ℓ : ℕ) (n : I → ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (ℓ * (C.index * C.toOther.symmetriserGcd)))) :
    C.toOther.levelTwist ℓ n = C.twistScalar s fun i => (n i : ℤ) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Canon.CartanDatum.levelTwist, twistScalar, scaledWeightForm, Canon.CartanDatum.weightForm]
  have hg : (C.index * C.toOther.symmetriserGcd : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (C.index_pos hC).ne')
      (by exact_mod_cast C.toOther.symmetriserGcd_pos.ne')
  rw [Canon.CartanDatum.levelTwist, twistScalar, Units.val_zpow_eq_zpow_val, hs,
    ← Complex.exp_int_mul]
  have h := congrArg (fun q : ℚ => (q : ℂ)) (scaledWeightForm_eq hC (fun i => (n i : ℤ))
    ((fun i => (n i : ℤ)) + 2 • C.rho))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
  rw [h]
  congr 1
  have h2 : (2 : ℤ) • C.toOther.weylVector = 2 • C.rho := ofNat_zsmul C.rho 2
  rw [h2, Rat.cast_div, Rat.cast_natCast, ← mul_div_assoc, ← mul_div_assoc, mul_comm (ℓ : ℂ),
    mul_assoc (C.index * _ : ℂ), mul_div_mul_left _ _ hg, mul_comm]

/-- For the Cartan datum of a simple Lie algebra, the twist at the level `ℓ` is the official twist
scalar at `s = exp (πi / (ℓ D))`. -/
theorem levelTwist_eq_of_isSimple (hC : C.IsSimple) (ℓ : ℕ) (n : I → ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (ℓ * C.index))) :
    C.toOther.levelTwist ℓ n = C.twistScalar s fun i => (n i : ℤ) := by
  obtain ⟨i, hi⟩ := hC.2.2
  refine levelTwist_eq hC.1 ℓ n ?_
  rw [hs, Canon.CartanDatum.symmetriserGcd_eq_one i hi, Nat.cast_one, mul_one]

end Published2.Links.LevelTwist
