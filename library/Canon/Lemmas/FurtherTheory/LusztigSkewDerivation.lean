/-
The reversal of words and the right skew derivation of Lusztig's free algebra.
-/
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.Algebra.Star.Free
import Mathlib.Tactic.NoncommRing

/-!
# Lusztig's `σ` and the commutator with `E_i`

The antiautomorphism `σ` of the free algebra `'f` that fixes the generators exchanges the two
skew derivations `_i r` and `r_i` and preserves Lusztig's form.  In the quantum group, the two
skew derivations give the commutator of `E_i` with a polynomial in the `F_j`.

## Main results

* `FurtherTheory.LusztigFree.star_derRight`: `σ ∘ r_i = _i r ∘ σ`.
* `FurtherTheory.LusztigFree.form_star`: `(σ x, y) = (x, σ y)`.
* `FurtherTheory.LusztigFree.E_mul_lift_F_sub`: `E_i P - P E_i` is
  `(r_i (P) K_i - K_i⁻¹ _i r (P)) / (q_i - q_i⁻¹)`.
-/

open FreeAlgebra

namespace FurtherTheory

namespace LusztigFree

open QuantumGroup

open QuantumGroup.LusztigFree (word word_nil word_cons der derRight twist form)

variable {I : Type*} (C : CartanDatum I)

/-- The reversal of words is `ℚ(q)`-linear. -/
theorem star_smul_free (a : RatFunc ℚ) (x : FreeAlgebra (RatFunc ℚ) I) :
    star (a • x) = a • star x := by
  rw [Algebra.smul_def, star_mul, FreeAlgebra.star_algebraMap, ← Algebra.commutes, Algebra.smul_def]

/-- The reversal of words commutes with the twists `τ_i`. -/
theorem star_twist (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    star (twist C i x) = twist C i (star x) := by
  induction x using QuantumGroup.LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      rw [word_cons, map_mul, star_mul, star_mul, map_mul, ih, QuantumGroup.LusztigFree.twist_ι,
        star_smul_free, star_ι, QuantumGroup.LusztigFree.twist_ι]
  | hadd a b ha hb => simp only [map_add, star_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, star_smul_free, ha]

/-- The reversal of words exchanges the two skew derivations: `σ (r_i x) = _i r (σ x)`. -/
theorem star_derRight (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    star (derRight C i x) = der C i (star x) := by
  classical
  induction x using QuantumGroup.LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      have hj : der C i (ι (RatFunc ℚ) j) = if j = i then 1 else 0 := by
        have h := QuantumGroup.LusztigFree.der_ι_mul C i j 1
        rw [mul_one, QuantumGroup.LusztigFree.der_one, mul_zero, smul_zero, add_zero] at h
        exact h
      rw [word_cons, QuantumGroup.LusztigFree.derRight_ι_mul, star_add, star_mul, star_ι, ih,
        star_mul, star_ι, QuantumGroup.LusztigFree.der_mul, hj, add_comm]
      split_ifs with h
      · rw [mul_one, star_twist]
      · rw [mul_zero, star_zero]
  | hadd a b ha hb => simp only [map_add, star_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, star_smul_free, ha]

/-- The reversal of words is self-adjoint for Lusztig's form: `(σ x, y) = (x, σ y)`. -/
theorem form_star (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (star x) y = form C x (star y) := by
  induction x using QuantumGroup.LusztigFree.induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil =>
      rw [word_nil, star_one, QuantumGroup.LusztigFree.form_one,
        QuantumGroup.LusztigFree.form_one]
      induction y using QuantumGroup.LusztigFree.induction_word with
      | hw u =>
        induction u with
        | nil => simp [word_nil]
        | cons j u ih => simp [word_cons, star_mul, star_ι, algebraMapInv]
      | hadd a b ha hb => simp only [star_add, map_add, ha, hb]
      | hsmul c a ha => simp only [star_smul_free, map_smul, ha]
    | cons j w ih =>
      rw [word_cons, star_mul, star_ι, QuantumGroup.LusztigFree.form_mul_ι, ih, star_derRight,
        ← QuantumGroup.LusztigFree.form_ι_mul]
  | hadd a b ha hb => simp only [star_add, map_add, LinearMap.add_apply, ha, hb]
  | hsmul c a ha => simp only [star_smul_free, map_smul, LinearMap.smul_apply, ha]

section Commutator

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- In the quantum group over `ℚ(q)`, for a noncommutative polynomial `P` in the `F_j`,
`E_i P - P E_i = (r_i (P) K_i - K_i⁻¹ _i r (P)) / (q_i - q_i⁻¹)`. -/
theorem E_mul_lift_F_sub (i : I) (P : FreeAlgebra (RatFunc ℚ) I) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i *
          lift (RatFunc ℚ)
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P -
        lift (RatFunc ℚ)
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P *
          Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (lift (RatFunc ℚ)
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (derRight C i P) *
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (R.root i) -
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (-R.root i) *
            lift (RatFunc ℚ)
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (der C i P)) := by
  classical
  set q : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero with hq
  set φ := lift (RatFunc ℚ) (Uq.F (RatFunc ℚ) q R) with hφ
  have hι : ∀ j, φ (ι (RatFunc ℚ) j) = Uq.F (RatFunc ℚ) q R j := fun j => lift_ι_apply _ j
  -- the torus element `K_i` moves through a polynomial in the `F_j` by the twist `τ_i`
  have hK : ∀ (j : I) (μ : Λ), Uq.K (RatFunc ℚ) q R μ * Uq.F (RatFunc ℚ) q R j =
      (RatFunc.X : RatFunc ℚ) ^ (-R.pairing j μ) •
        (Uq.F (RatFunc ℚ) q R j * Uq.K (RatFunc ℚ) q R μ) := fun j μ => by
    rw [Uq.K_mul_F, hq, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hp : ∀ j, R.pairing j (R.root i) = C.pairing i j := fun j => by
    rw [R.pairing_root]
    rfl
  have hKφ : ∀ w : List I, Uq.K (RatFunc ℚ) q R (R.root i) * φ (word w) =
      φ (twist C i (word w)) * Uq.K (RatFunc ℚ) q R (R.root i) := by
    intro w
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      rw [word_cons, map_mul, map_mul, map_mul, QuantumGroup.LusztigFree.twist_ι, map_smul, hι,
        ← mul_assoc, hK, hp, smul_mul_assoc, mul_assoc, ih, smul_mul_assoc, smul_mul_assoc,
        mul_assoc]
  induction P using QuantumGroup.LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons j w ih =>
      have hE : Uq.E (RatFunc ℚ) q R i * Uq.F (RatFunc ℚ) q R j -
            Uq.F (RatFunc ℚ) q R j * Uq.E (RatFunc ℚ) q R i =
          if j = i then ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
              (Uq.K (RatFunc ℚ) q R (R.root i) - Uq.K (RatFunc ℚ) q R (-R.root i))
          else 0 := by
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl, Uq.E_mul_F_sub, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
            Units.val_pow_eq_pow_val, hq, Units.val_mk0]
        · rw [if_neg hj, Uq.E_mul_F_comm (Ne.symm hj), sub_self]
      have hsplit : ∀ a f l : Uq (RatFunc ℚ) q R,
          a * (f * l) - f * l * a = (a * f - f * a) * l + f * (a * l - l * a) := fun a f l => by
        noncomm_ring
      have hFK : Uq.F (RatFunc ℚ) q R j * Uq.K (RatFunc ℚ) q R (-R.root i) =
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) •
            (Uq.K (RatFunc ℚ) q R (-R.root i) * Uq.F (RatFunc ℚ) q R j) := by
        rw [hK, map_neg, hp, neg_neg, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel,
          zpow_zero, one_smul]
      rw [word_cons, map_mul, hι, hsplit, ih, hE, QuantumGroup.LusztigFree.derRight_ι_mul,
        QuantumGroup.LusztigFree.der_ι_mul, map_add, map_add, map_smul, map_mul, map_mul, hι,
        mul_smul_comm, mul_sub, ← mul_assoc, ← mul_assoc, hFK]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_pos rfl, if_pos rfl, smul_mul_assoc, sub_mul, hKφ]
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_sub, smul_add, mul_assoc]
        abel
      · rw [if_neg hj, if_neg hj, if_neg hj, zero_mul, zero_add, map_zero, zero_add, zero_add]
        simp only [smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
  | hadd x y hx hy =>
    rw [map_add, mul_add, add_mul, add_sub_add_comm, hx, hy, ← smul_add]
    congr 1
    simp only [map_add, mul_add, add_mul]
    abel
  | hsmul a x hx =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, hx, smul_comm]
    congr 1
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

end Commutator

end LusztigFree

end FurtherTheory
