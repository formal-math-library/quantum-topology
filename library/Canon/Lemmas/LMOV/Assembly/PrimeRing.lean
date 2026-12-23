/-
The Gauss valuation rings of `ℚ(a, q)` at the prime numbers.
-/
import Canon.Lemmas.LMOV.Assembly.PrimeFractions
import Canon.Lemmas.QuiverSeries.Fields
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The valuation ring at a prime number

For a prime `l` the quotients of integral polynomials in `a` and `q` whose denominators are not
zero modulo `l` form a ring; it contains the inverses of `a`, `q` and of the differences
`q ^ m - 1`, and the operation `a ↦ a ^ l`, `q ↦ q ^ l` is a lift of the power `l` modulo `l`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly MvPolynomial

/-- The integral polynomials in `a` and `q` in the field. -/
def intMap : MvPolynomial (Fin 2) ℤ →+* AQField :=
  (algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp (map (Int.castRingHom ℚ))

/-- The inclusion of the integral polynomials is injective. -/
theorem intMap_injective : Function.Injective intMap :=
  (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField).comp
    (map_injective _ Int.cast_injective)

/-- The inclusion sends the variables to `a` and `q`. -/
theorem intMap_X (i : Fin 2) : intMap (X i) = (AQField.var i : AQField) := by
  simp [intMap, AQField.var]

/-- A prime number is prime among the integral polynomials. -/
theorem prime_C_natCast {l : ℕ} (hl : l.Prime) :
    Prime (C (l : ℤ) : MvPolynomial (Fin 2) ℤ) :=
  (MvPolynomial.prime_C_iff _).2 (Nat.prime_iff_prime_int.1 hl)

variable (l : ℕ) [hl : Fact l.Prime]

/-- The quotients of integral polynomials with denominators not zero modulo `l`. -/
def primeRing : Subring AQField :=
  primeFractions intMap (prime_C_natCast hl.out)

/-- The integral polynomials belong to the ring. -/
theorem intMap_mem (b : MvPolynomial (Fin 2) ℤ) : intMap b ∈ primeRing l :=
  map_mem _ _ b

/-- The inverse of a polynomial that is not zero modulo `l`. -/
theorem inv_intMap_mem {b : MvPolynomial (Fin 2) ℤ}
    (hb : map (Int.castRingHom (ZMod l)) b ≠ 0) : (intMap b)⁻¹ ∈ primeRing l :=
  inv_map_mem _ intMap_injective (by rwa [C_dvd_iff_zmod])

/-- The integral powers of the variables belong to the ring. -/
theorem zpow_var_mem (i : Fin 2) (j : ℤ) :
    ((AQField.var i ^ j : AQFieldˣ) : AQField) ∈ primeRing l := by
  have h : (AQField.var i : AQField) ∈ primeRing l := intMap_X i ▸ intMap_mem l _
  have h' : (AQField.var i : AQField)⁻¹ ∈ primeRing l :=
    intMap_X i ▸ inv_intMap_mem l (by simp [X_ne_zero])
  rw [Units.val_zpow_eq_zpow_val]
  cases j with
  | ofNat n => simpa using pow_mem h n
  | negSucc n => simpa [← inv_pow] using pow_mem h' (n + 1)

/-- The inverses of the differences `q ^ m - 1` belong to the ring. -/
theorem inv_pow_sub_one_mem {m : ℕ} (hm : 0 < m) :
    ((AQField.q : AQField) ^ m - 1)⁻¹ ∈ primeRing l := by
  have h : intMap (X 1 ^ m - 1) = (AQField.q : AQField) ^ m - 1 := by
    rw [map_sub, map_pow, intMap_X, map_one]
    rfl
  rw [← h]
  refine inv_intMap_mem l fun h0 => ?_
  have := congrArg (eval₂Hom (RingHom.id (ZMod l)) fun _ => (0 : ZMod l)) h0
  simp [hm.ne'] at this

/-- The inverses of the integers prime to `l` belong to the ring. -/
theorem inv_natCast_mem {m : ℕ} (hm : ¬l ∣ m) : (m : AQField)⁻¹ ∈ primeRing l := by
  have h := inv_intMap_mem l (b := (m : MvPolynomial (Fin 2) ℤ)) fun h0 => hm ?_
  · simpa using h
  · rw [map_natCast, ← C_eq_coe_nat, C_eq_zero] at h0
    exact (ZMod.natCast_eq_zero_iff m l).1 h0

/-- The operations `a ↦ a ^ s`, `q ↦ q ^ s` on integral polynomials. -/
theorem adams_intMap {s : ℕ} (hs : s ≠ 0) (b : MvPolynomial (Fin 2) ℤ) :
    AQField.adams s (intMap b) = intMap (expand s b) := by
  refine DFunLike.congr_fun (ringHom_ext (f := (AQField.adams s).comp intMap)
    (g := intMap.comp (expand s : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] _).toRingHom) (fun r => by simp)
    fun i => ?_) b
  simp [intMap_X, QuiverSeries.adams_var hs]

/-- The ring is stable under the operations `a ↦ a ^ s`, `q ↦ q ^ s`. -/
theorem adams_mem {s : ℕ} (hs : s ≠ 0) {x : AQField} (hx : x ∈ primeRing l) :
    AQField.adams s x ∈ primeRing l := by
  obtain ⟨p, d, hd, hx⟩ := hx
  refine ⟨expand s p, expand s d, ?_, ?_⟩
  · rw [C_dvd_iff_zmod] at hd ⊢
    rw [map_expand]
    exact fun h => hd (expand_injective (Nat.pos_of_ne_zero hs) (by rw [h, map_zero]))
  · rw [← adams_intMap hs, ← adams_intMap hs, ← map_mul, hx]

/-- The operation at `l` is the power `l` modulo `l`. -/
theorem exists_adams_sub_pow {x : AQField} (hx : x ∈ primeRing l) :
    ∃ y ∈ primeRing l, AQField.adams l x - x ^ l = l * y := by
  obtain ⟨p, d, hd, hx⟩ := hx
  have key : ∀ b : MvPolynomial (Fin 2) ℤ, C (l : ℤ) ∣ expand l b - b ^ l := fun b => by
    rw [C_dvd_iff_zmod, map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  obtain ⟨c, hc⟩ : C (l : ℤ) ∣ expand l p * d ^ l - p ^ l * expand l d := by
    have h := ((key p).mul_right (d ^ l)).sub ((key d).mul_left (p ^ l))
    rwa [sub_mul, mul_sub, sub_sub_sub_cancel_right] at h
  have hd' : ¬C (l : ℤ) ∣ expand l d * d ^ l := fun h => by
    rcases (prime_C_natCast hl.out).dvd_or_dvd h with h | h
    · exact hd ((prime_C_natCast hl.out).dvd_of_dvd_pow (n := l) (by
        simpa using dvd_sub h (key d)))
    · exact hd ((prime_C_natCast hl.out).dvd_of_dvd_pow h)
  have hd0 : intMap (expand l d * d ^ l) ≠ 0 :=
    (map_ne_zero_iff _ intMap_injective).2 fun h => hd' (h ▸ dvd_zero _)
  refine ⟨intMap c * (intMap (expand l d * d ^ l))⁻¹,
    mul_mem (intMap_mem l c) (inv_map_mem _ intMap_injective hd'), ?_⟩
  have hl' : intMap (C (l : ℤ)) = (l : AQField) := by rw [map_natCast, map_natCast]
  rw [← mul_assoc, ← hl', ← map_mul, ← hc, eq_mul_inv_iff_mul_eq₀ hd0]
  simp only [map_sub, map_mul, map_pow, ← adams_intMap hl.out.ne_zero, ← hx]
  ring

end LMOV.Assembly
