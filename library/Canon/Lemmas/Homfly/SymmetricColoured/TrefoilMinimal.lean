/-
The recurrence of order two of the trefoil has least order.
-/
import Canon.Homfly.TwoVariableField
import Canon.Lemmas.Homfly.SymmetricColoured.RecursionAlgebra
import Canon.Lemmas.Homfly.SymmetricColoured.TorusTwoSum
import Canon.Lemmas.Homfly.SymmetricColoured.Unknot
import Canon.Lemmas.QuiverSeries.Fields
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.NormNum.NatSqrt

/-!
# The recurrence of the trefoil has least order

Two consecutive values of `Homfly.SymColour.trefoilSeq` do not both vanish, as the recurrence can be
solved backwards down to the value `1` at zero.  So an annihilator `b₀ + b₁ y` of the sequence
gives the identity `a C₀ b₁ b₁' - C₁ b₀ b₁' + a C₂ b₀ b₀' = 0` with `b' (x) = b (v ^ 2 x)`.  For a
primitive annihilator over `ℚ[a, q, x]` it becomes at `q = 1` a quadratic equation for `- b₀ / b₁`
whose discriminant is not a square, as it is not one at `(a, x) = (2, 2)`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isRecursion_trefoilOp`: the recurrence as an operator;
* `Homfly.SymColour.trefoil_first_order`: no nonzero operator of order one kills the sequence.
-/

noncomputable section

open Polynomial QHolonomic

namespace Homfly.SymColour

section Operator

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The operator of order two of the trefoil. -/
def trefoilOp (a q : R) : R[X][X] :=
  C (C a * trefoilC₀ (C a) (C q) X) + C (trefoilC₁ (C a) (C q) X) * X +
    C (C a * trefoilC₂ (C a) (C q) X) * X ^ 2

/-- The operator under a ring homomorphism. -/
theorem map_trefoilOp (φ : R →+* S) (a q : R) :
    (trefoilOp a q).map (mapRingHom φ) = trefoilOp (φ a) (φ q) := by
  simp [trefoilOp, trefoilC₀, trefoilC₁, trefoilC₂]

/-- The values of an operator of order two. -/
theorem opValue_quadratic (q : R) (f : ℕ → R) (n : ℕ) (c₀ c₁ c₂ : R[X]) :
    opValue q f n (C c₀ + C c₁ * X + C c₂ * X ^ 2) =
      c₀.eval (q ^ n) * f n + c₁.eval (q ^ n) * f (n + 1) + c₂.eval (q ^ n) * f (n + 2) := by
  rw [opValue, sum_over_range' _ (fun i => by simp) 3 (Nat.lt_succ_of_le (by compute_degree)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_C, coeff_X]

/-- The values of an operator of order one. -/
theorem opValue_linear (q : R) (f : ℕ → R) (n : ℕ) (c₀ c₁ : R[X]) :
    opValue q f n (C c₀ + C c₁ * X) =
      c₀.eval (q ^ n) * f n + c₁.eval (q ^ n) * f (n + 1) := by
  simpa using opValue_quadratic q f n c₀ c₁ 0

/-- The coefficients of the operator at a point. -/
theorem eval_trefoilC (a q x : R) :
    (trefoilC₀ (C a) (C q) X).eval x = trefoilC₀ a q x ∧
      (trefoilC₁ (C a) (C q) X).eval x = trefoilC₁ a q x ∧
        (trefoilC₂ (C a) (C q) X).eval x = trefoilC₂ a q x := by
  simp [trefoilC₀, trefoilC₁, trefoilC₂]

end Operator

variable {K : Type*} [Field K] {a v : Kˣ}

/-- **The recurrence as an operator.** -/
theorem isRecursion_trefoilOp (h2 : (2 : K) ≠ 0) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) :
    IsRecursion ((v : K) ^ 2) (trefoilSeq a v) (trefoilOp (a : K) v) := by
  refine isRecursion_iff.2 fun n => ?_
  rw [trefoilOp, opValue_quadratic, ← pow_mul, eval_mul, eval_mul, eval_C,
    (eval_trefoilC (a : K) v _).1, (eval_trefoilC (a : K) v _).2.1,
    (eval_trefoilC (a : K) v _).2.2]
  exact trefoilSeq_recurrence h2 hv n

/-- The value at zero. -/
theorem trefoilSeq_zero (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (hS : shiftBrc a v (-1) ≠ 0) :
    trefoilSeq a v 0 = 1 := by
  have hb : brc v 1 ≠ 0 := by
    simpa using brc_ne_zero v hv one_ne_zero (n := 1) one_ne_zero
  rw [trefoilSeq, torusMoment, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_singleton, torusFactor_eq_prod a hv, Finset.prod_range_zero,
    Finset.prod_range_one, Nat.cast_zero, zero_sub, zero_add]
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hS]
  simp only [brc, Units.val_zpow_eq_zpow_val, zpow_one, Units.val_mul, Nat.cast_one] at hb ⊢
  have := v.ne_zero
  simp [zpow_ofNat] at hb ⊢
  have h' : -1 + (v : K) ^ 2 ≠ 0 := fun h => hb (by field_simp; linear_combination h)
  field_simp
  ring_nf
  rw [← sub_one_mul, sub_eq_neg_add, mul_inv_cancel₀ h']

/-- The constant coefficient does not vanish at the powers of `v`. -/
theorem trefoilC₀_ne_zero (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (n : ℕ) :
    trefoilC₀ (a : K) v ((v : K) ^ (2 * n)) ≠ 0 := by
  refine mul_ne_zero (fun h0 => h 2 (2 * n) (Or.inl two_ne_zero) (Units.ext ?_))
    (fun h0 => h 2 (6 + 4 * n) (Or.inl two_ne_zero) (Units.ext ?_))
  · rw [show (2 : ℤ) * n = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_ofNat]
    simpa [sub_eq_zero] using h0
  · rw [show (6 : ℤ) + 4 * n = ((6 + 4 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      zpow_ofNat]
    simp only [sub_eq_zero, ← pow_mul] at h0
    simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using h0

/-- **Two consecutive values do not both vanish.** -/
theorem trefoilSeq_ne_zero_or (h2 : (2 : K) ≠ 0)
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) (n : ℕ) :
    trefoilSeq a v n ≠ 0 ∨ trefoilSeq a v (n + 1) ≠ 0 := by
  induction n with
  | zero =>
    exact Or.inl (by
      simp [trefoilSeq_zero (zpow_ne_one_of_independent h) (shiftBrc_ne_zero h (-1))])
  | succ n ih =>
    by_contra hc
    push Not at hc
    have h1 := trefoilSeq_recurrence (a := a) h2 (zpow_ne_one_of_independent h) n
    rw [hc.1, hc.2, mul_zero, mul_zero, add_zero, add_zero] at h1
    exact ih.elim (fun h3 => h3 ((mul_eq_zero.1 h1).resolve_left
      (mul_ne_zero a.ne_zero (trefoilC₀_ne_zero h n)))) fun h3 => h3 hc.1

/-- The expression that vanishes on an annihilator of order one, `q` being the shift of `x`. -/
def firstOrderForm {R : Type*} [CommRing R] (a q : R) (b₀ b₁ : R[X]) : R[X] :=
  C a * trefoilC₀ (C a) (C q) X * b₁ * b₁.comp (C (q ^ 2) * X) -
    trefoilC₁ (C a) (C q) X * b₀ * b₁.comp (C (q ^ 2) * X) +
      C a * trefoilC₂ (C a) (C q) X * b₀ * b₀.comp (C (q ^ 2) * X)

/-- **An annihilator of order one makes the form vanish.** -/
theorem firstOrderForm_eq_zero (h2 : (2 : K) ≠ 0)
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * v ^ j ≠ 1) {b₀ b₁ : K[X]}
    (hb : IsRecursion ((v : K) ^ 2) (trefoilSeq a v) (C b₀ + C b₁ * X)) :
    firstOrderForm (a : K) v b₀ b₁ = 0 := by
  have hv := zpow_ne_one_of_independent h
  have hb' : ∀ n, b₀.eval ((v : K) ^ (2 * n)) * trefoilSeq a v n +
      b₁.eval ((v : K) ^ (2 * n)) * trefoilSeq a v (n + 1) = 0 := fun n => by
    have h1 := isRecursion_iff.1 hb n
    rwa [opValue_linear, ← pow_mul] at h1
  set F := firstOrderForm (a : K) v b₀ b₁ with hF
  have hkey : ∀ n, F.eval ((v : K) ^ (2 * n)) * trefoilSeq a v n = 0 := by
    intro n
    have e : (v : K) ^ 2 * (v : K) ^ (2 * n) = (v : K) ^ (2 * (n + 1)) := by
      rw [← pow_add]
      ring_nf
    have h0 := hb' n
    have h1 := hb' (n + 1)
    have hr := trefoilSeq_recurrence (a := a) h2 hv n
    simp only [hF, firstOrderForm, eval_add, eval_sub, eval_mul, eval_C, eval_comp, eval_X, e,
      (eval_trefoilC (a : K) v _).1, (eval_trefoilC (a : K) v _).2.1,
      (eval_trefoilC (a : K) v _).2.2]
    linear_combination (b₁.eval ((v : K) ^ (2 * n)) * b₁.eval ((v : K) ^ (2 * (n + 1)))) * hr +
      ((a : K) * trefoilC₂ (a : K) v ((v : K) ^ (2 * n)) * b₀.eval ((v : K) ^ (2 * (n + 1))) -
        trefoilC₁ (a : K) v ((v : K) ^ (2 * n)) * b₁.eval ((v : K) ^ (2 * (n + 1)))) * h0 -
      ((a : K) * trefoilC₂ (a : K) v ((v : K) ^ (2 * n)) * b₁.eval ((v : K) ^ (2 * n))) * h1
  have hmul : F * F.comp (C ((v : K) ^ 2) * X) = 0 := by
    refine eq_zero_of_eval_qsq hv fun n => ?_
    have e : (v : K) ^ 2 * (v : K) ^ (2 * n) = (v : K) ^ (2 * (n + 1)) := by
      rw [← pow_add]
      ring_nf
    simp only [eval_mul, eval_comp, eval_C, eval_X, e]
    rcases trefoilSeq_ne_zero_or h2 h n with h1 | h1
    · rw [(mul_eq_zero.1 (hkey n)).resolve_right h1, zero_mul]
    · rw [(mul_eq_zero.1 (hkey (n + 1))).resolve_right h1, mul_zero]
  rcases mul_eq_zero.1 hmul with h1 | h1
  · exact h1
  · exact comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 v.ne_zero))
      |>.1 h1

/-- The form under a ring homomorphism. -/
theorem map_firstOrderForm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a q : R)
    (b₀ b₁ : R[X]) :
    (firstOrderForm a q b₀ b₁).map φ = firstOrderForm (φ a) (φ q) (b₀.map φ) (b₁.map φ) := by
  simp [firstOrderForm, trefoilC₀, trefoilC₁, trefoilC₂, Polynomial.map_comp]

/-- The form is bilinear in a common factor. -/
theorem firstOrderForm_mul {R : Type*} [CommRing R] (a q : R) (c b₀ b₁ : R[X]) :
    firstOrderForm a q (c * b₀) (c * b₁) =
      c * c.comp (C (q ^ 2) * X) * firstOrderForm a q b₀ b₁ := by
  simp only [firstOrderForm, mul_comp]
  ring

/-- **At `q = 1` the form has no zero**, its discriminant not being a square. -/
theorem firstOrderForm_one_ne_zero {b₀ b₁ : (MvPolynomial (Fin 2) ℚ)[X]}
    (hb : b₀ ≠ 0 ∨ b₁ ≠ 0) :
    firstOrderForm (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 1 b₀ b₁ ≠ 0 := by
  intro hF
  set α : (MvPolynomial (Fin 2) ℚ)[X] := C (MvPolynomial.X 0) with hα
  simp only [firstOrderForm, one_pow, map_one, one_mul, comp_X, ← hα] at hF
  set C₀ := trefoilC₀ α 1 X with hC₀
  set C₁ := trefoilC₁ α 1 X with hC₁
  set C₂ := trefoilC₂ α 1 X with hC₂
  let ev : (MvPolynomial (Fin 2) ℚ)[X] →+* ℚ :=
    (evalRingHom 2).comp (mapRingHom (MvPolynomial.eval fun _ => (2 : ℚ)))
  have eα : ev α = 2 := by simp [ev, hα]
  have eX : ev X = 2 := by simp [ev]
  have e₀ : ev C₀ = 105 := by
    rw [hC₀, map_trefoilC₀, eα, eX, map_one, trefoilC₀]
    norm_num
  have e₁ : ev C₁ = 3255 := by
    rw [hC₁, map_trefoilC₁, eα, eX, map_one, trefoilC₁]
    norm_num
  have e₂ : ev C₂ = -1920 := by
    rw [hC₂, map_trefoilC₂, eα, eX, map_one, trefoilC₂]
    norm_num
  have hαC₂ : α * C₂ ≠ 0 := fun h0 => by
    have := congrArg ev h0
    rw [map_mul, eα, e₂, map_zero] at this
    norm_num at this
  have hb₁ : b₁ ≠ 0 := by
    rintro rfl
    simp only [mul_zero, sub_zero, zero_add] at hF
    rw [mul_assoc] at hF
    have h0 := (mul_eq_zero.1 hF).resolve_left hαC₂
    exact hb.elim (fun h1 => h1 (mul_self_eq_zero.1 h0)) fun h1 => h1 rfl
  set z := 2 * α * C₂ * b₀ - C₁ * b₁ with hz
  have hsq : z ^ 2 = (C₁ ^ 2 - 4 * α ^ 2 * C₀ * C₂) * b₁ ^ 2 := by
    rw [hz]
    linear_combination (4 * α * C₂) * hF
  obtain ⟨s, hs⟩ : b₁ ∣ z :=
    (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro_left _ hsq.symm)
  have hs2 : s ^ 2 = C₁ ^ 2 - 4 * α ^ 2 * C₀ * C₂ := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hb₁) ?_
    rw [← hsq, hs]
    ring
  have h3 : IsSquare (13820625 : ℚ) := by
    refine ⟨ev s, ?_⟩
    rw [← sq, ← map_pow, hs2, map_sub, map_pow, map_mul, map_mul, map_mul, map_pow, map_ofNat,
      eα, e₀, e₁, e₂]
    norm_num
  rw [show (13820625 : ℚ) = ((13820625 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at h3
  obtain ⟨r, hr⟩ := h3
  rcases le_or_gt r 3717 with h4 | h4 <;> nlinarith

/-- The units `a` and `q` of `ℚ(a, q)` are independent. -/
theorem independent_AQField :
    ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → AQField.a ^ i * AQField.q ^ j ≠ 1 := by
  intro i j hij h
  have h1 := congrArg (fun u : AQFieldˣ => (u : AQField)) h
  have h2 := QuiverSeries.linearIndependent_monomial.injective (a₁ := (i, j)) (a₂ := (0, 0))
    (by simpa using h1)
  simp only [Prod.mk.injEq] at h2
  omega

/-- **No nonzero operator of order one kills the sequence of the trefoil.** -/
theorem trefoil_first_order {β : AQField[X][X]} (hdeg : β.natDegree ≤ 1)
    (hrec : IsRecursion ((AQField.q : AQField) ^ 2) (trefoilSeq AQField.a AQField.q) β) :
    β = 0 := by
  by_contra hne
  obtain ⟨c, γ, hc, hγ, rfl⟩ :=
    exists_isPrimitive (R := MvPolynomial (Fin 2) ℚ) (F := AQField) hne
  have hdeg' : γ.natDegree ≤ 1 := by
    rwa [natDegree_C_mul hc, opMap, coe_mapRingHom,
      natDegree_map_eq_of_injective
        (map_injective _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField))] at hdeg
  have hγe : γ = C (γ.coeff 0) + C (γ.coeff 1) * X := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg', add_comm]
  set g₀ := γ.coeff 0
  set g₁ := γ.coeff 1
  set ι := algebraMap (MvPolynomial (Fin 2) ℚ) AQField with hι
  have h1 : C c * opMap (MvPolynomial (Fin 2) ℚ) AQField γ =
      C (c * g₀.map ι) + C (c * g₁.map ι) * X := by
    rw [hγe]
    simp [opMap, mul_add, mul_assoc, hι]
  rw [h1] at hrec
  have h2 := firstOrderForm_eq_zero (by norm_num) independent_AQField hrec
  have ea : (AQField.a : AQField) = ι (MvPolynomial.X 0) := rfl
  have eq' : (AQField.q : AQField) = ι (MvPolynomial.X 1) := rfl
  rw [firstOrderForm_mul, ea, eq', ← map_firstOrderForm, mul_eq_zero, mul_eq_zero] at h2
  have hcomp : c.comp (C (ι (MvPolynomial.X 1) ^ 2) * X) ≠ 0 := by
    rw [Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero 2 (by rw [← eq']; exact Units.ne_zero _)))]
    exact hc
  have h3 : firstOrderForm (MvPolynomial.X 0) (MvPolynomial.X 1) g₀ g₁ = 0 :=
    (Polynomial.map_eq_zero_iff (IsFractionRing.injective _ _)).1
      (h2.resolve_left (not_or.2 ⟨hc, hcomp⟩))
  set ψ := (MvPolynomial.aeval (R := ℚ)
    ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), 1]).toRingHom with hψ
  have h4 := congrArg (Polynomial.map ψ) h3
  rw [map_firstOrderForm, Polynomial.map_zero] at h4
  refine firstOrderForm_one_ne_zero (b₀ := g₀.map ψ) (b₁ := g₁.map ψ) ?_
    (by simpa [hψ] using h4)
  by_contra h5
  push Not at h5
  refine map_aeval_one_ne_zero hγ ?_
  rw [← hψ, hγe]
  simp [h5.1, h5.2]

end Homfly.SymColour

end
