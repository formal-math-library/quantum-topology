/-
The classes of the torus knots that wind once around the second axis.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.LatticeBasis
import Canon.Lemmas.FurtherTheory.EllipticHall.MacdonaldOperator
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm
import Canon.Lemmas.SymmetricFunction.PrincipalSpecialization

/-!
# The torus knots `(n, 1)`

In the coordinates of the power sums the operator of `(0, 1)` is Macdonald's operator, and that of
`(n, 1)` is an iterated commutator with the multiplication by `p₁`.  Applied to `1` it gives the
coefficient of `z^n` in `exp (∑ (1 - t^k) p_k z^k / k)`.

## Main definitions

* `FurtherTheory.shiftedOperator q t j`: the commutators of Macdonald's operator.

## Main results

* `FurtherTheory.principalSpecialization_apply_unknot`: the principal specialisation of the class.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall EllipticHall.HallAlgebra MvPolynomial SkeinStructure SkeinStructure.Macdonald
  SymmetricFunction

/-- The complete functions of the difference of two letters. -/
theorem completeOfPowerSum_pow_sub_pow {A : Type*} [CommRing A] [Algebra ℚ A] (a b : A) (n : ℕ) :
    completeOfPowerSum (fun j => a ^ j - b ^ j) (n + 1) = a ^ n * (a - b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hu : IsUnit ((n : A) + 1) := by
    have := (isUnit_iff_ne_zero.2 (Nat.cast_add_one_ne_zero (R := ℚ) n)).map (algebraMap ℚ A)
    simpa using this
  have h0 : completeOfPowerSum (fun j => a ^ j - b ^ j) 0 = 1 := by simp [completeOfPowerSum]
  have hs : ∀ i ∈ Finset.range n, (a ^ (i + 1) - b ^ (i + 1)) *
      completeOfPowerSum (fun j => a ^ j - b ^ j) (n - i) =
        a ^ n * (a - b) + b * (b ^ i * a ^ (n - 1 - i) * (b - a)) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    obtain ⟨k, rfl⟩ : ∃ k, n = i + k + 1 := ⟨n - i - 1, by omega⟩
    rw [show i + k + 1 - i = k + 1 by omega, ih k (by omega), show i + k + 1 - 1 - i = k by omega]
    ring
  refine (hu.mul_right_inj).1 ?_
  rw [succ_mul_completeOfPowerSum, Finset.sum_range_succ, Nat.sub_self, h0, mul_one,
    Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.mul_sum, ← Finset.sum_mul, geom_sum₂_mul, nsmul_eq_mul]
  ring

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The operator `f ↦ ∑ a_(k+j) [w^k] f(p_n + (q^n - 1) w^n)`, where `a_k` is the coefficient of
`z^k` in `exp (∑ (1 - t^(-n)) p_n z^n / n)`. -/
def shiftedOperator (q t : K) (j : ℕ) : MvPolynomial ℕ K →ₗ[K] MvPolynomial ℕ K :=
  (Polynomial.lsum fun k => LinearMap.mulLeft K (multiplier t (k + j))) ∘ₗ
    (translation q).toLinearMap

/-- The operator as a sum over a large enough range. -/
theorem shiftedOperator_eq_sum (q t : K) (j : ℕ) (f : MvPolynomial ℕ K) {M : ℕ}
    (hM : (translation q f).natDegree < M) :
    shiftedOperator q t j f =
      ∑ k ∈ Finset.range M, multiplier t (k + j) * (translation q f).coeff k :=
  Polynomial.sum_over_range' _ (fun _ => mul_zero _) M hM

/-- The commutator with the multiplication by `p₁`. -/
theorem shiftedOperator_mul_X (q t : K) (j : ℕ) (f : MvPolynomial ℕ K) :
    shiftedOperator q t j (X 0 * f) =
      X 0 * shiftedOperator q t j f + (q - 1) • shiftedOperator q t (j + 1) f := by
  set M := max (translation q f).natDegree (translation q (f * X 0)).natDegree + 1
  rw [mul_comm (X 0) f, shiftedOperator_eq_sum q t j (f * X 0) (M := M + 1) (by omega),
    shiftedOperator_eq_sum q t j f (M := M + 1) (by omega),
    shiftedOperator_eq_sum q t (j + 1) f (M := M) (by omega)]
  simp only [coeff_translation_mul_X, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_range_succ', if_neg (by omega), mul_zero, add_zero, smul_eq_C_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (by omega), zero_add, Nat.add_sub_cancel, pow_one, add_right_comm, add_assoc]
    ring

/-- The value on the constant function. -/
theorem shiftedOperator_one (q t : K) (j : ℕ) :
    shiftedOperator q t j 1 = multiplier t j := by
  rw [shiftedOperator_eq_sum q t j 1 (M := 1) (by simp)]
  simp

variable {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The operators of `(0, 1)` and `(0, -1)` are Macdonald's operators for `(q, t⁻¹)` and
`(q⁻¹, t)`. -/
theorem powerSumCoords_apply_vertical (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x y : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hy : 0 ≤ (y : ℤ × ℤ).1) (hx1 : (x : ℤ × ℤ) = (0, 1)) (hy1 : (y : ℤ × ℤ) = (0, -1))
    (f : MvPolynomial ℕ K) :
    ((1 - q) * (1 - t)) • powerSumCoords K (ρ (nonnegativeU q⁻¹ t x hx) f) =
        powerSumCoords K f - shiftedOperator q t⁻¹ 0 (powerSumCoords K f) ∧
      ((1 - q⁻¹) * (1 - t⁻¹)) • powerSumCoords K (ρ (nonnegativeU q⁻¹ t y hy) f) =
        shiftedOperator q⁻¹ t 0 (powerSumCoords K f) - powerSumCoords K f := by
  have hqt' := algebraicIndependent_inv_left hqt
  obtain ⟨B, hB⟩ := exists_macdonaldBasis hqt'
  induction (B.span_eq ▸ Submodule.mem_top : f ∈ Submodule.span K (Set.range B)) using
    Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, rfl⟩ := hf
    have hP := (hB μ _).2 rfl
    have hP' := isMacdonaldFunction_inv (inv_ne_zero (hqt.ne_zero 0)) (hqt.ne_zero 1) hP
    rw [inv_inv] at hP'
    have e := stableOperator_macdonald hqt' hP
    have e' := stableOperator_macdonald (algebraicIndependent_inv_right hqt) hP'
    rw [inv_inv] at e e'
    refine ⟨?_, ?_⟩
    · show _ = powerSumCoords K (B μ) - stableOperator q t⁻¹ (powerSumCoords K (B μ))
      rw [h.vertical 1 x hx hx1 μ _ hP, e, map_smul, smul_smul, sub_smul, one_smul, sub_sub_cancel]
      simp [verticalEigenvalue]
    · show _ = stableOperator q⁻¹ t (powerSumCoords K (B μ)) - powerSumCoords K (B μ)
      rw [h.vertical (-1) y hy hy1 μ _ hP, e', map_smul, smul_smul, sub_smul, one_smul,
        sub_sub_cancel_left, ← neg_smul, ← mul_neg]
      simp [verticalEigenvalue, mul_comm]
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [map_add, smul_add, hf.1, hf.2, hg.1, hg.2]
    exact ⟨by abel, by abel⟩
  | smul c f _ hf =>
    simp only [map_smul, smul_comm _ c, hf.1, hf.2, smul_sub, and_self]

/-- For algebraically independent parameters the first is not `1`. -/
theorem sub_one_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) : q - 1 ≠ 0 := fun e => by
  have := (eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 1) (b := 0)
    (by simpa using sub_eq_zero.1 e)).1
  omega

/-- The step from `(n, e)` to `(n + 1, e)`, where `e` is `1` or `-1`, is the commutator with the
multiplication by `p₁`. -/
theorem powerSumCoords_apply_succ (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {e : ℤ} (he : e = 1 ∨ e = -1) {n : ℤ}
    {x y : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hy : 0 ≤ (y : ℤ × ℤ).1) (hxn : (x : ℤ × ℤ) = (n, e))
    (hyn : (y : ℤ × ℤ) = (n + 1, e)) (f : MvPolynomial ℕ K) :
    (q - 1) • powerSumCoords K (ρ (nonnegativeU q⁻¹ t y hy) f) =
      (e : K) • (powerSumCoords K (ρ (nonnegativeU q⁻¹ t x hx) (powerSum K 1 * f)) -
        X 0 * powerSumCoords K (ρ (nonnegativeU q⁻¹ t x hx) f)) := by
  have h10 : ((1, 0) : ℤ × ℤ) ≠ 0 := by decide
  have hX : powerSumCoords K (powerSum K 1) = X 0 := powerSumCoords_powerSum 0
  have hor : ∀ f, (q - 1) • ρ (nonnegativeU q⁻¹ t ⟨(1, 0), h10⟩ zero_le_one) f =
      powerSum K 1 * f := fun f => by
    have := h.horizontal ⟨(1, 0), h10⟩ zero_le_one rfl f
    rwa [inv_inv] at this
  obtain rfl | rfl := he
  · rw [apply_add hqt h (x := ⟨(1, 0), h10⟩) (y := x) zero_le_one hx hy
      (by rw [hxn]; simp [det]) (by rw [hyn, hxn]; simp [add_comm]), ← map_smul, smul_sub,
      ← map_smul, hor, hor, map_sub, map_mul (powerSumCoords K), hX, Int.cast_one, one_smul]
  · rw [apply_add hqt h (x := x) (y := ⟨(1, 0), h10⟩) hx zero_le_one hy
      (by rw [hxn]; simp [det]) (by rw [hyn, hxn]; simp), ← map_smul, smul_sub, hor,
      ← map_smul (ρ (nonnegativeU q⁻¹ t x hx)), hor, map_sub, map_mul (powerSumCoords K), hX,
      Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]

/-- The operators of the vectors `(n, 1)` and `(n, -1)`. -/
theorem powerSumCoords_apply_unknot (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (n : ℕ) {x y : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hy : 0 ≤ (y : ℤ × ℤ).1) (hxn : (x : ℤ × ℤ) = ((n : ℤ) + 1, 1))
    (hyn : (y : ℤ × ℤ) = ((n : ℤ) + 1, -1)) (f : MvPolynomial ℕ K) :
    ((q - 1) * (1 - t)) • powerSumCoords K (ρ (nonnegativeU q⁻¹ t x hx) f) =
        shiftedOperator q t⁻¹ (n + 1) (powerSumCoords K f) ∧
      ((q - 1) * (1 - t⁻¹) * q ^ n) • powerSumCoords K (ρ (nonnegativeU q⁻¹ t y hy) f) =
        shiftedOperator q⁻¹ t (n + 1) (powerSumCoords K f) := by
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have hq1 := sub_one_ne_zero hqt
  have hX : powerSumCoords K (powerSum K 1) = X 0 := powerSumCoords_powerSum 0
  have h0 : ∀ (n e : ℤ), e = 1 ∨ e = -1 → (n, e) ≠ 0 := fun n e he h0 => by
    have : e = 0 := congrArg Prod.snd h0
    omega
  induction n generalizing x y f with
  | zero =>
    have hv := powerSumCoords_apply_vertical hqt h (x := ⟨(0, 1), h0 0 1 (Or.inl rfl)⟩)
      (y := ⟨(0, -1), h0 0 (-1) (Or.inr rfl)⟩) le_rfl le_rfl rfl rfl
    have e1 := powerSumCoords_apply_succ hqt h (Or.inl rfl)
      (x := ⟨(0, 1), h0 0 1 (Or.inl rfl)⟩) le_rfl hx rfl (by simpa using hxn) f
    have e2 := powerSumCoords_apply_succ hqt h (Or.inr rfl)
      (x := ⟨(0, -1), h0 0 (-1) (Or.inr rfl)⟩) le_rfl hy rfl (by simpa using hyn) f
    refine ⟨smul_right_injective _ hq1 ?_, smul_right_injective _ hq1 ?_⟩
    · show (q - 1) • _ • _ = (q - 1) • _
      rw [smul_comm, e1, Int.cast_one, one_smul, smul_sub, ← mul_smul_comm,
        show (q - 1) * (1 - t) = -((1 - q) * (1 - t)) by ring, neg_smul, neg_smul, (hv _).1,
        (hv _).1, map_mul, hX, shiftedOperator_mul_X]
      ring
    · show (q - 1) • _ • _ = (q - 1) • _
      rw [smul_comm, e2, Int.cast_neg, Int.cast_one, neg_one_smul, smul_neg, smul_sub,
        ← mul_smul_comm, show (q - 1) * (1 - t⁻¹) * q ^ 0 = q * ((1 - q⁻¹) * (1 - t⁻¹)) by field,
        mul_smul q, mul_smul q, (hv _).2, (hv _).2, map_mul, hX, shiftedOperator_mul_X,
        mul_smul_comm, ← smul_sub, show q - 1 = -(q * (q⁻¹ - 1)) by field, neg_smul, mul_smul]
      congr 2
      ring
  | succ n ih =>
    have e1 := powerSumCoords_apply_succ hqt h (Or.inl rfl)
      (x := ⟨((n : ℤ) + 1, 1), h0 _ 1 (Or.inl rfl)⟩) (by positivity) hx rfl (by simpa using hxn) f
    have e2 := powerSumCoords_apply_succ hqt h (Or.inr rfl)
      (x := ⟨((n : ℤ) + 1, -1), h0 _ (-1) (Or.inr rfl)⟩) (by positivity) hy rfl
      (by simpa using hyn) f
    have ih' := ih (x := ⟨((n : ℤ) + 1, 1), h0 _ 1 (Or.inl rfl)⟩)
      (y := ⟨((n : ℤ) + 1, -1), h0 _ (-1) (Or.inr rfl)⟩) (by positivity) (by positivity) rfl rfl
    refine ⟨smul_right_injective _ hq1 ?_, smul_right_injective _ hq1 ?_⟩
    · show (q - 1) • _ • _ = (q - 1) • _
      rw [smul_comm, e1, Int.cast_one, one_smul, smul_sub, ← mul_smul_comm, (ih' _).1, (ih' _).1,
        map_mul, hX, shiftedOperator_mul_X, add_sub_cancel_left]
    · show (q - 1) • _ • _ = (q - 1) • _
      rw [smul_comm, e2, Int.cast_neg, Int.cast_one, neg_one_smul, smul_neg, smul_sub,
        ← mul_smul_comm, pow_succ, ← mul_assoc, mul_comm _ q, mul_smul q, mul_smul q, (ih' _).2,
        (ih' _).2, map_mul, hX, shiftedOperator_mul_X, mul_smul_comm, ← smul_sub,
        add_sub_cancel_left, smul_smul, ← neg_smul]
      congr 1
      field

/-- The principal specialisation of the coefficient of `z^(n+1)` in `exp (∑ d_k p_k z^k / k)`, if it
takes `d_k p_k` to the difference of the `k`th powers of two letters. -/
theorem principalSpecialization_of_coords (hqt : AlgebraicIndependent ℚ ![q, t]) {d : ℕ → K}
    {a b : Polynomial K} (hd : ∀ j, 0 < j → Polynomial.C (d j) * (1 - Polynomial.X ^ j) =
      (a ^ j - b ^ j) * Polynomial.C (1 - t⁻¹ ^ j)) (n : ℕ) {f : MvPolynomial ℕ K}
    (hf : powerSumCoords K f = completeOfPowerSum (fun j => C (d j) * X (j - 1)) (n + 1)) :
    principalSpecialization t⁻¹ Polynomial.X f = a ^ n * (a - b) := by
  have ht := one_sub_inv_pow_ne_zero hqt
  have e : f = completeOfPowerSum (fun j => d j • powerSum K j) (n + 1) := by
    refine (powerSumCoords K).injective (hf.trans ?_)
    refine Eq.trans (completeOfPowerSum_congr (fun j hj => ?_) _) (ringHom_completeOfPowerSum
      (powerSumCoords K : MvPolynomial ℕ K →+* MvPolynomial ℕ K) _ _).symm
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [RingHom.coe_coe, map_smul, powerSumCoords_powerSum, smul_eq_C_mul, Nat.add_sub_cancel]
  rw [e, ← completeOfPowerSum_pow_sub_pow]
  refine (ringHom_completeOfPowerSum (principalSpecialization t⁻¹
    (Polynomial.X : Polynomial K)).toRingHom _ _).trans
      (completeOfPowerSum_congr (fun j hj => ?_) _)
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 := SymmetricFunction.principalSpecialization_powerSum
    (fun k => (sub_ne_zero.1 (ht _ k.succ_pos)).symm) (Polynomial.X : Polynomial K) j
  rw [Polynomial.algebraMap_eq] at e1
  refine mul_right_cancel₀ (Polynomial.C_ne_zero.2 (ht _ hj)) ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, Polynomial.smul_eq_C_mul, ← hd _ hj, ← e1]
  ring

/-- **The torus knots `(n + 1, 1)` and `(n + 1, -1)`**: the principal specialisations of their
classes. -/
theorem principalSpecialization_apply_unknot (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (n : ℕ) {x y : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hy : 0 ≤ (y : ℤ × ℤ).1) (hxn : (x : ℤ × ℤ) = ((n : ℤ) + 1, 1))
    (hyn : (y : ℤ × ℤ) = ((n : ℤ) + 1, -1)) :
    principalSpecialization t⁻¹ Polynomial.X ((q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1) =
        (Polynomial.C t * Polynomial.X) ^ n * (Polynomial.C (1 - t⁻¹)⁻¹ * (1 - Polynomial.X)) ∧
      principalSpecialization t⁻¹ Polynomial.X ((q - 1) • ρ (nonnegativeU q⁻¹ t y hy) 1) =
        Polynomial.C q⁻¹ ^ n * (Polynomial.C (1 - t⁻¹)⁻¹ * (1 - Polynomial.X)) := by
  have ht := one_sub_inv_pow_ne_zero hqt
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have h1 : 1 - t⁻¹ ≠ 0 := by simpa using ht 1 one_pos
  have e3 : ∀ j, 1 - t ^ j = -t ^ j * (1 - t⁻¹ ^ j) := fun j => by
    rw [mul_sub, neg_mul _ (t⁻¹ ^ j), ← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    ring
  obtain ⟨e1, e2⟩ := powerSumCoords_apply_unknot hqt h n hx hy hxn hyn 1
  rw [map_one (powerSumCoords K), shiftedOperator_one, multiplier] at e1 e2
  rw [inv_inv, mul_comm, mul_smul, ← map_smul, ← map_smul] at e1
  rw [mul_assoc, mul_comm, mul_smul, ← map_smul, ← map_smul] at e2
  have s1 := principalSpecialization_of_coords hqt (d := fun j => 1 - t ^ j)
    (a := Polynomial.C t * Polynomial.X) (b := Polynomial.C t) (fun j _ => ?_) n e1
  have s2 := principalSpecialization_of_coords hqt (d := fun j => 1 - t⁻¹ ^ j)
    (a := 1) (b := Polynomial.X) (fun j _ => by ring) n e2
  · rw [map_smul, Polynomial.smul_eq_C_mul] at s1 s2
    have h2 := e3 1
    rw [pow_one, pow_one] at h2
    refine ⟨mul_left_cancel₀ (Polynomial.C_ne_zero.2 (h2 ▸ mul_ne_zero (neg_ne_zero.2 ht0) h1))
      (s1.trans ?_), mul_left_cancel₀ (Polynomial.C_ne_zero.2 (mul_ne_zero h1 (pow_ne_zero n hq0)))
        (s2.trans ?_)⟩
    · rw [h2, mul_left_comm, ← mul_assoc (Polynomial.C _), ← map_mul, mul_assoc,
        mul_inv_cancel₀ h1, mul_one, map_neg]
      ring
    · rw [← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, ← map_mul, inv_pow,
        mul_inv_cancel_right₀ (pow_ne_zero n hq0), mul_inv_cancel₀ h1, map_one, one_pow]
  · rw [e3, map_mul, map_neg, map_pow]
    ring

end FurtherTheory

end
