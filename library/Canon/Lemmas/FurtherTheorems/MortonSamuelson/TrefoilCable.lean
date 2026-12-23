/-
The function of the trefoil in the representation of the elliptic Hall algebra.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.CableValue
import Canon.Lemmas.FurtherTheory.EllipticHall.UnknotClasses

/-!
# The trefoil as an iterated cable

The pair `(2, 1)` takes `p₁` to a function of degree two, and the pair `(1, 1)`, which changes the
framing, takes this to the function of the trefoil.  The element of `(2, 2)` that is needed for the
second pair comes from the commutator of those of `(0, 1)` and `(2, 1)`.

## Main results

* `FurtherTheorems.MortonSamuelson.apply_double`: the element of `(2, 2)`.
* `FurtherTheorems.MortonSamuelson.apply_diagonal`: the pair `(1, 1)` fixes `p₁`.
* `FurtherTheorems.MortonSamuelson.cableValue_trefoil`: the function of the trefoil.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall EllipticHall.HallAlgebra FurtherTheory MvPolynomial SkeinStructure
  SkeinStructure.Macdonald SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}
  {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The operator of `(2, 2)`, from the commutator of those of `(0, 1)` and `(2, 1)`. -/
theorem apply_double (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x d y z : Index}
    (hx : 0 ≤ (x : ℤ × ℤ).1) (hd : 0 ≤ (d : ℤ × ℤ).1) (hy : 0 ≤ (y : ℤ × ℤ).1)
    (hz : 0 ≤ (z : ℤ × ℤ).1) (hxe : (x : ℤ × ℤ) = (1, 1)) (hde : (d : ℤ × ℤ) = (0, 1))
    (hye : (y : ℤ × ℤ) = (2, 1)) (hze : (z : ℤ × ℤ) = (2, 2)) (f : MvPolynomial ℕ K) :
    ((1 - q⁻¹ ^ 2) * (1 - t⁻¹ ^ 2) * (1 - (q * t) ^ 2)) • ρ (nonnegativeU q⁻¹ t z hz) f =
      (2 * ((1 - q⁻¹) * (1 - t⁻¹) * (1 - q * t))) •
          (ρ (nonnegativeU q⁻¹ t d hd) (ρ (nonnegativeU q⁻¹ t y hy) f) -
            ρ (nonnegativeU q⁻¹ t y hy) (ρ (nonnegativeU q⁻¹ t d hd) f)) -
        ((1 - q⁻¹) * (1 - t⁻¹) * (1 - q * t)) ^ 2 •
          ρ (nonnegativeU q⁻¹ t x hx) (ρ (nonnegativeU q⁻¹ t x hx) f) := by
  obtain ⟨θ, h0, hθ, hc⟩ := exists_exponentialSeries q⁻¹ t x (by rw [hxe]; rfl)
  have hs1 : scale x 1 one_pos = x := Subtype.ext (one_smul ℤ _)
  have hs2 : scale x 2 two_pos = z := Subtype.ext (by
    rw [hze]
    show (2 : ℤ) • (x : ℤ × ℤ) = _
    rw [hxe]
    rfl)
  have e1 := hθ 0
  have e2 := hθ 1
  have e3 := hc d y 2 (by rw [hde]; rfl) ⟨by rw [hde, hye]; decide, fun w ⟨h1, h2, h3⟩ => by
    rw [hde, hye] at *
    simp [det] at h1 h2 h3
    omega⟩ (by rw [hde, hye, hxe]; rfl)
  rw [show Int.sign (det (d : ℤ × ℤ) y) = -1 by rw [hde, hye]; rfl] at e3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    one_smul, pow_one, inv_inv, h0, mul_one, hs1, hs2, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    Nat.reduceAdd, Int.cast_neg, Int.cast_one, neg_smul] at e1 e2 e3
  rw [e1, mul_smul_comm] at e2
  have e : ((1 - q⁻¹ ^ 2) * (1 - t⁻¹ ^ 2) * (1 - (q * t) ^ 2)) • nonnegativeU q⁻¹ t z hz =
      (2 * ((1 - q⁻¹) * (1 - t⁻¹) * (1 - q * t))) •
          (nonnegativeU q⁻¹ t d hd * nonnegativeU q⁻¹ t y hy -
            nonnegativeU q⁻¹ t y hy * nonnegativeU q⁻¹ t d hd) -
        ((1 - q⁻¹) * (1 - t⁻¹) * (1 - q * t)) ^ 2 •
          (nonnegativeU q⁻¹ t x hx * nonnegativeU q⁻¹ t x hx) := Subtype.ext <| by
    simp only [Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_mul,
      coe_nonnegativeU h.not_root]
    linear_combination (norm := module) (2 : K) • e3 - e2
  simpa using LinearMap.congr_fun (congrArg ρ e) f

/-- The shifted operators on the second variable. -/
theorem shiftedOperator_X_one (q t : K) (j : ℕ) :
    shiftedOperator q t j (X 1) = X 1 * multiplier t j + (q ^ 2 - 1) • multiplier t (j + 2) := by
  have h : ∀ (k : ℕ) (c : MvPolynomial ℕ K), Polynomial.lsum (R := K)
      (fun k => LinearMap.mulLeft K (multiplier t (k + j))) (Polynomial.monomial k c) =
        multiplier t (k + j) * c := fun k c => by
    simp [Polynomial.lsum, Polynomial.sum_monomial_index]
  rw [shiftedOperator, LinearMap.comp_apply, AlgHom.toLinearMap_apply, translation, aeval_X,
    map_add, ← Polynomial.monomial_zero_left, h, h, zero_add, mul_comm, mul_comm (multiplier _ _),
    smul_eq_C_mul, add_comm 2 j]

/-- The first multiplier. -/
theorem multiplier_one (t : K) : multiplier t 1 = (1 - t⁻¹) • X 0 := by
  simp [multiplier, completeOfPowerSum, smul_eq_C_mul]

/-- Twice the second multiplier. -/
theorem two_smul_multiplier (t : K) :
    (2 : K) • multiplier t 2 = (1 - t⁻¹) ^ 2 • X 0 ^ 2 + (1 - t⁻¹ ^ 2) • X 1 := by
  have h := succ_mul_completeOfPowerSum
    (fun j => C (1 - t⁻¹ ^ j) * (X (j - 1) : MvPolynomial ℕ K)) 1
  have h0 : completeOfPowerSum (fun j => C (1 - t⁻¹ ^ j) * (X (j - 1) : MvPolynomial ℕ K)) 0 =
      1 := by
    simp [completeOfPowerSum]
  have h1 : completeOfPowerSum (fun j => C (1 - t⁻¹ ^ j) * (X (j - 1) : MvPolynomial ℕ K)) 1 =
      C (1 - t⁻¹) * X 0 := by
    simp [completeOfPowerSum]
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, h0, h1] at h
  rw [multiplier, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_pow, map_ofNat]
  norm_num at h ⊢
  linear_combination h

/-- The pair `(1, 1)` takes `p₁` to itself. -/
theorem apply_diagonal (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxe : (x : ℤ × ℤ) = (1, 1)) :
    (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = powerSum K 1 := by
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.2 fun e => one_ne_zero (eq_zero_of_zpow_mul_zpow_eq_one hqt
    (a := 0) (b := 1) (by rw [zpow_zero, zpow_one, ← e, mul_one])).2
  have e := (powerSumCoords_apply_unknot hqt h 0 hx (y := ⟨(1, -1), by decide⟩) zero_le_one
    (by rw [hxe]; rfl) rfl 1).1
  rw [map_one (powerSumCoords K), shiftedOperator_one, multiplier_one, inv_inv] at e
  refine (powerSumCoords K).injective (smul_right_injective _ ht1 ?_)
  show (1 - t) • powerSumCoords K _ = (1 - t) • powerSumCoords K _
  rw [map_smul, smul_smul, mul_comm, e, powerSumCoords_powerSum 0]

/-- The function of the trefoil: the pair `(2, 1)` acts on `p₁` first and `(1, 1)` second. -/
theorem cableValue_trefoil (hqt : AlgebraicIndependent ℚ ![q, t]) {x y : Index}
    (hxe : (x : ℤ × ℤ) = (1, 1)) (hye : (y : ℤ × ℤ) = (2, 1)) {g : MvPolynomial ℕ K}
    (hg : IsCableValue q⁻¹ t [x, y] (powerSum K 1) g) :
    (2 : K) • g = (1 + q - q * t - t ^ 2) • powerSum K 1 ^ 2 +
      (q + q * t + t ^ 2 - 1) • powerSum K 2 := by
  obtain ⟨-, -, ρ, φ, _, h, hφ, ⟨-, -, ρ', ψ, _, h', hψ, rfl, rfl⟩, rfl⟩ := hg
  obtain rfl := eq_of_isMacdonaldRepresentation h h'
  simp only [inv_inv] at hφ hψ
  have hd : ((0, 1) : ℤ × ℤ) ≠ 0 := by decide
  have hz : ((2, 2) : ℤ × ℤ) ≠ 0 := by decide
  have hx : 0 ≤ (x : ℤ × ℤ).1 := by rw [hxe]; exact zero_le_one
  have hy : 0 ≤ (y : ℤ × ℤ).1 := by rw [hye]; exact zero_le_two
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have hs : ∀ x : Index, scale x 1 one_pos = x := fun x => Subtype.ext (one_smul ℤ _)
  have hs2 : scale x 2 two_pos = ⟨(2, 2), hz⟩ := Subtype.ext (by
    show (2 : ℤ) • (x : ℤ × ℤ) = _
    rw [hxe]
    rfl)
  have p1 := rayMap_powerSum h.not_root hψ one_pos (by rw [hs]; exact hy)
  have p1' := rayMap_powerSum h.not_root hφ one_pos (by rw [hs]; exact hx)
  have p2 := rayMap_powerSum h.not_root hφ two_pos (by rw [hs2]; exact zero_le_two)
  simp only [hs, hs2, pow_one] at p1 p1' p2
  have hz' : ∀ a b : ℤ, (a, b) ≠ 0 → q ^ a * t ^ b - 1 ≠ 0 := fun a b hab e => hab <| by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_zpow_mul_zpow_eq_one hqt (sub_eq_zero.1 e)
    rfl
  have hq1 : q - 1 ≠ 0 := by simpa using hz' 1 0 (by decide)
  have ht1 : 1 - t ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.2 (by simpa using hz' 0 1 (by decide))
  have hQ : ∀ j, powerSumCoords K (powerSum K (j + 1)) = X j := powerSumCoords_powerSum
  have hinj : ∀ {f g : MvPolynomial ℕ K}, powerSumCoords K f = powerSumCoords K g → f = g :=
    fun e => (powerSumCoords K).injective e
  -- the operators of `(1, 1)`, `(2, 1)` and `(0, 1)` on functions of degree at most two
  have m1 := multiplier_one (t⁻¹)
  have m2 := (eq_inv_smul_iff₀ two_ne_zero).2 (two_smul_multiplier (t⁻¹))
  rw [inv_inv] at m1 m2
  have hB := fun f => (powerSumCoords_apply_unknot hqt h 0 hx (y := ⟨(1, -1), by decide⟩)
    zero_le_one (by rw [hxe]; rfl) rfl f).1
  have hV := fun f => (powerSumCoords_apply_unknot hqt h 1 hy (y := ⟨(2, -1), by decide⟩)
    zero_le_two (by rw [hye]; rfl) rfl f).1
  have hD := fun f => (powerSumCoords_apply_vertical hqt h (x := ⟨(0, 1), hd⟩)
    (y := ⟨(0, -1), by decide⟩) le_rfl le_rfl rfl rfl f).1
  have b1 := apply_diagonal hqt h hx hxe
  have b2 : (2 * (q - 1)) • ρ (nonnegativeU q⁻¹ t x hx) (powerSum K 1) =
      (2 + (q - 1) * (1 - t)) • powerSum K 1 ^ 2 + ((q - 1) * (1 + t)) • powerSum K 2 := hinj <| by
    have e := hB (powerSum K 1)
    have e' := shiftedOperator_mul_X q t⁻¹ 1 1
    rw [mul_one, shiftedOperator_one, shiftedOperator_one, m1, m2] at e'
    rw [hQ 0, e'] at e
    simp only [map_add, map_smul, map_pow, hQ 0, hQ 1]
    refine smul_right_injective _ ht1 ?_
    show (1 - t) • (2 * (q - 1)) • _ = (1 - t) • _
    rw [smul_smul, show (1 - t) * (2 * (q - 1)) = 2 * ((q - 1) * (1 - t)) by ring, mul_smul, e,
      mul_smul_comm, ← pow_two]
    match_scalars <;> ring
  have v1 : (2 * (q - 1)) • ρ (nonnegativeU q⁻¹ t y hy) 1 =
      (1 - t) • powerSum K 1 ^ 2 + (1 + t) • powerSum K 2 := hinj <| by
    have e := hV 1
    rw [map_one (powerSumCoords K), shiftedOperator_one, m2] at e
    simp only [map_add, map_smul, map_pow, hQ 0, hQ 1]
    refine smul_right_injective _ ht1 ?_
    show (1 - t) • (2 * (q - 1)) • _ = (1 - t) • _
    rw [smul_smul, show (1 - t) * (2 * (q - 1)) = 2 * ((q - 1) * (1 - t)) by ring, mul_smul, e]
    match_scalars <;> ring
  have m0 : multiplier t⁻¹ 0 = 1 := by simp [multiplier, completeOfPowerSum]
  have hqt1 : (1 - q) * (1 - t) ≠ 0 := mul_ne_zero (by rwa [← neg_sub, neg_ne_zero]) ht1
  have d0 : ρ (nonnegativeU q⁻¹ t ⟨(0, 1), hd⟩ le_rfl) 1 = 0 := hinj <| by
    have e := hD 1
    rw [map_one (powerSumCoords K), shiftedOperator_one, m0, sub_self] at e
    rw [map_zero, (smul_eq_zero_iff_right hqt1).1 e]
  have d1 : (2 : K) • ρ (nonnegativeU q⁻¹ t ⟨(0, 1), hd⟩ le_rfl) (powerSum K 1 ^ 2) =
      (4 + (q - 1) * (1 - t)) • powerSum K 1 ^ 2 + ((q - 1) * (1 + t)) • powerSum K 2 := hinj <| by
    have e := hD (powerSum K 1 ^ 2)
    have e0 := shiftedOperator_mul_X q t⁻¹ 0 1
    have e1 := shiftedOperator_mul_X q t⁻¹ 1 1
    rw [mul_one, shiftedOperator_one, shiftedOperator_one, m0, m1] at e0
    rw [mul_one, shiftedOperator_one, shiftedOperator_one, m1, m2] at e1
    rw [map_pow (powerSumCoords K), hQ 0, pow_two (X 0), shiftedOperator_mul_X, e0, e1] at e
    simp only [map_add, map_smul, map_pow, hQ 0, hQ 1]
    refine smul_right_injective _ hqt1 ?_
    show ((1 - q) * (1 - t)) • (2 : K) • _ = ((1 - q) * (1 - t)) • _
    rw [smul_comm, e]
    simp only [mul_add, mul_smul_comm, ← pow_two, mul_one]
    match_scalars <;> ring
  have d2 : (2 : K) • ρ (nonnegativeU q⁻¹ t ⟨(0, 1), hd⟩ le_rfl) (powerSum K 2) =
      ((q + 1) * (1 - t)) • powerSum K 1 ^ 2 + ((q + 1) * (1 + t)) • powerSum K 2 := hinj <| by
    have e := hD (powerSum K 2)
    rw [hQ 1, shiftedOperator_X_one, m0, m2, mul_one] at e
    simp only [map_add, map_smul, map_pow, hQ 0, hQ 1]
    refine smul_right_injective _ hqt1 ?_
    show ((1 - q) * (1 - t)) • (2 : K) • _ = ((1 - q) * (1 - t)) • _
    rw [smul_comm, e]
    match_scalars <;> ring
  have hq2 : 2 * (q - 1) ≠ 0 := mul_ne_zero two_ne_zero hq1
  have e := apply_double h hx (d := ⟨(0, 1), hd⟩) le_rfl hy (z := ⟨(2, 2), hz⟩) zero_le_two hxe rfl
    hye rfl 1
  rw [d0, map_zero, sub_zero, (eq_inv_smul_iff₀ hq2).2 v1, (eq_inv_smul_iff₀ hq1).2 b1, map_smul,
    map_smul, map_add, map_smul, map_smul, (eq_inv_smul_iff₀ two_ne_zero).2 d1,
    (eq_inv_smul_iff₀ two_ne_zero).2 d2, (eq_inv_smul_iff₀ hq2).2 b2] at e
  have hq3 : q ^ 2 - 1 ≠ 0 := by simpa using hz' 2 0 (by decide)
  have ht3 : t ^ 2 - 1 ≠ 0 := by simpa using hz' 0 2 (by decide)
  have hqt2 : 1 - q ^ 2 * t ^ 2 ≠ 0 := by
    rw [← neg_sub, neg_ne_zero]
    exact mod_cast hz' 2 2 (by decide)
  have hc : (1 - q⁻¹ ^ 2) * (1 - t⁻¹ ^ 2) * (1 - (q * t) ^ 2) ≠ 0 := by
    have e : (1 - q⁻¹ ^ 2) * (1 - t⁻¹ ^ 2) * (1 - (q * t) ^ 2) =
        (q ^ 2 - 1) * (t ^ 2 - 1) * (1 - q ^ 2 * t ^ 2) / (q ^ 2 * t ^ 2) := by
      field_simp
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hq3 ht3) hqt2) (by positivity)
  have r1 : ρ (φ (powerSum K 1 ^ 2)) 1 = (2 : K)⁻¹ •
      ((2 + (q - 1) * (1 - t)) • powerSum K 1 ^ 2 + ((q - 1) * (1 + t)) • powerSum K 2) := by
    rw [map_pow, map_pow, p1', map_smul, pow_two, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, b1, eq_inv_smul_iff₀ two_ne_zero, ← b2, smul_smul]
  have r2 : ρ (φ (powerSum K 2)) 1 =
      (q ^ 2 - 1) • ρ (nonnegativeU q⁻¹ t ⟨(2, 2), hz⟩ zero_le_two) 1 := by
    rw [p2, map_smul, LinearMap.smul_apply]
  rw [p1, map_smul, LinearMap.smul_apply, (eq_inv_smul_iff₀ hq2).2 v1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, r1, r2,
    (eq_inv_smul_iff₀ hc).2 e]
  generalize powerSum K 1 ^ 2 = u
  generalize powerSum K 2 = w
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

end FurtherTheorems.MortonSamuelson

end
