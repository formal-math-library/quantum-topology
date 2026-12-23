/-
The stable value of the word of a cable of the trefoil.
-/
import Canon.Lemmas.DAHA.TypeA.ColumnTrefoil

/-!
# The word of a cable of the trefoil

The word `X Y X Y X X Y X Y` gives the values of the `(2, 13)`-cable of the trefoil at one box, in
all ranks, and those of the trefoil at a row of two boxes.  Its stable value is computed here, a
polynomial in `q`, `t` and `a = t^N`.

## Main definitions

* `FurtherTheory.IteratedJones.trefoilCable q t a`: the polynomial.

## Main results

* `FurtherTheory.IteratedJones.eval_stableWord_trefoil_square`: it is the value of the word.
-/

noncomputable section

open DAHA.TypeA MvPolynomial

namespace FurtherTheory.IteratedJones

/-- The value of the `(2, 13)`-cable of the trefoil at one box, without its monomial and the value of
the unknot, where `a` stands for `t^N`. -/
def trefoilCable {R : Type*} [CommRing R] (q t a : R) : R :=
  1 + q * t + q ^ 2 * t + q ^ 2 * t ^ 2 + q ^ 3 * t + q ^ 3 * t ^ 2 + q ^ 3 * t ^ 3 +
    2 * q ^ 4 * t ^ 2 + q ^ 4 * t ^ 3 + q ^ 4 * t ^ 4 + 2 * q ^ 5 * t ^ 3 + q ^ 5 * t ^ 4 +
    q ^ 5 * t ^ 5 + 2 * q ^ 6 * t ^ 4 + q ^ 6 * t ^ 5 + q ^ 6 * t ^ 6 + q ^ 7 * t ^ 5 +
    q ^ 7 * t ^ 6 + q ^ 7 * t ^ 7 + q ^ 8 * t ^ 8 -
  a * (q + q ^ 2 + q ^ 2 * t + q ^ 3 + 2 * q ^ 3 * t + q ^ 3 * t ^ 2 + 3 * q ^ 4 * t +
    2 * q ^ 4 * t ^ 2 + q ^ 4 * t ^ 3 + q ^ 5 * t + 4 * q ^ 5 * t ^ 2 + 2 * q ^ 5 * t ^ 3 +
    q ^ 5 * t ^ 4 + q ^ 6 * t ^ 2 + 4 * q ^ 6 * t ^ 3 + 2 * q ^ 6 * t ^ 4 + q ^ 6 * t ^ 5 +
    q ^ 7 * t ^ 3 + 3 * q ^ 7 * t ^ 4 + 2 * q ^ 7 * t ^ 5 + q ^ 7 * t ^ 6 + q ^ 8 * t ^ 5 +
    q ^ 8 * t ^ 6 + q ^ 8 * t ^ 7) +
  a ^ 2 * (q ^ 3 + q ^ 4 + q ^ 4 * t + q ^ 5 + 2 * q ^ 5 * t + q ^ 5 * t ^ 2 + 2 * q ^ 6 * t +
    2 * q ^ 6 * t ^ 2 + q ^ 6 * t ^ 3 + 2 * q ^ 7 * t ^ 2 + 2 * q ^ 7 * t ^ 3 + q ^ 7 * t ^ 4 +
    q ^ 8 * t ^ 3 + q ^ 8 * t ^ 4 + q ^ 8 * t ^ 5) -
  a ^ 3 * (q ^ 6 + q ^ 7 * t + q ^ 8 * t ^ 2)

/-- The coefficients of the ratio. -/
theorem coeff_ratioSeries {A : Type*} [CommRing A] (s y : A) :
    PowerSeries.coeff 0 (ratioSeries s y) = 1 ∧
      ∀ l, PowerSeries.coeff (l + 1) (ratioSeries s y) = (1 - s) * y ^ (l + 1) := by
  refine ⟨by simp [ratioSeries, geomSeries], fun l => ?_⟩
  rw [ratioSeries, coeff_succ_one_sub_mul, coeff_geomSeries, coeff_geomSeries]
  ring

/-- The coefficients of the inverse of the ratio. -/
theorem coeff_ratioInvSeries {A : Type*} [CommRing A] (s y : A) :
    PowerSeries.coeff 0 (ratioInvSeries s y) = 1 ∧
      ∀ l, PowerSeries.coeff (l + 1) (ratioInvSeries s y) = (s - 1) * s ^ l * y ^ (l + 1) := by
  refine ⟨by simp [ratioInvSeries, geomSeries], fun l => ?_⟩
  rw [ratioInvSeries, coeff_succ_one_sub_mul, coeff_geomSeries, coeff_geomSeries]
  ring

/-- The first coefficients of a product of two series. -/
theorem coeff_mul_small {A : Type*} [CommRing A] (f g : PowerSeries A) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 3 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 3 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 3 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 4 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 4 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 3 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 3 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 4 f * PowerSeries.coeff 0 g := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub]

/-- The first coefficients of the two series of the stable space. -/
theorem coeff_stable_small {q t x : StableRing} {h : ℕ → StableRing}
    (hq : q = stableCoef (X 0)) (ht : t = stableCoef (X 1)) (hx : x = Polynomial.X)
    (hh : ∀ l, h l = Polynomial.C (X l)) :
    (PowerSeries.coeff 0 shiftedSeries = 1 ∧
    PowerSeries.coeff 1 shiftedSeries = q * h 0 + (1 - t) * (1 - q) * x ∧
    PowerSeries.coeff 2 shiftedSeries = q ^ 2 * h 1 + (1 - t) * (1 - q) * (q * h 0 * x +
      (1 + q * t) * x ^ 2) ∧
    PowerSeries.coeff 3 shiftedSeries = q ^ 3 * h 2 + (1 - t) * (1 - q) * (q ^ 2 * h 1 * x +
      q * h 0 * (1 + q * t) * x ^ 2 + (1 + q * t + q ^ 2 * t ^ 2) * x ^ 3)) ∧
    (PowerSeries.coeff 1 blockSeries = q * h 0 + (1 - q + q * t) * x ∧
    PowerSeries.coeff 2 blockSeries = q ^ 2 * h 1 + q * h 0 * (1 - q + q * t) * x +
      (1 - q + q * t * (1 - q + q * t)) * x ^ 2 ∧
    PowerSeries.coeff 3 blockSeries = q ^ 3 * h 2 + q ^ 2 * h 1 * (1 - q + q * t) * x +
      q * h 0 * (1 - q + q * t * (1 - q + q * t)) * x ^ 2 +
      (1 - q + q * t * (1 - q + q * t * (1 - q + q * t))) * x ^ 3 ∧
    PowerSeries.coeff 4 blockSeries = q ^ 4 * h 3 + q ^ 3 * h 2 * (1 - q + q * t) * x +
      q ^ 2 * h 1 * (1 - q + q * t * (1 - q + q * t)) * x ^ 2 +
      q * h 0 * (1 - q + q * t * (1 - q + q * t * (1 - q + q * t))) * x ^ 3 +
      (1 - q + q * t * (1 - q + q * t * (1 - q + q * t * (1 - q + q * t)))) * x ^ 4) := by
  have hH0 : PowerSeries.coeff 0 (PowerSeries.rescale q
      (PowerSeries.map Polynomial.C stableSeries)) = 1 := by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, stableSeries, PowerSeries.coeff_mk]
    simp
  have hH : ∀ l, PowerSeries.coeff (l + 1) (PowerSeries.rescale q
      (PowerSeries.map Polynomial.C stableSeries)) = q ^ (l + 1) * h l := fun l => by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, stableSeries, PowerSeries.coeff_mk, hh]
    simp
  obtain ⟨hR0, hR⟩ := coeff_ratioSeries t x
  obtain ⟨hI0, hI⟩ := coeff_ratioInvSeries t (q * x)
  have hG := coeff_geomSeries (t * x)
  have e : shiftedSeries = PowerSeries.rescale q (PowerSeries.map Polynomial.C stableSeries) *
      ratioSeries t x * ratioInvSeries t (q * x) := by rw [hq, ht, hx, shiftedSeries]
  have e' : blockSeries = shiftedSeries * geomSeries (t * x) := by rw [ht, hx, blockSeries]
  generalize PowerSeries.rescale q (PowerSeries.map Polynomial.C stableSeries) = H at *
  generalize ratioSeries t x = R at *
  generalize ratioInvSeries t (q * x) = I at *
  generalize geomSeries (t * x) = G at *
  generalize shiftedSeries = Sh at *
  have h1 := hH 0
  have h2 := hH 1
  have h3 := hH 2
  have h4 := hH 3
  have r1 := hR 0
  have r2 := hR 1
  have r3 := hR 2
  have r4 := hR 3
  have i1 := hI 0
  have i2 := hI 1
  have i3 := hI 2
  have i4 := hI 3
  simp only [zero_add, Nat.reduceAdd] at h1 h2 h3 h4 r1 r2 r3 r4 i1 i2 i3 i4
  obtain ⟨a0, a1, a2, a3, a4⟩ := coeff_mul_small H R
  obtain ⟨b0, b1, b2, b3, b4⟩ := coeff_mul_small (H * R) I
  rw [hH0, hR0] at a0
  rw [hH0, hR0, h1, r1] at a1
  rw [hH0, hR0, h1, r1, h2, r2] at a2
  rw [hH0, hR0, h1, r1, h2, r2, h3, r3] at a3
  rw [hH0, hR0, h1, r1, h2, r2, h3, r3, h4, r4] at a4
  rw [← e, a0, hI0] at b0
  rw [← e, a0, hI0, a1, i1] at b1
  rw [← e, a0, hI0, a1, i1, a2, i2] at b2
  rw [← e, a0, hI0, a1, i1, a2, i2, a3, i3] at b3
  rw [← e, a0, hI0, a1, i1, a2, i2, a3, i3, a4, i4] at b4
  obtain ⟨-, c1, c2, c3, c4⟩ := coeff_mul_small Sh G
  rw [b0, b1, hG, hG] at c1
  rw [b0, b1, b2, hG, hG, hG] at c2
  rw [b0, b1, b2, b3, hG, hG, hG, hG] at c3
  rw [b0, b1, b2, b3, b4, hG, hG, hG, hG, hG] at c4
  rw [e', b0, b1, b2, b3, c1, c2, c3, c4]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The stable value of the square of the word of the trefoil. -/
theorem stableWord_trefoil_square {q t a : MvPolynomial (Fin 3) ℤ} (hq : q = X 0) (ht : t = X 1)
    (ha : a = X 2) :
    stableWord [true, false, true, false, true, true, false, true, false] =
      trefoilCable q t a := by
  obtain ⟨Q, hQ⟩ : ∃ Q : StableRing, Q = stableCoef (X 0) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : StableRing, T = stableCoef (X 1) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : StableRing, x = Polynomial.X := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → StableRing, ∀ l, h l = Polynomial.C (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ), A = C (X 0) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ), B = C (X 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ), ∀ l, y l = X l :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨⟨-, s1, s2, s3⟩, b1, b2, b3, b4⟩ := coeff_stable_small hQ hT hx hh
  have hY : ∀ (i : ℕ) (p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℤ)),
      stableY (Polynomial.C p * x ^ i) =
        PowerSeries.coeff i blockSeries * stableShift p := fun i p => by
    rw [hx, Polynomial.C_mul_X_pow_eq_monomial, stableY_monomial]
  have hA' : stableShift A = Q := by simp [stableShift, hQ, hA]
  have hB' : stableShift B = T := by simp [stableShift, hT, hB]
  have hy' : ∀ l, stableShift (y l) = PowerSeries.coeff (l + 1) shiftedSeries := fun l => by
    simp [stableShift, hy]
  have cA : Polynomial.C A = Q := by rw [hA, hQ]; rfl
  have cB : Polynomial.C B = T := by rw [hB, hT]; rfl
  have cy : ∀ l, Polynomial.C (y l) = h l := fun l => by rw [hy, hh]
  have e1 : stableRun [true, false] = Polynomial.C 1 * x ^ 1 := by
    show Polynomial.X * stableY 1 = _
    rw [stableY_one, hx]; simp
  have e2 : stableRun [true, true, false, true, false] =
      Polynomial.C (A * y 0) * x ^ 2 + Polynomial.C (1 - A + A * B) * x ^ 3 := by
    show Polynomial.X * (Polynomial.X * stableY (stableRun [true, false])) = _
    rw [e1, hY, map_one, mul_one, b1, ← hx]
    simp only [map_add, map_mul, map_sub, map_one, cA, cB, cy]
    ring
  have e3 : stableRun [true, false, true, true, false, true, false] =
      Polynomial.C (A ^ 3 * y 2 - A ^ 4 * y 2 + A ^ 4 * y 0 * y 1 + A ^ 4 * B * y 2) * x ^ 1 +
      Polynomial.C (A ^ 2 * y 1 - A ^ 3 * y 1 + A ^ 3 * y 0 ^ 2 + A ^ 3 * B * y 1 -
        A ^ 4 * y 0 ^ 2 - A ^ 4 * B * y 1 + A ^ 4 * B * y 0 ^ 2 + A ^ 4 * B ^ 2 * y 1) * x ^ 2 +
      Polynomial.C (A * y 0 + A ^ 2 * B * y 0 - 2 * A ^ 3 * y 0 + A ^ 3 * B * y 0 +
        A ^ 3 * B ^ 2 * y 0 + A ^ 4 * y 0 - 2 * A ^ 4 * B * y 0 + A ^ 4 * B ^ 3 * y 0) * x ^ 3 +
      Polynomial.C (1 - A + A * B - A ^ 2 + A ^ 2 * B ^ 2 + A ^ 3 - 2 * A ^ 3 * B +
        A ^ 3 * B ^ 3 + A ^ 4 * B - A ^ 4 * B ^ 2 - A ^ 4 * B ^ 3 + A ^ 4 * B ^ 4) * x ^ 4 := by
    show Polynomial.X * stableY (stableRun [true, true, false, true, false]) = _
    rw [e2, stableY_add, hY, hY, b2, b3, ← hx]
    simp only [map_add, map_mul, map_sub, map_one, map_pow, map_ofNat, hA', hB', hy', zero_add, s1,
      cA, cB, cy]
    ring
  have e4 : stableWord [true, false, true, false, true, true, false, true, false] =
      stableValue (stableY (stableRun [true, false, true, true, false, true, false])) := by
    show stableValue (Polynomial.X *
      stableY (stableRun [true, false, true, true, false, true, false])) = _
    rw [map_mul]
    simp [stableValue]
  have vq : stableValue Q = q := by simp [stableValue, hQ, stableCoef, hq]
  have vt : stableValue T = t := by simp [stableValue, hT, stableCoef, ht]
  have vx : stableValue x = 1 := by simp [stableValue, hx]
  have vh : ∀ l, stableValue (h l) = 1 - a := fun l => by simp [stableValue, hh, ha]
  have vs : ∀ f g, stableValue (f - g) = stableValue f - stableValue g := map_sub stableValue
  rw [e4, e3]
  simp only [stableY_add, hY, b1, b2, b3, b4]
  simp only [map_add, map_mul, map_sub, vs, map_one, map_pow, map_ofNat, hA', hB', hy', zero_add,
    Nat.reduceAdd, s1, s2, s3, vq, vt, vx, vh, trefoilCable]
  ring

/-- The stable value of the square of the word of the trefoil, in a commutative ring. -/
theorem eval_stableWord_trefoil_square {R : Type*} [CommRing R] (q t a : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![q, t, a]
        (stableWord [true, false, true, false, true, true, false, true, false]) =
      trefoilCable q t a := by
  obtain ⟨q', hq⟩ : ∃ q' : MvPolynomial (Fin 3) ℤ, q' = X 0 := ⟨_, rfl⟩
  obtain ⟨t', ht⟩ : ∃ t' : MvPolynomial (Fin 3) ℤ, t' = X 1 := ⟨_, rfl⟩
  obtain ⟨a', ha⟩ : ∃ a' : MvPolynomial (Fin 3) ℤ, a' = X 2 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin 3) ℤ →+* R,
    φ = MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, t, a] := ⟨_, rfl⟩
  have vq : φ q' = q := by simp [hφ, hq]
  have vt : φ t' = t := by simp [hφ, ht]
  have va : φ a' = a := by simp [hφ, ha]
  rw [← MvPolynomial.coe_eval₂Hom, ← hφ, stableWord_trefoil_square hq ht ha]
  simp only [trefoilCable, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, vq, vt, va]

end FurtherTheory.IteratedJones
