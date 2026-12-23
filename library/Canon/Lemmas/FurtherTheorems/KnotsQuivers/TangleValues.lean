import Canon.Lemmas.Homfly.SymmetricColoured.Interpolation
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TangleWords
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The values of rational tangles at `a = 1`, `q = i`
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein Homfly Homfly.SymColour

namespace FurtherTheorems.KnotsQuivers

section One

variable {K : Type*} [Field K] {q : K}

/-- A crossing of two strands. -/
theorem expandPair_zero_one (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (f : ℕ → ℕ → K) :
    expandPair q f 0 1 = f 0 1 + (q - q⁻¹) * f 1 0 := by
  have h := crossCoeff_add_self hq hq0 0 1
  have h1 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.2 (hq 2 two_pos).symm
  rw [expandPair, sum_range_succ, sum_range_one, h, crossCoeff_zero (sq_pow_ne_one_of hq)]
  simp only [qPochhammerSelf_succ', qPochhammerSelf_zero', zero_add, one_mul, mul_zero, zero_mul,
    pow_one, one_pow, Nat.sub_self, Nat.sub_zero]
  field_simp
  ring

/-- A crossing of two strands, on the other coordinate. -/
theorem expandPair_one_zero (hq : ∀ n, 0 < n → q ^ n ≠ 1) (f : ℕ → ℕ → K) :
    expandPair q f 1 0 = f 1 0 := by
  rw [expandPair, sum_range_one, crossCoeff_zero (sq_pow_ne_one_of hq), one_mul]

end One

open Complex (I)

/-- The coordinates of a tangle of one strand have Gaussian integers as values, one of which is even
according to a parity. -/
def HasEvenValue (p : ℤ) (f : ℕ → ℕ → AQField) : Prop :=
  ∃ u v : GaussianInt, Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) (f 0 1) (u : ℂ) ∧
    Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) (f 1 0) (v : ℂ) ∧
    (Even p → 2 ∣ v) ∧ (Odd p → 2 ∣ u)

variable {p : ℤ} {f g : ℕ → ℕ → AQField}

/-- An exchange of the coordinates. -/
theorem HasEvenValue.swap (h : HasEvenValue p f) {p' : ℤ} (hp : Odd (p' - p)) (h0 : g 0 1 = f 1 0)
    (h1 : g 1 0 = f 0 1) : HasEvenValue p' g := by
  obtain ⟨u, v, hu, hv, he, ho⟩ := h
  refine ⟨v, u, h0 ▸ hv, h1 ▸ hu, fun h => ho ?_, fun h => he ?_⟩
  · rw [← Int.not_even_iff_odd] at hp ⊢
    simpa [parity_simps, h] using hp
  · rw [← Int.not_even_iff_odd] at hp h
    simpa [parity_simps, h] using hp

/-- An even multiple of a coordinate is added to the other. -/
theorem HasEvenValue.expand (h : HasEvenValue p f) {x : AQField} {w : GaussianInt}
    (hx : Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) x (2 * w : ℂ))
    (h0 : g 0 1 = f 0 1 + x * f 1 0)
    (h1 : g 1 0 = f 1 0) : HasEvenValue p g := by
  obtain ⟨u, v, hu, hv, he, ho⟩ := h
  refine ⟨u + 2 * w * v, v, ?_, h1 ▸ hv, he, fun h => (ho h).add ?_⟩
  · rw [h0]
    rw [map_add, map_mul, map_mul, map_ofNat]
    exact hu.add (hx.mul hv)
  · exact (dvd_mul_right 2 w).mul_right v

/-- Multiplication by factors with value one. -/
theorem HasEvenValue.scale (h : HasEvenValue p f) {x y : AQField}
    (hx : Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) x 1)
    (hy : Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) y 1)
    (h0 : g 0 1 = x * f 0 1) (h1 : g 1 0 = y * f 1 0) : HasEvenValue p g := by
  obtain ⟨u, v, hu, hv, he, ho⟩ := h
  exact ⟨u, v, by simpa [h0] using hx.mul hu, by simpa [h1] using hy.mul hv, he, ho⟩

/-- The variable `q` as an element of the field. -/
noncomputable abbrev 𝔮 : AQField := AQField.q

/-- The variable `a` as an element of the field. -/
noncomputable abbrev 𝔞 : AQField := AQField.a

variable (hq : ∀ n, 0 < n → 𝔮 ^ n ≠ 1) (hq0 : 𝔮 ≠ 0) (ha : 𝔞 ≠ 0)

/-- The value of `a`. -/
theorem specialises_a_one : Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) 𝔞 1 := by
  simpa [powHom] using specialises_a (Units.mk0 I Complex.I_ne_zero) 0

/-- The value of `q`. -/
theorem specialises_q_I : Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) 𝔮 I := by
  simpa [powHom] using specialises_q (Units.mk0 I Complex.I_ne_zero) 0

/-- The value of `q - q⁻¹` is even. -/
theorem specialises_q_sub_inv :
    Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) (𝔮 - 𝔮⁻¹) (2 * (⟨0, 1⟩ : GaussianInt) : ℂ) := by
  convert specialises_q_I.sub (specialises_q_I.inv Complex.I_ne_zero) using 1
  rw [Complex.inv_I, sub_neg_eq_add, ← two_mul, GaussianInt.toComplex_def]
  simp

/-- The rewriting of webs. -/
theorem HasEvenValue.expandPerm (h : HasEvenValue p f) : HasEvenValue p (expandPerm hq hq0 f) :=
  h.expand specialises_q_sub_inv (expandPair_zero_one hq hq0 f) (expandPair_one_zero hq f)

/-- The inverse rewriting of webs. -/
theorem HasEvenValue.expandPerm_inv (h : HasEvenValue p f) :
    HasEvenValue p ((KnotsQuivers.expandPerm hq hq0)⁻¹ f) := by
  have h1 := specialises_q_sub_inv.neg
  rw [neg_sub, ← mul_neg, ← map_neg] at h1
  refine h.expand h1 ?_ (expandPair_one_zero (inv_pow_ne_one hq) f)
  exact (expandPair_zero_one (inv_pow_ne_one hq) (inv_ne_zero hq0) f).trans (by rw [inv_inv])

/-- A crossing changes the parity. -/
theorem HasEvenValue.crossPerm_zpow (h : HasEvenValue p f) (n : ℤ) :
    HasEvenValue (p + n) ((crossPerm hq hq0 ^ n) f) := by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add]
    refine HasEvenValue.expandPerm hq hq0 (ih.swap (p' := p + (1 + n)) (g := swapPerm hq0 _)
      ⟨0, by ring⟩ ?_ ?_) <;>
    exact one_mul _
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
    refine (ih.expandPerm_inv hq hq0).swap (p' := p + (-1 + -n)) ⟨-1, by ring⟩ ?_ ?_ <;>
    exact one_mul _

/-- A double crossing keeps the parity. -/
theorem HasEvenValue.turnPerm_inv (h : HasEvenValue p f) :
    HasEvenValue p ((turnPerm hq hq0 ha)⁻¹ f) := by
  have h0 : twistFactor 𝔮 𝔞 0 = 1 := by simp [twistFactor]
  have h1 : twistFactor 𝔮 𝔞 1 = 𝔞 := by simp [twistFactor]
  refine HasEvenValue.expandPerm hq hq0 (h.scale (g := (ratioPerm hq0 ha)⁻¹ f) (x := 𝔞 ^ 2) (y := 1)
    ?_ Specialises.one ?_ ?_)
  · simpa using specialises_a_one.pow 2
  · change (twistFactor 𝔮 𝔞 1 / twistFactor 𝔮 𝔞 0) ^ 2 * f 0 1 = _
    rw [h0, h1, div_one]
  · change (twistFactor 𝔮 𝔞 1 / twistFactor 𝔮 𝔞 1) ^ 2 * f 1 0 = _
    rw [h1, div_self ha, one_pow]

/-- The coordinates of a continued fraction have an even value. -/
theorem IsTangle.hasEvenValue (h : IsTangle hq hq0 ha p f) : HasEvenValue p f := by
  induction h with
  | cups =>
    exact ⟨1, 0, by simpa [cupsPair] using Specialises.one,
      by simpa [cupsPair] using Specialises.zero, fun _ => dvd_zero 2,
      fun h => absurd h (by decide)⟩
  | twist h hn ih => exact (ih.turnPerm_inv hq hq0 ha).crossPerm_zpow hq hq0 _

/-- The value of a closure. -/
theorem HasEvenValue.closure (h : HasEvenValue p f) (hp : Even p) : ∃ v : GaussianInt,
    2 ∣ v ∧ Specialises (MvPolynomial.aeval ![(1 : ℂ), I]) (closePair 𝔮 𝔞 f 1) v := by
  obtain ⟨u, v, hu, hv, he, -⟩ := h
  refine ⟨v, he hp, ?_⟩
  have h0 : twistFactor 𝔮 𝔞 0 = 1 := by simp [twistFactor]
  have h1 : twistFactor 𝔮 𝔞 1 = 𝔞 := by simp [twistFactor]
  have h2 : closePair 𝔮 𝔞 f 1 = f 0 1 * ((𝔞 - 𝔞⁻¹) / (𝔮 - 𝔮⁻¹) / 𝔞) + f 1 0 / 𝔞 ^ 2 := by
    rw [closePair, closeCoord, sum_range_succ, sum_range_one, h0, h1]
    simp [symTrace, stepTrace]
    ring
  have hne : I - I⁻¹ ≠ 0 := by simp [← two_mul]
  rw [h2]
  convert (hu.mul (((specialises_a_one.sub (specialises_a_one.inv one_ne_zero)).div
    (specialises_q_I.sub (specialises_q_I.inv Complex.I_ne_zero)) hne).div specialises_a_one
      one_ne_zero)).add (hv.div (specialises_a_one.pow 2) (by simp)) using 1
  simp

end FurtherTheorems.KnotsQuivers
