import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.Diagram.CircleCount
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Complex.Norm

/-!
# The Jones polynomial of a knot diagram at `t = i` and at `t = -1`

For a planar oriented code `D` with one component the Jones polynomial is a Laurent polynomial
`W` in `t` with `W 1 = 1` and `W' 1 = 0`, so that `W = 1 + (t - 1) ^ 2 * Q` for a Laurent
polynomial `Q` with integer coefficients.  Hence `W i = 1 - 2 * i * Q i` and
`W (-1) = 1 + 4 * Q (-1)`, and the residue of `Q (-1)` modulo `2` is that of the sum of the two
coordinates of the Gaussian integer `Q i`.

* `LinkPoly.exists_eq_add_sq_mul`: the expansion of a Laurent polynomial to first order at `1`.
* `LinkPoly.jones_eq_one_add_of_numComponents_eq_one`: the Jones polynomial of a knot diagram
  is `1 + (t - 1) ^ 2 * Q`.
* `LinkPoly.jonesAt_sq_eq_I_of_norm_le_one`: if the value at `t = i` has absolute value at most
  `1`, it is the value at the integer `V (-1)` of the quadratic character `χ₈` (`1` at `±1`, `-1`
  at `±3` modulo `8`).
-/

open Finset

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **Expansion to first order at `1`.**  Every Laurent polynomial with integer coefficients is
`a + b * (T - 1) + (T - 1) ^ 2 * Q` for integers `a`, `b` and a Laurent polynomial `Q`. -/
theorem exists_eq_add_sq_mul (W : ℤ[T;T⁻¹]) :
    ∃ (a b : ℤ) (Q : ℤ[T;T⁻¹]), W = C a + C b * (T 1 - 1) + (T 1 - 1) ^ 2 * Q := by
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by
    rw [← T_add]
    exact T_zero
  induction W using LaurentPolynomial.induction_on with
  | h_C a => exact ⟨a, 0, 0, by simp⟩
  | h_add hp hq =>
    obtain ⟨a, b, Q, rfl⟩ := hp
    obtain ⟨a', b', Q', rfl⟩ := hq
    exact ⟨a + a', b + b', Q + Q', by simp only [map_add]; ring⟩
  | h_C_mul_T n a ih =>
    obtain ⟨a', b', Q, h⟩ := ih
    refine ⟨a', a' + b', C b' + Q * T 1, ?_⟩
    rw [T_add, ← mul_assoc, h, map_add]
    ring
  | h_C_mul_T_Z n a ih =>
    obtain ⟨a', b', Q, h⟩ := ih
    refine ⟨a', b' - a', (C a' - C b' + Q) * T (-1), ?_⟩
    rw [sub_eq_add_neg (-(n : ℤ)) 1, T_add, ← mul_assoc, h, map_sub]
    linear_combination (C a' * (2 - T 1) + C b' * (T 1 - 1)) * hT

/-- Substituting `T ^ 2` for the variable and then a unit `u` is substituting `u ^ 2`. -/
theorem eval₂_eval₂_unit_T_two {R : Type*} [CommRing R] (u : Rˣ) (W : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) u (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit W) =
      eval₂ (Int.castRingHom R) (u ^ 2) W := by
  induction W using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, val_unit_T_zpow, map_mul, eval₂_T, eq_intCast, map_intCast,
      eq_intCast, zpow_mul, zpow_ofNat]

/-- A code with one component has no crossing between two different components. -/
theorem _root_.Diagram.PD.circleSetoid_of_numComponents_eq_one {D : PD} (hk : D.numComponentsB = 1)
    (d d' : D.Dart) : StateCircles.circleSetoid D.edge D.opp d d' := by
  have h1 : Nat.card (Quotient (StateCircles.circleSetoid D.edge D.opp)) ≤ 1 := by
    have := D.numComponents_eq
    rw [hk, StateCircles.numCircles] at this
    omega
  have hsub : Subsingleton (Quotient (StateCircles.circleSetoid D.edge D.opp)) :=
    Finite.card_le_one_iff_subsingleton.mp h1
  exact Quotient.exact (hsub.elim _ _)

/-- **The Jones polynomial of a knot diagram.**  For a planar oriented code with one component
the Jones polynomial, a Laurent polynomial in `T = t ^ (1 / 2)`, is `1 + (t - 1) ^ 2 * Q (t)` for
a Laurent polynomial `Q` with integer coefficients: its value at `t = 1` is `1` and its derivative
there vanishes. -/
theorem jones_eq_one_add_of_numComponents_eq_one {D : PD} (h : D.IsPlanar)
    (hk : D.numComponentsB = 1) (o : D.Orientation) :
    ∃ Q : ℤ[T;T⁻¹], jones D o =
      1 + (T 2 - 1) ^ 2 * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit Q := by
  obtain ⟨W, hW⟩ := exists_eval₂_eq_jonesSum h hk o
  replace hW : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit W = jones D o := hW
  obtain ⟨a, b, Q, hQ⟩ := exists_eq_add_sq_mul W
  have hT2 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit (T 1) = T 2 := by
    rw [eval₂_T, zpow_one, IsUnit.unit_spec]
  have key : jones D o = (a : ℤ[T;T⁻¹]) + (b : ℤ[T;T⁻¹]) * (T 2 - 1) +
      (T 2 - 1) ^ 2 * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 2).unit Q := by
    rw [← hW, hQ]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, hT2, eq_intCast, map_intCast]
  have ha : a = 1 := by
    have h1 := congrArg (eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)) key
    rw [eval₂_jones, jonesAt_one D o (by omega), hk] at h1
    simpa using h1.symm
  have hb : b = 0 := by
    have h2 := congrArg
      (fun p => (eval₂ (Int.castRingHom (DualNumber ℤ)) dualUnit p).snd) key
    have hsum := two_mul_sum_coeff_jones D o (by omega)
    rw [Finset.sum_eq_zero (s := Finset.univ) (fun v _ =>
      if_pos (D.circleSetoid_of_numComponents_eq_one hk (v, 0) (v, 1))), mul_zero,
      ← snd_eval₂_dualUnit] at hsum
    have hf : TrivSqZeroExt.fst (dualUnit : DualNumber ℤ) = 1 := by simp [dualUnit]
    have hs : TrivSqZeroExt.snd (dualUnit : DualNumber ℤ) = 1 := by simp [dualUnit]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_intCast] at h2
    simp [hf, hs] at h2
    omega
  refine ⟨Q, ?_⟩
  rw [key, ha, hb]
  simp

/-- The value at `i` of a Laurent polynomial with integer coefficients is a Gaussian integer
`α + β * i`, and its value at `-1` is an integer with the parity of `α + β`. -/
theorem exists_eval₂_I_eq (Q : ℤ[T;T⁻¹]) (u v : ℂˣ) (hu : (u : ℂ) = Complex.I)
    (hv : (v : ℂ) = -1) :
    ∃ α β γ : ℤ, eval₂ (Int.castRingHom ℂ) u Q = α + β * Complex.I ∧
      eval₂ (Int.castRingHom ℂ) v Q = α + β + 2 * γ := by
  have hu' : ((u⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_inv_eq_inv_val, hu, Complex.inv_I]
  have hv' : ((v⁻¹ : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_inv_eq_inv_val, hv, inv_neg_one]
  induction Q using LaurentPolynomial.induction_on with
  | h_C a => exact ⟨a, 0, 0, by simp, by simp⟩
  | h_add hp hq =>
    obtain ⟨α, β, γ, h1, h2⟩ := hp
    obtain ⟨α', β', γ', h1', h2'⟩ := hq
    refine ⟨α + α', β + β', γ + γ', ?_, ?_⟩
    · rw [map_add, h1, h1']
      push_cast
      ring
    · rw [map_add, h2, h2']
      push_cast
      ring
  | h_C_mul_T n a ih =>
    obtain ⟨α, β, γ, h1, h2⟩ := ih
    refine ⟨-β, α, -α - γ, ?_, ?_⟩
    · rw [T_add, ← mul_assoc, map_mul, h1, eval₂_T, zpow_one, hu]
      push_cast
      linear_combination (β : ℂ) * Complex.I_mul_I
    · rw [T_add, ← mul_assoc, map_mul, h2, eval₂_T, zpow_one, hv]
      push_cast
      ring
  | h_C_mul_T_Z n a ih =>
    obtain ⟨α, β, γ, h1, h2⟩ := ih
    refine ⟨β, -α, -β - γ, ?_, ?_⟩
    · rw [sub_eq_add_neg (-(n : ℤ)) 1, T_add, ← mul_assoc, map_mul, h1, eval₂_T, zpow_neg,
        zpow_one, hu']
      push_cast
      linear_combination (-(β : ℂ)) * Complex.I_mul_I
    · rw [sub_eq_add_neg (-(n : ℤ)) 1, T_add, ← mul_assoc, map_mul, h2, eval₂_T, zpow_neg,
        zpow_one, hv']
      push_cast
      ring

/-- **The Jones polynomial of a knot diagram at `t = i`.**  Let `D` be a planar oriented code
with one component, `x` a complex number with `x ^ 2 = i` and `y` one with `y ^ 2 = -1`.  The
value of the Jones state sum at `t ^ (1 / 2) = y`, that is at `t = -1`, is an integer `m`.  If the
value at `t ^ (1 / 2) = x`, that is at `t = i`, has absolute value at most `1`, then it is `χ₈ m`:
it is `1` when `m` is `±1` modulo `8` and `-1` when `m` is `±3` modulo `8`. -/
theorem jonesAt_sq_eq_I_of_norm_le_one {D : PD} (h : D.IsPlanar) (hk : D.numComponentsB = 1)
    (o : D.Orientation) (x y : ℂˣ) (hx : (x : ℂ) ^ 2 = Complex.I) (hy : (y : ℂ) ^ 2 = -1)
    (hnorm : ‖jonesAt x D o‖ ≤ 1) :
    ∃ m : ℤ, jonesAt y D o = m ∧ jonesAt x D o = ((ZMod.χ₈ (m : ZMod 8) : ℤ) : ℂ) := by
  obtain ⟨Q, hQ⟩ := jones_eq_one_add_of_numComponents_eq_one h hk o
  have hval : ∀ u : ℂˣ, jonesAt u D o =
      1 + ((u : ℂ) ^ 2 - 1) ^ 2 * eval₂ (Int.castRingHom ℂ) (u ^ 2) Q := by
    intro u
    rw [← eval₂_jones (Int.castRingHom ℂ), hQ, map_add, map_one, map_mul, map_pow, map_sub,
      map_one, eval₂_T, eval₂_eval₂_unit_T_two, zpow_ofNat, Units.val_pow_eq_pow_val]
  have hxu : ((x ^ 2 : ℂˣ) : ℂ) = Complex.I := by rw [Units.val_pow_eq_pow_val, hx]
  have hyu : ((y ^ 2 : ℂˣ) : ℂ) = -1 := by rw [Units.val_pow_eq_pow_val, hy]
  obtain ⟨α, β, γ, h1, h2⟩ := exists_eval₂_I_eq Q (x ^ 2) (y ^ 2) hxu hyu
  have hVx : jonesAt x D o = ((1 + 2 * β : ℤ) : ℝ) + ((-2 * α : ℤ) : ℝ) * Complex.I := by
    rw [hval x, h1, hx]
    push_cast
    linear_combination ((α : ℂ) + (β : ℂ) * Complex.I - 2 * (β : ℂ)) * Complex.I_mul_I
  have hVy : jonesAt y D o = ((1 + 4 * (α + β + 2 * γ) : ℤ) : ℂ) := by
    rw [hval y, h2, hy]
    push_cast
    ring
  rw [hVx, Complex.norm_add_mul_I, Real.sqrt_le_iff] at hnorm
  have hint : (1 + 2 * β) ^ 2 + (-2 * α) ^ 2 ≤ 1 := by
    have h3 := hnorm.2
    rw [one_pow] at h3
    exact_mod_cast h3
  have hα : α = 0 := by
    by_contra hne
    have : 1 ≤ α ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    nlinarith [sq_nonneg (1 + 2 * β)]
  subst hα
  have hβ : β = 0 ∨ β = -1 := by
    have hb : β * (β + 1) ≤ 0 := by nlinarith
    have h0 : -1 ≤ β := by nlinarith
    have h1 : β ≤ 0 := by nlinarith
    omega
  refine ⟨1 + 4 * (0 + β + 2 * γ), hVy, ?_⟩
  rw [hVx]
  rcases hβ with rfl | rfl
  · have hm : ((1 + 4 * (0 + 0 + 2 * γ) : ℤ) : ZMod 8) = 1 := by
      have : (1 + 4 * (0 + 0 + 2 * γ) : ℤ) = 1 + 8 * γ := by ring
      rw [this]
      push_cast
      rw [show ((8 : ZMod 8)) = 0 from by decide]
      ring
    rw [hm]
    have : ZMod.χ₈ (1 : ZMod 8) = 1 := by decide
    rw [this]
    simp
  · have hm : ((1 + 4 * (0 + -1 + 2 * γ) : ℤ) : ZMod 8) = 5 := by
      have : (1 + 4 * (0 + -1 + 2 * γ) : ℤ) = 5 + 8 * (γ - 1) := by ring
      rw [this]
      push_cast
      rw [show ((8 : ZMod 8)) = 0 from by decide]
      ring
    rw [hm]
    have : ZMod.χ₈ (5 : ZMod 8) = -1 := by decide
    rw [this]
    simp

end LinkPoly
