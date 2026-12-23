/-
Horoballs inside horoballs, and continuous logarithms on connected sets.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Nested horoballs

A horoball that lies in another horoball has the same point at infinity. A set that lies in a
horoball and is mapped onto itself by a parabolic isometry has its horoballs about the fixed
point of this isometry.

* `Hyperbolic.lower_left_eq_zero_of_forall_one_lt_smul_t`: a matrix that maps the horoball of
  height one about `∞` into itself fixes `∞`.
* `Hyperbolic.lower_left_eq_zero_of_horoball_subset`: the coordinates of two nested horoballs
  differ by a matrix that fixes `∞`.
* `Hyperbolic.exists_forall_lt_t_smul_mem_horoball`: if a set between two horoballs is mapped
  onto itself by an isometry that is a translation in the coordinate `g₀`, the inner horoball
  contains the points of large height in this coordinate.
* `Hyperbolic.sub_eq_sub_of_exp_eq_exp`: two continuous logarithms of one function on a
  preconnected set differ by a constant.
-/

noncomputable section

namespace Hyperbolic

open Complex Matrix

/-- A matrix of `SL(2, ℂ)` whose Poincaré extension maps the horoball `{(z, t) | 1 < t}` into
itself is upper triangular: it fixes the point at infinity. -/
theorem lower_left_eq_zero_of_forall_one_lt_smul_t (k : SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ p : UpperHalfSpace, 1 < p.t → 1 < (k • p).t) : k 1 0 = 0 := by
  by_contra hc
  have hN : 0 < Complex.normSq (k 1 0) := Complex.normSq_pos.2 hc
  have hT : (1 : ℝ) < 1 + 1 / Complex.normSq (k 1 0) := by
    have := one_div_pos.2 hN
    linarith
  have h1 := h (UpperHalfSpace.mk (-(k 1 1) / k 1 0) (1 + 1 / Complex.normSq (k 1 0))
    (by linarith)) hT
  rw [Geodesic.smul_t] at h1
  simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at h1
  have e : k 1 0 * (-(k 1 1) / k 1 0) + k 1 1 = 0 := by
    field_simp
    ring
  rw [e, Complex.normSq_zero, zero_add, lt_div_iff₀ (by positivity)] at h1
  have h2 : 1 ≤ Complex.normSq (k 1 0) * (1 + 1 / Complex.normSq (k 1 0)) := by
    rw [mul_add, mul_one, mul_one_div_cancel hN.ne']
    linarith
  nlinarith

/-- If the horoball with coordinate `g` lies in the horoball with coordinate `g'`, the two
horoballs have the same point at infinity: the matrix `g'⁻¹ * g` is upper triangular. -/
theorem lower_left_eq_zero_of_horoball_subset {g g' : SpecialLinearGroup (Fin 2) ℂ}
    (h : horoball g ⊆ horoball g') : (g'⁻¹ * g) 1 0 = 0 := by
  refine lower_left_eq_zero_of_forall_one_lt_smul_t _ fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ := h ⟨p, hp, rfl⟩
  have hqp' : g' • q = g • p := hqp
  have e : (g'⁻¹ * g) • p = q := by
    rw [mul_smul, ← hqp', inv_smul_smul]
  rw [e]
  exact hq

/-- If all the translates of a point by the multiples of a nonzero complex number `a`, taken in
the coordinate `g₀`, lie in the horoball with coordinate `g₁`, then the point at infinity of this
horoball is the one of the coordinate `g₀`: the matrix `g₁⁻¹ * g₀` is upper triangular. -/
theorem lower_left_eq_zero_of_forall_shift_mem_horoball {g₀ g₁ : SpecialLinearGroup (Fin 2) ℂ}
    {a : ℂ} (ha : a ≠ 0) {y : UpperHalfSpace}
    (h : ∀ n : ℕ, g₀ • UpperHalfSpace.shift (n * a) y ∈ horoball g₁) : (g₁⁻¹ * g₀) 1 0 = 0 := by
  by_contra hc
  set k := g₁⁻¹ * g₀ with hk
  have hA : 0 < ‖k 1 0 * a‖ := norm_pos_iff.2 (mul_ne_zero hc ha)
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖k 1 0 * y.z + k 1 1‖ + y.t + 1) / ‖k 1 0 * a‖)
  rw [div_lt_iff₀ hA] at hn
  obtain ⟨q, hq, hqp⟩ := h n
  have hqp' : g₁ • q = g₀ • UpperHalfSpace.shift (n * a) y := hqp
  have e : k • UpperHalfSpace.shift (n * a) y = q := by
    rw [hk, mul_smul, ← hqp', inv_smul_smul]
  have hq' : 1 < (k • UpperHalfSpace.shift (n * a) y).t := by
    rw [e]
    exact hq
  rw [Geodesic.smul_t] at hq'
  have hz : (UpperHalfSpace.shift (n * a) y).z = y.z + n * a := rfl
  have ht : (UpperHalfSpace.shift (n * a) y).t = y.t := rfl
  rw [hz, ht] at hq'
  have hy := y.t_pos
  have hD : 0 < Complex.normSq (k 1 0 * (y.z + n * a) + k 1 1) +
      Complex.normSq (k 1 0) * y.t ^ 2 := by
    have h1 := Complex.normSq_nonneg (k 1 0 * (y.z + n * a) + k 1 1)
    have h2 : 0 < Complex.normSq (k 1 0) := Complex.normSq_pos.2 hc
    positivity
  rw [lt_div_iff₀ hD, one_mul] at hq'
  have h3 : Complex.normSq (k 1 0 * (y.z + n * a) + k 1 1) < y.t := by
    have h2 := Complex.normSq_nonneg (k 1 0)
    nlinarith [mul_nonneg h2 (sq_nonneg y.t)]
  have h4 : k 1 0 * (y.z + n * a) + k 1 1 = (n : ℂ) * (k 1 0 * a) + (k 1 0 * y.z + k 1 1) := by
    ring
  have h5 : (n : ℝ) * ‖k 1 0 * a‖ - ‖k 1 0 * y.z + k 1 1‖ ≤
      ‖k 1 0 * (y.z + n * a) + k 1 1‖ := by
    rw [h4]
    have h6 := norm_sub_norm_le ((n : ℂ) * (k 1 0 * a)) (-(k 1 0 * y.z + k 1 1))
    rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_natCast] at h6
    exact h6
  have h7 : y.t + 1 < ‖k 1 0 * (y.z + n * a) + k 1 1‖ := by linarith
  rw [Complex.normSq_eq_norm_sq] at h3
  nlinarith

/-- Let `N` be a set between the horoballs with coordinates `g₂` and `g₁` that is mapped onto
itself by an isometry `m` which, in the coordinate `g₀`, is the translation by a nonzero complex
number. Then the inner horoball is a horoball about the fixed point of `m`: it contains all the
points whose height in the coordinate `g₀` is large. -/
theorem exists_forall_lt_t_smul_mem_horoball {m : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g₀ g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ} {a : ℂ} (ha : a ≠ 0)
    (hm : ∀ p, m (g₀ • p) = g₀ • UpperHalfSpace.shift a p) {N : Set UpperHalfSpace}
    (h2 : horoball g₂ ⊆ N) (h1 : N ⊆ horoball g₁) (hN : m '' N = N) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ p : UpperHalfSpace, T < p.t → g₀ • p ∈ horoball g₂ := by
  obtain ⟨x, hx⟩ := horoball_nonempty g₂
  have hy : ∀ n : ℕ, g₀ • UpperHalfSpace.shift (n * a) (g₀⁻¹ • x) ∈ N := by
    intro n
    induction n with
    | zero =>
      have e : UpperHalfSpace.shift (((0 : ℕ) : ℂ) * a) (g₀⁻¹ • x) = g₀⁻¹ • x :=
        UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl
      rw [e, smul_inv_smul]
      exact h2 hx
    | succ n ih =>
      have e : UpperHalfSpace.shift (((n + 1 : ℕ) : ℂ) * a) (g₀⁻¹ • x) =
          UpperHalfSpace.shift a (UpperHalfSpace.shift (n * a) (g₀⁻¹ • x)) :=
        UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]; ring) rfl
      rw [e, ← hm, ← hN]
      exact Set.mem_image_of_mem _ ih
  have c1 := lower_left_eq_zero_of_forall_shift_mem_horoball ha fun n => h1 (hy n)
  have c2 := lower_left_eq_zero_of_horoball_subset (h2.trans h1)
  have c3 : (g₂⁻¹ * g₀) 1 0 = 0 := by
    have e : g₂⁻¹ * g₀ = (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * g₀) := by group
    rw [e, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c1,
      inv_lower_left_eq_zero _ c2]
    ring
  have hd := diag_mul_eq_one_of_lower_left_eq_zero _ c3
  have hpos : 0 < Complex.normSq ((g₂⁻¹ * g₀) 0 0) := by
    apply Complex.normSq_pos.2
    intro h0
    rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  refine ⟨1 / Complex.normSq ((g₂⁻¹ * g₀) 0 0), (one_div_pos.2 hpos).le, fun p hp => ?_⟩
  refine ⟨(g₂⁻¹ * g₀) • p, ?_, ?_⟩
  · show 1 < ((g₂⁻¹ * g₀) • p).t
    rw [smul_t_of_lower_left_eq_zero _ c3]
    rw [div_lt_iff₀ hpos] at hp
    linarith
  · show g₂ • (g₂⁻¹ * g₀) • p = g₀ • p
    rw [mul_smul, smul_inv_smul]

/-- Two continuous logarithms of the same function on a preconnected set differ by a constant. -/
theorem sub_eq_sub_of_exp_eq_exp {α : Type*} [TopologicalSpace α] {B : Set α}
    (hB : IsPreconnected B) {ζ ζ' : α → ℂ} (hc : ContinuousOn ζ B) (hc' : ContinuousOn ζ' B)
    (he : ∀ p ∈ B, exp (ζ p) = exp (ζ' p)) {p q : α} (hp : p ∈ B) (hq : q ∈ B) :
    ζ p - ζ' p = ζ q - ζ' q := by
  have hint : ∀ x ∈ B, ∃ n : ℤ, ζ x - ζ' x = n * (2 * Real.pi * I) := by
    intro x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he x hx)
    exact ⟨n, by rw [hn]; ring⟩
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hf : ContinuousOn (fun x => ((ζ x - ζ' x) / (2 * Real.pi * I)).re) B :=
    Complex.continuous_re.comp_continuousOn ((hc.sub hc').div_const _)
  have hval : ∀ x ∈ B, ∃ n : ℤ, ζ x - ζ' x = n * (2 * Real.pi * I) ∧
      ((ζ x - ζ' x) / (2 * Real.pi * I)).re = n := by
    intro x hx
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, hn, ?_⟩
    rw [hn, mul_div_assoc, div_self hpi, mul_one, Complex.intCast_re]
  obtain ⟨n, hn, hn'⟩ := hval p hp
  obtain ⟨k, hk, hk'⟩ := hval q hq
  have key : ∀ {x y : α} {i j : ℤ}, x ∈ B → y ∈ B →
      ((ζ x - ζ' x) / (2 * Real.pi * I)).re = i → ((ζ y - ζ' y) / (2 * Real.pi * I)).re = j →
      ¬ i < j := by
    intro x y i j hx hy hi hj hij
    have hmem : (i : ℝ) + 1 / 2 ∈ Set.Icc ((ζ x - ζ' x) / (2 * Real.pi * I)).re
        ((ζ y - ζ' y) / (2 * Real.pi * I)).re := by
      rw [hi, hj]
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      constructor <;> linarith
    obtain ⟨z, hz, hz'⟩ := hB.intermediate_value hx hy hf hmem
    obtain ⟨c, -, hc⟩ := hval z hz
    have h1 : ((c : ℝ)) = i + 1 / 2 := hc.symm.trans hz'
    have h2 : (2 * (c - i) : ℤ) = 1 := by
      have : (2 * ((c : ℝ) - i)) = 1 := by linarith
      exact_mod_cast this
    omega
  have hnk : n = k := by
    rcases lt_trichotomy n k with h | h | h
    · exact absurd h (key hp hq hn' hk')
    · exact h
    · exact absurd h (key hq hp hk' hn')
  rw [hn, hk, hnk]

end Hyperbolic

end
