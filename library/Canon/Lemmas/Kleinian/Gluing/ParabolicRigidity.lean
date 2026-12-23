/-
Parabolic maps that preserve a quadratic differential near their fixed points.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Rigidity at a parabolic fixed point

A parabolic map with a finite fixed point `x` is `x + w / (c w + 1)` in the coordinate
`w = z - x`.  A quadratic differential that is holomorphic at `x` and that such a map pulls back
to a multiple of itself vanishes there identically.  A parabolic map that moves a point `z₀` very
little is, in the coordinates about `z₀` at a given scale, either close to the identity or has its
fixed point within that scale of `z₀`.  Hence, where a differential is preserved, it is close to
the identity.

## Main results

* `Kleinian.Gluing.eventually_eq_zero_of_pullback_parabolic`: the rigidity.
* `Kleinian.Gluing.norm_fixedPoint_lt_or_norm_sub_one_le`: the dichotomy.
-/

open Filter Topology
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The parabolic map with fixed point `x` and lower left entry `c`. -/
def parabolicMap (x c z : ℂ) : ℂ := x + (z - x) / (c * (z - x) + 1)

/-- A matrix of trace two with non-zero lower left entry `c` acts as `parabolicMap` at its fixed
point `(a - 1) / c`. -/
theorem parabolicMap_eq_div (g : SL(2, ℂ)) (htr : g 0 0 + g 1 1 = 2) (hc : g 1 0 ≠ 0) {z : ℂ}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    parabolicMap ((g 0 0 - 1) / g 1 0) (g 1 0) z =
      (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hden : g 1 0 * (z - (g 0 0 - 1) / g 1 0) + 1 = g 1 0 * z + g 1 1 := by
    rw [mul_sub, mul_div_cancel₀ _ hc]
    linear_combination htr.symm
  rw [parabolicMap, hden, eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz]
  field_simp
  linear_combination hdet - htr

/-- A quadratic differential holomorphic at the fixed point of a parabolic map which pulls it
back to a multiple of itself vanishes identically near that point. -/
theorem eventually_eq_zero_of_pullback_parabolic {φ : ℂ → ℂ} {x c t : ℂ} (hφ : AnalyticAt ℂ φ x)
    (hc : c ≠ 0)
    (hinv : ∀ᶠ z in 𝓝 x, φ (parabolicMap x c z) / (c * (z - x) + 1) ^ 4 = t * φ z) :
    ∀ᶠ z in 𝓝 x, φ z = 0 := by
  by_contra hne
  obtain ⟨m, h, hh, hh0, hφh⟩ := hφ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  set u : ℂ → ℂ := fun z => c * (z - x) + 1 with hu
  set M := parabolicMap x c with hM
  have hu1 : u x = 1 := by simp [hu]
  have hMx : M x = x := by simp [hM, parabolicMap]
  have hud : HasDerivAt u c x := by
    simpa [hu] using ((((hasDerivAt_id x).sub_const x).const_mul c).add_const 1)
  have hMd : HasDerivAt M 1 x := by
    have h1 := ((hasDerivAt_id x).sub_const x).div hud (by rw [hu1]; exact one_ne_zero)
    exact (h1.congr_deriv (by simp [hu1])).const_add x
  have hune : ∀ᶠ z in 𝓝 x, u z ≠ 0 :=
    hud.continuousAt.eventually_ne (by rw [hu1]; exact one_ne_zero)
  have hMlim : Tendsto M (𝓝 x) (𝓝 x) := by
    simpa only [hMx] using hMd.continuousAt.tendsto
  -- the regular parts satisfy a functional equation
  set L : ℂ → ℂ := fun z => h (M z) with hL
  set K : ℂ → ℂ := fun z => t * u z ^ (m + 4) * h z with hK
  have heq : ∀ᶠ z in 𝓝[≠] x, L z = K z := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hinv,
      eventually_nhdsWithin_of_eventually_nhds hφh,
      eventually_nhdsWithin_of_eventually_nhds (hMlim.eventually hφh),
      eventually_nhdsWithin_of_eventually_nhds hune, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
    have hw : z - x ≠ 0 := sub_ne_zero.2 h5
    have hMz : M z - x = (z - x) / u z := by simp [hM, parabolicMap, hu]
    rw [show φ (parabolicMap x c z) = φ (M z) from rfl, h3, h2, hMz, smul_eq_mul, smul_eq_mul,
      div_pow, show (c * (z - x) + 1) ^ 4 = u z ^ 4 from rfl] at h1
    rw [div_mul_eq_mul_div, div_div, ← pow_add, div_eq_iff (pow_ne_zero _ h4)] at h1
    refine mul_left_cancel₀ (pow_ne_zero m hw) (h1.trans ?_)
    simp only [hK]
    ring
  have hhd := hh.differentiableAt.hasDerivAt
  have hLd : HasDerivAt L (deriv h x * 1) x :=
    HasDerivAt.comp x (by rw [hMx]; exact hhd) hMd
  have hKd : HasDerivAt K
      (t * ((m + 4 : ℕ) * u x ^ (m + 4 - 1) * c) * h x + t * u x ^ (m + 4) * deriv h x) x :=
    ((hud.pow (m + 4)).const_mul t).mul hhd
  have hx : L x = K x := tendsto_nhds_unique_of_eventuallyEq
    (hLd.continuousAt.mono_left nhdsWithin_le_nhds) (hKd.continuousAt.mono_left nhdsWithin_le_nhds)
    heq
  have ht : t = 1 := by
    simp only [hL, hK, hMx, hu1, one_pow, mul_one] at hx
    exact mul_right_cancel₀ hh0 (by rw [one_mul]; exact hx.symm)
  have hall : L =ᶠ[𝓝 x] K := by
    rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
    exact ⟨heq, by simpa using hx⟩
  have hd := hall.deriv_eq
  rw [hLd.deriv, hKd.deriv, ht, hu1] at hd
  rw [one_pow, one_pow] at hd
  have hzero : ((m + 4 : ℕ) : ℂ) * c * h x = 0 := by linear_combination hd.symm
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hc) hh0 hzero

/-- A matrix of trace two whose upper right entry is small has, at a given scale, either its
fixed point near zero or all its entries near those of the identity. -/
theorem norm_fixedPoint_lt_or_norm_sub_one_le (g : SL(2, ℂ)) (htr : g 0 0 + g 1 1 = 2) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (g 1 0 ≠ 0 ∧ ‖(g 0 0 - 1) / g 1 0‖ < ρ) ∨
      ∀ i j, ‖(g.val - 1) i j‖ ≤ ‖g 0 1‖ * (1 + 1 / ρ + 1 / ρ ^ 2) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hsq : ‖g 0 0 - 1‖ ^ 2 = ‖g 0 1‖ * ‖g 1 0‖ := by
    rw [← norm_pow, ← norm_mul, ← norm_neg (g 0 1 * g 1 0)]
    congr 1
    linear_combination g 0 0 * htr - hdet
  by_cases hfix : g 1 0 ≠ 0 ∧ ‖(g 0 0 - 1) / g 1 0‖ < ρ
  · exact Or.inl hfix
  right
  have hcb : ‖g 1 0‖ * ρ ^ 2 ≤ ‖g 0 1‖ := by
    by_cases hc : g 1 0 = 0
    · simp [hc]
    have h1 : ρ * ‖g 1 0‖ ≤ ‖g 0 0 - 1‖ := by
      have := not_lt.1 fun h => hfix ⟨hc, h⟩
      rwa [norm_div, le_div_iff₀ (norm_pos_iff.2 hc)] at this
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hsq, mul_pow, sq ‖g 1 0‖, ← mul_assoc] at h2
    rw [mul_comm]
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 hc)
  have ha : ‖g 0 0 - 1‖ * ρ ≤ ‖g 0 1‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, hsq, mul_assoc, sq ‖g 0 1‖]
    exact mul_le_mul_of_nonneg_left hcb (norm_nonneg _)
  have hC : 0 ≤ 1 / ρ ∧ 0 ≤ 1 / ρ ^ 2 := ⟨by positivity, by positivity⟩
  have hA : ‖g 0 0 - 1‖ ≤ ‖g 0 1‖ * (1 + 1 / ρ + 1 / ρ ^ 2) := by
    refine ((le_div_iff₀ hρ).2 ha).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using hA
  · simpa using le_mul_of_one_le_right (norm_nonneg (g 0 1)) (by linarith : (1 : ℝ) ≤ 1 + 1 / ρ + 1 / ρ ^ 2)
  · refine le_trans (le_of_eq (by simp)) ((((le_div_iff₀ (by positivity)).2 hcb)).trans ?_)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  · refine le_trans (le_of_eq ?_) hA
    rw [← norm_neg (g 0 0 - 1)]
    simp [show g 1 1 = 2 - g 0 0 by linear_combination htr]
    ring_nf

end Kleinian.Gluing
