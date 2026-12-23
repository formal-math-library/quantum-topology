/-
An isotopy of a square with a hole that empties the part away from the sides.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pushing a square with a hole to its sides

An isotopy of a square, with support off a disc about the centre, pushes the points of the square
off a larger disc as near to the sides as we please, and commutes with the half turn.

## Main results

* `FurtherProofs.FloerNaturality.exists_blowUp`: the isotopy.

Route: move radially by a small factor, cut off near the sides and near the centre, many times.
-/

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Topology

namespace FurtherProofs.FloerNaturality

/-- **Pushing to the sides.**  An isotopy with support off the disc of radius `r` pushes the points
off the disc of radius `R` into the strips along the sides of the square. -/
theorem exists_blowUp {a b r R : ℝ} (hab : a < b) (hr : 0 < r) (hrR : r < R) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily {z | r < ‖z‖ ∧ |z.re| < b ∧ |z.im| < b} Θ ∧
      (∀ t z, Θ t (-z) = -Θ t z) ∧
      ∀ z, R ≤ ‖z‖ → a < |(Θ 1 z).re| ∨ a < |(Θ 1 z).im| := by
  set O : Set ℂ := {z | r < ‖z‖ ∧ |z.re| < b ∧ |z.im| < b}
  set K : Set ℂ := {z | R ≤ ‖z‖ ∧ |z.re| ≤ a ∧ |z.im| ≤ a}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hKc : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hnorm : ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ a → ‖z‖ ≤ 2 * a := fun z h1 h2 =>
    (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (2 * a)).of_isClosed_subset hKc
    fun z hz => mem_closedBall_zero_iff.2 (hnorm z hz.2.1 hz.2.2)
  have hKO : K ⊆ O := fun z hz => ⟨hrR.trans_le hz.1, hz.2.1.trans_lt hab, hz.2.2.trans_lt hab⟩
  -- an even cut-off
  obtain ⟨χ₀, hχ₀, hχ₀r, hχ₀1, C, hC, hCO, hχ₀0⟩ := exists_contDiff_eq_one_near hK hO hKO
  set χ : ℂ → ℝ := fun z => (χ₀ z + χ₀ (-z)) / 2
  have hχ : ContDiff ℝ ∞ χ := (hχ₀.add (hχ₀.comp contDiff_neg)).div_const 2
  have hχe : ∀ z, χ (-z) = χ z := fun z => by simp only [χ, neg_neg, add_comm]
  have hχ0 : ∀ z, 0 ≤ χ z := fun z => by
    have h1 := (hχ₀r z).1
    have h2 := (hχ₀r (-z)).1
    positivity
  have hχ1 : ∀ z ∈ K, χ z = 1 := fun z hz => by
    have h : -z ∈ K := by simpa [K] using hz
    show (χ₀ z + χ₀ (-z)) / 2 = 1
    rw [hχ₀1.self_of_nhdsSet z hz, hχ₀1.self_of_nhdsSet _ h]
    norm_num
  have hCn : C ∪ Neg.neg '' C ⊆ O := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hCO hz
    · simpa [O] using hCO hw
  -- one step
  obtain ⟨δ, hδ, hfam⟩ := exists_forall_isSupportedFamily_add (P := ℝ)
    (G := fun q z => (q * χ z) • z)
    ((contDiff_fst.mul (hχ.comp contDiff_snd)).smul contDiff_snd) (fun z => by simp)
    (hC.union (hC.image continuous_neg)) hCn fun q z hz => by
      have h1 := hχ₀0 z fun h => hz (Or.inl h)
      have h2 := hχ₀0 (-z) fun h => hz (Or.inr ⟨-z, h, neg_neg z⟩)
      simp [χ, h1, h2]
  set σ : ℝ → ℝ := fun t => δ / 2 * Real.sin t
  have hψ : IsSupportedFamily O fun t z => z + (σ t * χ z) • z := by
    refine hfam σ (contDiff_const.mul Real.contDiff_sin) (by simp [σ]) fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith [Real.abs_sin_le_one t]
  set k := σ 1
  have hk : 0 < k := mul_pos (half_pos hδ) (Real.sin_pos_of_pos_of_le_one one_pos le_rfl)
  -- many steps
  have hsteps : ∀ n : ℕ, ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧ (∀ t z, Θ t (-z) = -Θ t z) ∧
      ∀ z, R ≤ ‖z‖ → R ≤ ‖Θ 1 z‖ ∧
        ((a < |(Θ 1 z).re| ∨ a < |(Θ 1 z).im|) ∨ (1 + k) ^ n * R ≤ ‖Θ 1 z‖) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ z => z, .refl O, fun _ _ => rfl, fun z hz =>
        ⟨hz, Or.inr (by rwa [pow_zero, one_mul])⟩⟩
    | succ n ih =>
      obtain ⟨Θ, hΘ, hodd, hout⟩ := ih
      refine ⟨_, hψ.comp hΘ, fun t z => ?_, fun z hz => ?_⟩
      · simp only [hodd, hχe, smul_neg, neg_add]
      · obtain ⟨h1, h2⟩ := hout z hz
        set y := Θ 1 z
        have e : y + (σ 1 * χ y) • y = (1 + k * χ y) • y := by rw [add_smul, one_smul]
        have hge : 1 ≤ 1 + k * χ y := by linarith [mul_nonneg hk.le (hχ0 y)]
        have habs : ∀ x : ℝ, |x| ≤ |(1 + k * χ y) * x| := fun x => by
          rw [abs_mul, abs_of_pos (one_pos.trans_le hge)]
          exact le_mul_of_one_le_left (abs_nonneg x) hge
        have hn : ‖(1 + k * χ y) • y‖ = (1 + k * χ y) * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hge)]
        simp only [e, hn, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        refine ⟨h1.trans (le_mul_of_one_le_left (norm_nonneg y) hge), ?_⟩
        by_cases hy : a < |y.re| ∨ a < |y.im|
        · exact Or.inl (hy.imp (fun h => h.trans_le (habs _)) fun h => h.trans_le (habs _))
        · push Not at hy
          right
          rw [hχ1 y ⟨h1, hy⟩, mul_one, pow_succ, mul_comm _ (1 + k), mul_assoc]
          exact mul_le_mul_of_nonneg_left (h2.resolve_left (by push Not; exact hy))
            (by positivity)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * a / R) (show 1 < 1 + k by linarith)
  obtain ⟨Θ, hΘ, hodd, hout⟩ := hsteps n
  refine ⟨Θ, hΘ, hodd, fun z hz => ?_⟩
  by_contra! h
  have h1 := (hout z hz).2.resolve_left (by push Not; exact h)
  rw [div_lt_iff₀ (hr.trans hrR)] at hn
  linarith [hnorm _ h.1 h.2]

end FurtherProofs.FloerNaturality

end
