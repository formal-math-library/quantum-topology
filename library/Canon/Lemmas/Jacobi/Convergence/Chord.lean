/-
The chords of a closed curve divided by their parameter length.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divided chords

For a smooth curve `γ` the average velocity between the parameters `u` and `u + δ` is continuously
differentiable in `(u, δ)`.  For an embedded closed curve of period `2π` it is bounded away from
zero and from infinity for `|δ| ≤ π`.

## Main definitions

* `Jacobi.Convergence.chord`: the average velocity.

## Main results

* `Jacobi.Convergence.exists_chord_bounds`: the bounds.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Convergence

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The average velocity of `γ` between the parameters `p.1` and `p.1 + p.2`. -/
def chord (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ x in (0 : ℝ)..1, deriv γ (p.1 + x * p.2)

/-- The divided chord times the parameter length is the chord. -/
theorem smul_chord (hγ : ContDiff ℝ ∞ γ) (u δ : ℝ) :
    δ • chord γ (u, δ) = γ (u + δ) - γ u := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => γ (u + x * δ)) (δ • deriv γ (u + x * δ)) x := fun x =>
    ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).scomp x
      (((hasDerivAt_id x).mul_const δ).const_add u |>.congr_deriv (one_mul δ))
  have hd' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hc : Continuous fun x : ℝ => δ • deriv γ (u + x * δ) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h
  simpa [chord] using h

/-- The divided chord is continuously differentiable. -/
theorem contDiff_chord (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ 1 (chord γ) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have h := ParametricInterval.contDiffOn_integral (a := 0) (b := 1) (U := (univ : Set (ℝ × ℝ)))
    isOpen_univ (f := fun q : (ℝ × ℝ) × ℝ => deriv γ (q.1.1 + q.2 * q.1.2))
    (hd.comp (by fun_prop)).contDiffOn
  exact (contDiffOn_univ.1 h).of_le (by simp)

/-- The divided chord is periodic in the starting parameter. -/
theorem chord_add_period (hper : Function.Periodic γ (2 * Real.pi)) (u δ : ℝ) :
    chord γ (u + 2 * Real.pi, δ) = chord γ (u, δ) := by
  have hd : ∀ x, deriv γ (x + 2 * Real.pi) = deriv γ x := fun x => by
    rw [← deriv_comp_add_const, funext hper]
  unfold chord
  congr 1
  funext x
  rw [← hd (u + x * δ)]
  ring_nf

/-- For an embedded closed curve the divided chords of length at most `π` are bounded away from
zero and from infinity. -/
theorem exists_chord_bounds (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u δ, |δ| ≤ Real.pi → c ≤ ‖chord γ (u, δ)‖ ∧ c * ‖chord γ (u, δ)‖ ≤ 1 := by
  have hπ := Real.pi_pos
  set K : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(0, 0), ⟨le_refl _, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcont := (contDiff_chord hγ).continuous.norm
  obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨q', hq', hmax⟩ := hKc.exists_isMaxOn hne hcont.continuousOn
  have hpos : 0 < ‖chord γ q‖ := by
    obtain ⟨u, δ⟩ := q
    rw [norm_pos_iff]
    intro h0
    rcases eq_or_ne δ 0 with rfl | hδ
    · exact hγ' u (by simpa [chord] using h0)
    · have h := smul_chord hγ u δ
      rw [h0, smul_zero, eq_comm, sub_eq_zero] at h
      obtain ⟨k, hk⟩ := hinj _ _ h
      rw [add_sub_cancel_left] at hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hδ (by simpa using hk)
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2 : |δ| ≤ Real.pi := abs_le.2 hq.2
        rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h2
        nlinarith
  refine ⟨min ‖chord γ q‖ (‖chord γ q'‖ + 1)⁻¹, lt_min hpos (by positivity), fun u δ hδ => ?_⟩
  have hper' : Function.Periodic (fun v => chord γ (v, δ)) (2 * Real.pi) :=
    fun v => chord_add_period hper v δ
  obtain ⟨v, hv, he⟩ := hper'.exists_mem_Ico₀ (by positivity) u
  change chord γ (u, δ) = chord γ (v, δ) at he
  rw [he]
  have hmem : (v, δ) ∈ K := ⟨Ico_subset_Icc_self hv, abs_le.1 hδ⟩
  refine ⟨(min_le_left _ _).trans (hmin hmem), ?_⟩
  calc min ‖chord γ q‖ (‖chord γ q'‖ + 1)⁻¹ * ‖chord γ (v, δ)‖
      ≤ (‖chord γ q'‖ + 1)⁻¹ * (‖chord γ q'‖ + 1) :=
        mul_le_mul (min_le_right _ _) ((hmax hmem).trans (le_add_of_nonneg_right zero_le_one))
          (norm_nonneg _) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

end Jacobi.Convergence
