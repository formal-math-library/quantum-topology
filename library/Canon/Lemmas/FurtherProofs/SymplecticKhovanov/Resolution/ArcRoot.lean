/-
Square roots over families of arcs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Logarithm
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Square roots over families of arcs

The product of the differences from the two ends of an arc and from a third point that is not on it,
divided by `1 - u ^ 2` for a parameter `u` from `-1` to `1`, has no zero on the arc, and so a smooth
square root.

## Main results

* `SymplecticKhovanov.exists_chord`: the slopes of chords are smooth.
* `SymplecticKhovanov.exists_root`
-/

open Set MeasureTheory
open scoped ContDiff

namespace SymplecticKhovanov

variable {γ : ℝ × ℝ → ℂ}

/-- The slopes of the chords of a family of curves from a fixed point. -/
theorem exists_chord (hγ : ContDiff ℝ ∞ γ) (u₀ : ℝ) : ∃ h : ℝ × ℝ → ℂ, ContDiff ℝ ∞ h ∧
    (∀ s u, (u - u₀) * h (s, u) = γ (s, u) - γ (s, u₀)) ∧
      ∀ s, h (s, u₀) = deriv (fun u => γ (s, u)) u₀ := by
  have h1 : ContDiff ℝ ∞ fun x => fderiv ℝ γ x (0, 1) :=
    (hγ.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ∀ s u, HasDerivAt (fun u => γ (s, u)) (fderiv ℝ γ (s, u) (0, 1)) u := fun s u =>
    (hγ.differentiable (by simp) (s, u)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ γ (x.1, u₀ + t * (x.2 - u₀)) (0, 1),
    contDiff_intervalIntegral_of_contDiff (ψ := fun (x : ℝ × ℝ) t =>
      fderiv ℝ γ (x.1, u₀ + t * (x.2 - u₀)) (0, 1)) (h1.comp (f := fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1, u₀ + p.2 * (p.1.2 - u₀))) (by fun_prop)), fun s u => ?_, fun s => ?_⟩
  · have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => γ (s, u₀ + t * (u - u₀)))
        ((u - u₀ : ℝ) • fderiv ℝ γ (s, u₀ + t * (u - u₀)) (0, 1)) t := fun t =>
      (h2 s _).scomp t (by simpa using ((hasDerivAt_id t).mul_const (u - u₀)).const_add u₀)
    have h4 : Continuous fun t : ℝ => (u - u₀) • fderiv ℝ γ (s, u₀ + t * (u - u₀)) (0, 1) :=
      (h1.continuous.comp (f := fun t : ℝ => (s, u₀ + t * (u - u₀)))
        (by fun_prop)).const_smul (u - u₀)
    replace h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h3 t)
      (h4.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at h4
    simpa using h4
  · simp [(h2 s u₀).deriv]

/-- **Square roots over a family of arcs.**  The arcs are graphs over the intervals with the middle
derivative `ℓ s` and avoid the points `w s`. -/
theorem exists_root (hγ : ContDiff ℝ ∞ γ) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {ℓ : ℝ → ℝ}
    (hℓ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ℓ s)
    (hre : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, (γ (s, u)).re = (γ (s, 0)).re + ℓ s * u)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, γ (s, u) ≠ w s) :
    ∃ R : ℝ × ℝ → ℂ, ContDiff ℝ ∞ R ∧ (∀ x, R x ≠ 0) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ u ∈ Icc (-1 : ℝ) 1, R (s, u) ^ 2 * (1 - u ^ 2) =
        -((γ (s, u) - γ (s, -1)) * (γ (s, u) - γ (s, 1)) * (γ (s, u) - w s))) ∧
      R (s, -1) ^ 2 = deriv (fun u => γ (s, u)) (-1) * ((γ (s, 1) - γ (s, -1)) / 2) *
        (γ (s, -1) - w s) ∧
      R (s, 1) ^ 2 = (γ (s, 1) - γ (s, -1)) / 2 * deriv (fun u => γ (s, u)) 1 *
        (γ (s, 1) - w s) := by
  obtain ⟨m₀, hm₀, h0, h0'⟩ := exists_chord hγ (-1)
  obtain ⟨m₁, hm₁, h1, h1'⟩ := exists_chord hγ 1
  have key : ∀ {u₀ : ℝ} {m : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ m →
      (∀ s u, (u - u₀) * m (s, u) = γ (s, u) - γ (s, u₀)) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u,
        m (s, u) ≠ 0 := fun {u₀ m} hm h s hs u => by
    have h2 : (fun u => (m (s, u)).re) = fun _ => ℓ s := by
      refine Continuous.ext_on (dense_compl_singleton u₀) (Complex.continuous_re.comp
        (hm.continuous.comp (Continuous.prodMk_right s))) continuous_const fun u hu => ?_
      have h2 := congrArg Complex.re (h s u)
      rw [← Complex.ofReal_sub, Complex.re_ofReal_mul, Complex.sub_re, hre s hs, hre s hs u₀] at h2
      exact mul_left_cancel₀ (sub_ne_zero.2 hu) (h2.trans (by ring))
    intro h3
    have h4 := congrFun h2 u
    rw [h3] at h4
    exact (hℓ s hs).ne h4
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hs : StarConvex ℝ 0 (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((convex_Icc 0 1).prod (convex_Icc (-1) 1)).starConvex ⟨by simp, by simp⟩
  obtain ⟨g, hg, hg'⟩ := exists_contDiff_exp_eq hK hs (f := fun x => m₀ x * m₁ x * (γ x - w x.1))
    ((hm₀.mul hm₁).mul (hγ.sub (hw.comp contDiff_fst))) fun x hx =>
      mul_ne_zero (mul_ne_zero (key hm₀ h0 x.1 hx.1 x.2) (key hm₁ h1 x.1 hx.1 x.2))
        (sub_ne_zero.2 (hne x.1 hx.1 x.2 hx.2))
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, Complex.exp (g (s, u) / 2) ^ 2 =
      m₀ (s, u) * m₁ (s, u) * (γ (s, u) - w s) := fun s hs u hu => by
    rw [← Complex.exp_nat_mul, ← hg' (s, u) ⟨hs, hu⟩]
    congr 1
    push_cast
    ring
  refine ⟨fun x => Complex.exp (g x / 2), (hg.div_const 2).cexp, fun x => Complex.exp_ne_zero _,
    fun s hs => ⟨fun u hu => ?_, ?_, ?_⟩⟩
  · rw [hR s hs u hu, ← h0, ← h1]
    push_cast
    ring
  · have h2 := h1 s (-1)
    rw [hR s hs _ (by simp), h0']
    push_cast at h2
    linear_combination (-deriv (fun u => γ (s, u)) (-1) * (γ (s, -1) - w s) / 2) * h2
  · have h2 := h0 s 1
    rw [hR s hs _ (by simp), h1']
    push_cast at h2
    linear_combination (deriv (fun u => γ (s, u)) 1 * (γ (s, 1) - w s) / 2) * h2

end SymplecticKhovanov
