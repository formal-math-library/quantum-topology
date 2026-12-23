/-
Holomorphic functions of small growth on the strip.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.BoundaryValues

/-!
# Real functions of small growth on the strip

A holomorphic function on a strip of width one that is real on the edges is constant if it grows
less than `exp (π |t|)` at the ends.

## Main results

* `SeidelSmith.exists_eq_ofReal_of_growth`
-/

open Complex Filter Set
open scoped Topology

namespace SeidelSmith

/-- **A function of small growth** on the strip that is real on the edges is constant. -/
theorem exists_eq_ofReal_of_growth {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (re ⁻¹' Ioo 0 1))
    (hr : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (g z).im = 0) {B c : ℝ} (hc : c < Real.pi)
    (hle : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖g z‖ ≤ B * Real.exp (c * |z.im|)) :
    ∃ r : ℝ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → g z = r := by
  have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc 0 1 := by
    rw [closure_preimage_re, closure_Ioo zero_ne_one]
  have hexp : ∀ e : ℂ, e.re = 0 → ‖e‖ = 1 → ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (e * g z).re ≤ 0 := by
    intro e he he1 z hz
    have hedge : ∀ w : ℂ, w.re = 0 ∨ w.re = 1 → ‖exp (e * g w)‖ ≤ 1 := fun w hw => by
      simp [norm_exp, he, hr w hw]
    have h := PhragmenLindelof.vertical_strip (f := fun z => exp (e * g z)) (C := 1)
      ⟨((differentiableOn_const e).mul hg.1).cexp,
        continuous_exp.comp_continuousOn (continuousOn_const.mul hg.2)⟩
      ⟨c, by simpa using hc, B, ?_⟩ (fun w hw => hedge w (.inl hw)) (fun w hw => hedge w (.inr hw))
      hz.1 hz.2
    · rwa [norm_exp, Real.exp_le_one_iff] at h
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
      rw [one_mul, Real.norm_eq_abs, Real.abs_exp, norm_exp, Real.exp_le_exp]
      exact (re_le_norm _).trans (by rw [norm_mul, he1, one_mul]; exact hle w hw)
  have him : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (g z).im = 0 := fun z hz => by
    have h1 := hexp I (by simp) (by simp) z hz
    have h2 := hexp (-I) (by simp) (by simp) z hz
    simp only [mul_re, neg_re, neg_im, I_re, I_im] at h1 h2
    linarith
  have hU : IsOpen (re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage continuous_re
  have h1 : (2⁻¹ : ℂ) ∈ re ⁻¹' Ioo (0 : ℝ) 1 := by norm_num
  have h2 : EqOn g (fun _ => g 2⁻¹) (re ⁻¹' Ioo 0 1) := fun z hz =>
    eq_of_im_eq_zero hU ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm) hg.1
      (fun w hw => him w (Ioo_subset_Icc_self hw)) hz h1
  refine ⟨(g 2⁻¹).re, fun z hz => ?_⟩
  have h3 := h2.of_subset_closure hg.2 continuousOn_const subset_closure subset_rfl
  rw [hcl] at h3
  rw [h3 hz]
  exact Complex.ext rfl (by simpa using him _ (Ioo_subset_Icc_self h1))

end SeidelSmith
