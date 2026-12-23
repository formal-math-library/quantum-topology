import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.BoundaryValues

/-!
# Holomorphic functions on the strip of slow growth

A holomorphic function on the strip that is real on the edges is constant, if it grows more slowly
than the exponential of `π` times the height; so is one without zeros that has modulus one on the
edges.

## Main results

* `FurtherNotions.AbouzaidSmith.Sphere.exists_eq_of_im_eq_zero_on_edges`
* `FurtherNotions.AbouzaidSmith.Sphere.exists_eq_of_norm_eq_one_on_edges`
-/

open Set Filter Complex
open scoped Topology

namespace FurtherNotions.AbouzaidSmith.Sphere

variable {g h : ℂ → ℂ} {B c : ℝ}

/-- The principle of Phragmén and Lindelöf for the strip of width one. -/
theorem norm_le_one_of_edges (hg : DiffContOnCl ℂ g (re ⁻¹' Ioo 0 1)) (hc : c < Real.pi)
    (hB : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖g z‖ ≤ Real.exp (B * Real.exp (c * |z.im|)))
    (h1 : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ‖g z‖ ≤ 1) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    ‖g z‖ ≤ 1 := by
  refine PhragmenLindelof.vertical_strip hg ⟨c, by simpa using hc, B, ?_⟩ (fun w hw => h1 w (.inl hw))
    (fun w hw => h1 w (.inr hw)) hz.1 hz.2
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  rw [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact hB w hw

/-- **A function of slow growth that is real on the edges** is constant. -/
theorem exists_eq_of_im_eq_zero_on_edges (hg : DiffContOnCl ℂ g (re ⁻¹' Ioo 0 1)) (hc : c < Real.pi)
    (hB : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖g z‖ ≤ B * Real.exp (c * |z.im|))
    (hr : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (g z).im = 0) :
    ∃ a : ℝ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → g z = a := by
  have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hle : ∀ b : ℂ, ‖b‖ = 1 → b.re = 0 → ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (b * g z).re ≤ 0 := by
    intro b hb hb0 z hz
    have h := norm_le_one_of_edges (g := fun z => exp (b * g z)) (B := B) (c := c)
      ⟨((differentiableOn_const b).mul hg.1).cexp,
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hg.2)⟩ hc (fun w hw => ?_)
      (fun w hw => by simp [Complex.norm_exp, hb0, hr w hw]) hz
    · rwa [Complex.norm_exp, Real.exp_le_one_iff] at h
    · rw [Complex.norm_exp, Real.exp_le_exp]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hb, one_mul]
      exact hB w hw
  have him : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → (g z).im = 0 := fun z hz => by
    have h1 := hle I (by simp) (by simp) z hz
    have h2 := hle (-I) (by simp) (by simp) z hz
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2
    linarith
  have hU : IsOpen (re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage Complex.continuous_re
  have h2 : (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h3 : EqOn g (fun _ => g (1 / 2)) (re ⁻¹' Ioo 0 1) := fun z hz =>
    SeidelSmith.eq_of_im_eq_zero hU ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm) hg.1
      (fun w hw => him w (Ioo_subset_Icc_self hw)) hz h2
  have h4 := h3.of_subset_closure hg.2 continuousOn_const subset_closure subset_rfl
  rw [hcl] at h4
  exact ⟨(g (1 / 2)).re, fun z hz => (h4 hz).trans
    (Complex.ext rfl (him _ (Ioo_subset_Icc_self h2)))⟩

/-- **A function without zeros that has modulus one on the edges** is constant, if it and its inverse
grow slowly. -/
theorem exists_eq_of_norm_eq_one_on_edges (hg : DiffContOnCl ℂ g (re ⁻¹' Ioo 0 1))
    (hh : DiffContOnCl ℂ h (re ⁻¹' Ioo 0 1)) (hgh : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → g z * h z = 1)
    (hB : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖g z‖ ≤ B * Real.exp (c * |z.im|))
    (hB' : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖h z‖ ≤ B * Real.exp (c * |z.im|))
    (h1 : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ‖g z‖ = 1) :
    ∃ a : Circle, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → g z = a := by
  have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hexp (t : ℝ) : B * Real.exp (c * |t|) ≤ Real.exp ((|B| + |c|) * Real.exp (1 * |t|)) := by
    have h2 : |B| ≤ Real.exp |B| := (lt_add_one _).le.trans (Real.add_one_le_exp _)
    have h3 : |t| ≤ Real.exp |t| := (lt_add_one _).le.trans (Real.add_one_le_exp _)
    have h4 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    refine (mul_le_mul_of_nonneg_right ((le_abs_self B).trans h2) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, one_mul, add_mul]
    refine add_le_add (le_mul_of_one_le_right (abs_nonneg B) h4) ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg t)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg c))
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have h2 : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → ‖g z‖ = 1 := fun z hz => by
    have hz1 := norm_le_one_of_edges hg hpi (fun w hw => (hB w hw).trans (hexp _))
      (fun w hw => (h1 w hw).le) hz
    have hz2 := norm_le_one_of_edges hh hpi (fun w hw => (hB' w hw).trans (hexp _))
      (fun w hw => by
        have h3 := congrArg norm (hgh w (by rcases hw with h | h <;> simp [h]))
        rw [norm_mul, h1 w hw, one_mul, norm_one] at h3
        exact h3.le) hz
    have h3 := congrArg norm (hgh z hz)
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg (g z), norm_nonneg (h z)]
  have hU : IsOpen (re ⁻¹' Ioo (0 : ℝ) 1) := isOpen_Ioo.preimage Complex.continuous_re
  have h3 : (1 / 2 : ℂ).re ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h4 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm).isPreconnected hU hg.1 h3 fun w hw =>
      ((h2 w (Ioo_subset_Icc_self hw)).trans (h2 _ (Ioo_subset_Icc_self h3)).symm).le
  have h5 := h4.of_subset_closure hg.2 continuousOn_const subset_closure subset_rfl
  rw [hcl] at h5
  exact ⟨⟨g (1 / 2), mem_sphere_zero_iff_norm.2 (h2 _ (Ioo_subset_Icc_self h3))⟩, fun z hz => h5 hz⟩

end FurtherNotions.AbouzaidSmith.Sphere
