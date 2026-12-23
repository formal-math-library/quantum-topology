/-
Decay of functions on the strip with small Laplacians.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MaximumPrinciple

/-!
# Decay on the strip by the maximum principle

On a piece of the strip of width `π` let the Laplacian of a function and its values on the edges
decay exponentially with the distance from the ends.  Then so does the function, if the rate is at
most one third.

## Main result

* `KnotContact.Compactness.abs_le_of_abs_laplacian_le`
-/

open Set Filter Topology
open scoped ContDiff Laplacian

noncomputable section

namespace KnotContact.Compactness

/-- The Laplacian of a product of functions of the two coordinates. -/
private theorem laplacian_mul_re_im {f f' f'' g g' g'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (w : ℂ) :
    Δ (fun w : ℂ => f w.re * g w.im) w = f'' w.re * g w.im + f w.re * g'' w.im := by
  have h1 {f f' g g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
      (w : ℂ) : HasFDerivAt (fun w : ℂ => f w.re * g w.im)
        ((f' w.re * g w.im) • Complex.reCLM + (f w.re * g' w.im) • Complex.imCLM) w := by
    have h2 : HasFDerivAt (fun w : ℂ => f w.re) (f' w.re • Complex.reCLM) w :=
      (hf w.re).comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
    have h3 : HasFDerivAt (fun w : ℂ => g w.im) (g' w.im • Complex.imCLM) w :=
      (hg w.im).comp_hasFDerivAt w Complex.imCLM.hasFDerivAt
    refine (h2.mul h3).congr_fderiv ?_
    rw [smul_smul, smul_smul, add_comm, mul_comm (g w.im)]
  have h2 : fderiv ℝ (fun w : ℂ => f w.re * g w.im) = fun w : ℂ =>
      (f' w.re * g w.im) • Complex.reCLM + (f w.re * g' w.im) • Complex.imCLM :=
    funext fun w => (h1 hf hg w).fderiv
  have h3 := ((h1 hf' hg w).smul_const Complex.reCLM).fun_add
    ((h1 hf hg' w).smul_const Complex.imCLM)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, h2, h3.fderiv]
  simp

/-- **Decay on a piece of the strip.**  A function whose Laplacian and whose values on the edges
decay exponentially with the distance from the ends does so as well. -/
theorem abs_le_of_abs_laplacian_le {G : ℂ → ℝ} {a b δ A : ℝ} (hab : a < b) (hδ : |δ| ≤ 1 / 3)
    (hc : ContinuousOn G (Icc a b ×ℂ Icc 0 Real.pi))
    (hd : ContDiffOn ℝ 2 G (Ioo a b ×ℂ Ioo 0 Real.pi))
    (hΔ : ∀ w ∈ Ioo a b ×ℂ Ioo 0 Real.pi,
      |Δ G w| ≤ A * (Real.exp (-δ * (w.re - a)) + Real.exp (-δ * (b - w.re))))
    (hedge : ∀ w ∈ Icc a b ×ℂ {0, Real.pi},
      |G w| ≤ A * (Real.exp (-δ * (w.re - a)) + Real.exp (-δ * (b - w.re))))
    (hend : ∀ w ∈ {a, b} ×ℂ Icc 0 Real.pi, |G w| ≤ A) :
    ∀ w ∈ Icc a b ×ℂ Icc 0 Real.pi,
      |G w| ≤ 5 * A * (Real.exp (-δ * (w.re - a)) + Real.exp (-δ * (b - w.re))) := by
  have hπ := Real.pi_pos
  set S : ℝ → ℝ := fun x => Real.exp (-δ * (x - a)) + Real.exp (-δ * (b - x)) with hSdef
  set g : ℝ → ℝ := fun y => 1 + y * (Real.pi - y) with hgdef
  have hS0 (x : ℝ) : 0 < S x := by positivity
  have hA : 0 ≤ A := (abs_nonneg _).trans (hend a ⟨.inl rfl, by simpa using hπ.le⟩)
  have hg1 {y : ℝ} (hy : y ∈ Icc 0 Real.pi) : 1 ≤ g y :=
    le_add_of_nonneg_right (mul_nonneg hy.1 (sub_nonneg.2 hy.2))
  have hg5 (y : ℝ) : g y ≤ 5 := by
    nlinarith [sq_nonneg (y - Real.pi / 2), Real.pi_le_four]
  have hS1 (x : ℝ) : HasDerivAt S
      (-δ * Real.exp (-δ * (x - a)) + δ * Real.exp (-δ * (b - x))) x := by
    have h1 := (((hasDerivAt_id x).sub_const a).const_mul (-δ)).exp
    have h2 := (((hasDerivAt_id x).const_sub b).const_mul (-δ)).exp
    refine (h1.add h2).congr_deriv ?_
    simp
    ring
  have hS2 (x : ℝ) : HasDerivAt
      (fun x => -δ * Real.exp (-δ * (x - a)) + δ * Real.exp (-δ * (b - x))) (δ ^ 2 * S x) x := by
    have h1 := (((hasDerivAt_id x).sub_const a).const_mul (-δ)).exp.const_mul (-δ)
    have h2 := (((hasDerivAt_id x).const_sub b).const_mul (-δ)).exp.const_mul δ
    refine (h1.add h2).congr_deriv ?_
    simp [hSdef]
    ring
  have hgd (y : ℝ) : HasDerivAt g (Real.pi - 2 * y) y := by
    refine (((hasDerivAt_id y).mul
      ((hasDerivAt_id y).const_sub Real.pi)).const_add 1).congr_deriv ?_
    simp
    ring
  have hgd' (y : ℝ) : HasDerivAt (fun y => Real.pi - 2 * y) (-2) y := by
    simpa using ((hasDerivAt_id y).const_mul 2).const_sub Real.pi
  set β : ℂ → ℝ := fun w => -A * S w.re * g w.im
  have hβ : ContDiff ℝ 2 β := by
    have h1 : ContDiff ℝ 2 fun x => -A * S x := by fun_prop
    have h2 : ContDiff ℝ 2 g := by fun_prop
    exact (h1.comp Complex.reCLM.contDiff).mul (h2.comp Complex.imCLM.contDiff)
  have hΔβ (w : ℂ) : A * S w.re ≤ Δ β w := by
    rw [laplacian_mul_re_im (fun x => (hS1 x).const_mul (-A)) (fun x => (hS2 x).const_mul (-A)) hgd
      hgd']
    have h1 : δ ^ 2 ≤ 1 / 9 := by
      have := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
      rw [sq_abs] at this
      linarith
    have h2 : δ ^ 2 * g w.im ≤ 1 := by nlinarith [hg5 w.im, sq_nonneg δ]
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hA (hS0 w.re).le)]
  have hcl : closure (Ioo a b ×ℂ Ioo 0 Real.pi) = Icc a b ×ℂ Icc 0 Real.pi := by
    rw [Complex.closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hπ.ne]
  have hΩ : IsOpen (Ioo a b ×ℂ Ioo 0 Real.pi) := isOpen_Ioo.reProdIm isOpen_Ioo
  have key (G : ℂ → ℝ) (hc : ContinuousOn G (Icc a b ×ℂ Icc 0 Real.pi))
      (hd : ContDiffOn ℝ 2 G (Ioo a b ×ℂ Ioo 0 Real.pi))
      (hΔ : ∀ w ∈ Ioo a b ×ℂ Ioo 0 Real.pi, -(A * S w.re) ≤ Δ G w)
      (hedge : ∀ w ∈ Icc a b ×ℂ {0, Real.pi}, G w ≤ A * S w.re)
      (hend : ∀ w ∈ {a, b} ×ℂ Icc 0 Real.pi, G w ≤ A) :
      ∀ w ∈ Icc a b ×ℂ Icc 0 Real.pi, G w ≤ 5 * A * S w.re := by
    have hfr : ∀ w ∈ frontier (Ioo a b ×ℂ Ioo 0 Real.pi), (G + β) w ≤ 0 := fun w hw => by
      rw [hΩ.frontier_eq, hcl] at hw
      obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
      show G w + -A * S w.re * g w.im ≤ 0
      by_cases h0 : w.im ∈ ({0, Real.pi} : Set ℝ)
      · have h1 : g w.im = 1 := by
          rcases h0 with h0 | h0
          · simp [hgdef, h0]
          · simp [hgdef, mem_singleton_iff.1 h0]
        rw [h1]
        linarith [hedge w ⟨hw1, h0⟩]
      · have h1 : w.re ∈ ({a, b} : Set ℝ) := by
          by_contra h1
          exact hw3 ⟨⟨hw1.1.lt_of_ne' fun h => h1 (.inl h), hw1.2.lt_of_ne fun h => h1 (.inr h)⟩,
            ⟨hw2.1.lt_of_ne' fun h => h0 (.inl h), hw2.2.lt_of_ne fun h => h0 (.inr h)⟩⟩
        have h2 : 1 ≤ S w.re := by
          rcases h1 with h1 | h1
          · simpa [hSdef, h1] using (Real.exp_pos _).le
          · rw [mem_singleton_iff] at h1
            simpa [hSdef, h1] using (Real.exp_pos _).le
        have h3 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h2 (hg1 hw2)) hA
        linarith [hend w ⟨h1, hw2⟩]
    have hin := le_of_laplacian_add_nonneg hΩ
      ((Metric.isBounded_Ioo a b).reProdIm (Metric.isBounded_Ioo 0 Real.pi)) (h := G + β)
      (hcl ▸ hc.add hβ.continuous.continuousOn) (hd.add hβ.contDiffOn) (v := 0) (B := 0)
      (fun _ _ => by simp) (fun w hw => ?_) hfr
    · intro w hw
      rw [← hcl, closure_eq_self_union_frontier] at hw
      have h1 : G w + -A * S w.re * g w.im ≤ 0 := hw.elim (hin w) (hfr w)
      have h2 := mul_le_mul_of_nonneg_left (hg5 w.im) (mul_nonneg hA (hS0 w.re).le)
      linarith
    · rw [(hd.contDiffAt (hΩ.mem_nhds hw)).laplacian_add hβ.contDiffAt, Pi.zero_apply, map_zero,
        add_zero]
      linarith [hΔ w hw, hΔβ w]
  refine fun w hw => abs_le.2 ⟨?_, key G hc hd (fun w hw => (abs_le.1 (hΔ w hw)).1)
    (fun w hw => (le_abs_self _).trans (hedge w hw))
    (fun w hw => (le_abs_self _).trans (hend w hw)) w hw⟩
  have h1 := key (-G) hc.neg hd.neg (fun w hw => ?_) (fun w hw => (neg_le_abs _).trans (hedge w hw))
    (fun w hw => (neg_le_abs _).trans (hend w hw)) w hw
  · exact neg_le.1 h1
  · rw [InnerProductSpace.laplacian_neg]
    exact neg_le_neg (abs_le.1 (hΔ w hw)).2

end KnotContact.Compactness
