/-
Half planes whose boundary joins a few chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutLine
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passes
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Half planes with short boundaries

The real part of a holomorphic function on the upper half plane is an angle, and its boundary runs
past places of the plane that the imaginary part tells apart.  At finitely many points it goes from
one place to another, along a chord whose angle is the value of the function.  If these chords
together are not longer than the one at infinity, then all have nearly the same angle.

## Main results

* `KnotContact.exists_eq_or_of_sin_eq`: functions with the same sine.
* `KnotContact.abs_re_sub_le_of_chords`: the angles of the chords.
-/

open Filter Set Topology Real

noncomputable section

namespace KnotContact

/-- The boundary of a holomorphic half plane crosses two vertical lines, three quarter turns to the
left and to the right of its value at infinity, in opposite orders.  Then it is never far from this
value where it changes sides. -/
private theorem abs_re_sub_lt_of_heights {f : ℂ → ℂ} {l : ℂ} (hf : ContinuousOn f upperHalf)
    (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l)) {x h : ℝ}
    (h1 : ∀ s : ℝ, (f s).re = l.re - 3 * π / 2 →
      (s < x → (f s).im < -h) ∧ (x < s → -h < (f s).im))
    (h2 : ∀ s : ℝ, (f s).re = l.re + 3 * π / 2 → (s < x → h < (f s).im) ∧ (x < s → (f s).im < h))
    (h0 : 0 < Real.cos ((f x).re - l.re)) : |(f x).re - l.re| < π / 2 := by
  have hne : ∀ σ : ℝ, |σ| = 1 → (f x).re ≠ l.re + σ * (3 * π / 2) := by
    intro σ hσ h3
    rw [h3, add_sub_cancel_left, ← Real.cos_abs, abs_mul, hσ, one_mul,
      abs_of_pos (by positivity), show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero] at h0
    exact h0.false
  have key := fun (p : ℂ) (b : Fin 2 → Bool) => sum_passes_below_nonneg (p := p)
    (t := fun _ : Fin 1 => x) (Subsingleton.strictMono _) hf hd hl b
  have h3 := key ⟨l.re - 3 * π / 2, -h⟩ ![true, false] (fun i s hs h3 => by
    have h4 := h1 s h3
    fin_cases i
    · simpa using h4.1 (by simpa using hs 0)
    · simpa using h4.2 (by simpa using hs 0))
    (fun _ => by simpa [sub_eq_add_neg] using hne (-1) (by simp))
    (fun h => by simp only at h; linarith [pi_pos])
  have h4 := key ⟨l.re + 3 * π / 2, h⟩ ![false, true] (fun i s hs h3 => by
    have h4 := h2 s h3
    fin_cases i
    · simpa using h4.1 (by simpa using hs 0)
    · simpa using h4.2 (by simpa using hs 0))
    (fun _ => by simpa using hne 1 (by simp)) (fun h => by simp only at h; linarith [pi_pos])
  rw [Fin.sum_univ_two] at h3 h4
  have h5 : l.re - 3 * π / 2 ≤ (f x).re := by
    by_contra! h5
    simp [h5, (show l.re - 3 * π / 2 ≤ l.re by linarith [pi_pos]).not_gt] at h3
  have h6 : (f x).re < l.re + 3 * π / 2 := by
    by_contra! h6
    have h7 : Fin.snoc (α := fun _ => ℂ) (fun _ : Fin 1 => f x) l 1 = l := Fin.snoc_last _ _
    simp [h6.not_gt, h7, show l.re < l.re + 3 * π / 2 by linarith [pi_pos]] at h4
  by_contra! h7
  refine h0.not_ge ?_
  rw [← Real.cos_abs]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le h7 (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Two continuous functions with the same sine differ by whole turns, or one is the supplement of
the other. -/
theorem exists_eq_or_of_sin_eq {S : Set ℝ} (hS : IsPreconnected S) {f g : ℝ → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h : ∀ s ∈ S, Complex.sin (f s) = Complex.sin (g s)) (h1 : ∀ s ∈ S, Complex.sin (g s) ^ 2 ≠ 1) :
    ∃ N : ℤ, (∀ s ∈ S, f s = g s + 2 * π * N) ∨ ∀ s ∈ S, f s = π - g s + 2 * π * N := by
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · exact ⟨0, Or.inl fun s hs => hs.elim⟩
  have key : ∀ k : ℝ → ℂ, ContinuousOn k S → (∀ s ∈ S, Complex.sin (f s) = Complex.sin (k s)) →
      (∀ s ∈ S, Complex.cos (f s) = Complex.cos (k s)) →
      ∃ N : ℤ, ∀ s ∈ S, f s = k s + 2 * π * N := by
    intro k hk h2 h3
    have h4 : ∀ s ∈ S, Complex.exp (f s * Complex.I) = Complex.exp (k s * Complex.I) :=
      fun s hs => by rw [Complex.exp_mul_I, Complex.exp_mul_I, h2 s hs, h3 s hs]
    obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h4 x hx)
    refine ⟨N, fun s hs => mul_right_cancel₀ Complex.I_ne_zero ?_⟩
    have h5 : f s * Complex.I - f x * Complex.I = k s * Complex.I - k x * Complex.I :=
      Complex.log_sub_log_eq_of_isPreconnected hS (hf.mul continuousOn_const)
        (hk.mul continuousOn_const) h4 hx hs
    linear_combination h5 + hN
  obtain h2 | h2 := hS.eq_or_eq_neg_of_sq_eq (f := fun s => Complex.cos (f s))
    (g := fun s => Complex.cos (g s)) (Complex.continuous_cos.comp_continuousOn hf)
    (Complex.continuous_cos.comp_continuousOn hg) (fun s hs => by
      simp only [Pi.pow_apply, Complex.cos_sq', h s hs]) fun {s} hs h2 => h1 s hs (by
        rw [Complex.sin_sq, h2]
        ring)
  · obtain ⟨N, hN⟩ := key g hg h h2
    exact ⟨N, Or.inl hN⟩
  · obtain ⟨N, hN⟩ := key (fun s => π - g s) (continuousOn_const.sub hg)
      (fun s hs => by rw [Complex.sin_pi_sub, h s hs]) fun s hs => by
        rw [Complex.cos_pi_sub]
        exact h2 hs
    exact ⟨N, Or.inr hN⟩

/-- Steps with small gaps between them which together are not longer than the way from the beginning
to the end have nearly its direction. -/
private theorem mul_one_sub_cos_le {k : ℕ} {P P' : Fin (k + 1) → ℂ} {a β : Fin k → ℝ} {b β₀ μ : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i : Fin k, P' i.castSucc - P i.succ = a i * Complex.exp (β i * Complex.I))
    (h0 : P 0 - P' (Fin.last k) = b * Complex.exp (β₀ * Complex.I))
    (hP : ∀ j, ‖P j - P' j‖ ≤ μ) (hab : ∑ i, a i ≤ b) (i : Fin k) :
    a i * (1 - Real.cos (β i - β₀)) ≤ (k + 1) * μ := by
  have h1 : ∑ i, a i * Complex.exp (β i * Complex.I) + ∑ j, (P j - P' j) =
      b * Complex.exp (β₀ * Complex.I) := by
    rw [← h0, Finset.sum_sub_distrib, Fin.sum_univ_succ P, Fin.sum_univ_castSucc P',
      ← Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]
    ring
  have h2 : ∀ β : ℝ, ∀ a : ℝ, (a * Complex.exp (β * Complex.I) *
      Complex.exp (-β₀ * Complex.I)).re = a * Real.cos (β - β₀) := fun β a => by
    rw [mul_assoc, ← Complex.exp_add, Complex.re_ofReal_mul, ← add_mul, ← sub_eq_add_neg,
      ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re]
  have h3 := congrArg (fun w => (w * Complex.exp (-β₀ * Complex.I)).re) h1
  simp only [add_mul, Complex.add_re, h2, sub_self, Real.cos_zero, mul_one, Finset.sum_mul,
    Complex.re_sum] at h3
  have h4 : ∑ j, ((P j - P' j) * Complex.exp (-β₀ * Complex.I)).re ≤ (k + 1) * μ := by
    refine (Finset.sum_le_card_nsmul _ _ μ fun j _ => ?_).trans_eq (by simp)
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hP j
  refine (Finset.single_le_sum (f := fun i => a i * (1 - Real.cos (β i - β₀)))
    (fun i _ => mul_nonneg (ha i) (sub_nonneg.2 (Real.cos_le_one _))) (Finset.mem_univ i)).trans ?_
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

/-- Jumps down which are higher than the steps between them. -/
private theorem antitone_of_jumps {k : ℕ} {G G' : Fin (k + 1) → ℝ} {μ : ℝ}
    (h : ∀ j, |G j - G' j| ≤ μ) (h' : ∀ i : Fin k, μ ≤ G' i.castSucc - G i.succ) : Antitone G ∧ Antitone G' :=
  ⟨Fin.antitone_iff_succ_le.2 fun i => by
      linarith [h' i, neg_abs_le (G i.castSucc - G' i.castSucc), h i.castSucc],
    Fin.antitone_iff_succ_le.2 fun i => by
      linarith [h' i, neg_abs_le (G i.succ - G' i.succ), h i.succ]⟩

/-- The inverse of the hyperbolic sine is steep near the origin. -/
theorem mul_sub_le_arsinh_sub {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) (hab : a ≤ b) :
    1 / 5 * (b - a) ≤ Real.arsinh b - Real.arsinh a := by
  refine (convex_Icc (-4) 4).mul_sub_le_image_sub_of_le_deriv Real.continuous_arsinh.continuousOn
    (fun x _ => (Real.differentiable_arsinh x).differentiableWithinAt) (fun x hx => ?_) a
      (abs_le.1 ha) b (abs_le.1 hb) hab
  rw [(Real.hasDerivAt_arsinh x).deriv, one_div]
  have h1 := interior_subset hx
  exact inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [h1.1, h1.2]⟩)

/-- The boundary of a half plane runs past the places `P j` and `P' j`, with chords between them
which together are not longer than the one at infinity.  Then all have nearly the same angle. -/
theorem abs_re_sub_le_of_chords {f : ℂ → ℂ} {l : ℂ} {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x)
    (hf : ContinuousOn f upperHalf) (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l)) {Q : Fin (k + 1) → ℝ → ℂ}
    {P P' : Fin (k + 1) → ℂ} {a : Fin k → ℝ} {b α μ C κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ π / 3)
    (hα : 0 < α)
    (ha : ∀ i, α ≤ a i) (hab : ∑ i, a i ≤ b) (hμ : (k + 1) * μ ≤ α * (1 - Real.cos κ))
    (hμ' : 16 * μ ≤ α) (hC : 80 * C ≤ α)
    (h : ∀ i : Fin k, P' i.castSucc - P i.succ = a i * Complex.exp ((f (x i)).re * Complex.I))
    (h0 : P 0 - P' (Fin.last k) = b * Complex.exp (l.re * Complex.I))
    (hP : ∀ j, ‖P j - P' j‖ ≤ μ ∧ ‖P j‖ ≤ 3 ∧ ‖P' j‖ ≤ 3)
    (hQ : ∀ j, ∀ s ∈ cutArc x j, ‖Q j s‖ ≤ 3 ∧ ‖Q j s - P j‖ ≤ μ ∧ ‖Q j s - P' j‖ ≤ μ ∧
      |(f s).im - Real.arsinh (Q j s * Complex.exp (-(f s).re * Complex.I)).im| ≤ C) (i : Fin k) :
    |(f (x i)).re - l.re| ≤ κ := by
  have hcos : ∀ i, Real.cos κ ≤ Real.cos ((f (x i)).re - l.re) := fun i => by
    have h1 := (mul_one_sub_cos_le (fun i => hα.le.trans (ha i)) h h0 (fun j => (hP j).1) hab
      i).trans (hμ.trans (mul_le_mul_of_nonneg_right (ha i) (sub_nonneg.2 (Real.cos_le_one κ))))
    linarith [le_of_mul_le_mul_left h1 (hα.trans_le (ha i))]
  have hκ1 : 1 / 2 ≤ Real.cos κ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hκ.le (by linarith [pi_pos]) hκ'
  -- the heights
  set H : ℂ → ℝ := fun w => (w * Complex.exp (-l.re * Complex.I)).re with hH
  have hHsub : ∀ v w, |H v - H w| ≤ ‖v - w‖ := fun v w => by
    rw [hH, ← Complex.sub_re, ← sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hHle : ∀ w, |H w| ≤ ‖w‖ := fun w => by simpa [hH] using hHsub w 0
  have hjump : ∀ i : Fin k, α / 2 ≤ H (P' i.castSucc) - H (P i.succ) := fun i => by
    have h1 : H (P' i.castSucc) - H (P i.succ) = a i * Real.cos ((f (x i)).re - l.re) := by
      rw [hH, ← Complex.sub_re, ← sub_mul, h, mul_assoc, ← Complex.exp_add, Complex.re_ofReal_mul,
        ← add_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re]
    rw [h1]
    nlinarith [ha i, hcos i]
  obtain ⟨hG, hG'⟩ := antitone_of_jumps (G := fun j => H (P j)) (G' := fun j => H (P' j))
    (fun j => (hHsub _ _).trans (hP j).1) fun i => by linarith [hjump i]
  set M := (H (P' i.castSucc) + H (P i.succ)) / 2 with hM
  have hM4 : |M| ≤ 3 := by
    have h1 := abs_le.1 ((hHle (P' i.castSucc)).trans (hP _).2.2)
    have h2 := abs_le.1 ((hHle (P i.succ)).trans (hP _).2.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- points next to the lines
  have hne : ∀ σ : ℝ, |σ| = 1 → ∀ s : ℝ, (f s).re = l.re + σ * (3 * π / 2) →
      ∃ j, s ∈ cutArc x j := by
    intro σ hσ s hs
    refine exists_mem_cutArc hx ?_
    rintro i rfl
    have h1 := hcos i
    rw [hs, add_sub_cancel_left, ← Real.cos_abs (σ * _), abs_mul, hσ, one_mul,
      abs_of_pos (by positivity), show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi,
      Real.cos_pi_div_two] at h1
    linarith
  have key : ∀ s j, s ∈ cutArc x j →
      (s < x i → Real.arsinh M + C < Real.arsinh (H (Q j s))) ∧
        (x i < s → Real.arsinh (H (Q j s)) < Real.arsinh M - C) := by
    intro s j hs
    obtain ⟨h1, h2, h3, -⟩ := hQ j s hs
    have h4 := abs_le.1 ((hHle _).trans h1)
    have h5 : |H (Q j s)| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨fun hsx => ?_, fun hsx => ?_⟩
    · have h6 : j ≤ i.castSucc := not_lt.1 fun h6 => hsx.not_gt (by simpa [h6] using hs i)
      have h7 := abs_le.1 ((hHsub _ _).trans h3)
      have h8 := hG' h6
      have h9 := hjump i
      have h10 : M + α / 8 ≤ H (Q j s) := by
        simp only at h8
        linarith
      have h11 := mul_sub_le_arsinh_sub (by linarith) h5 (by linarith : M ≤ H (Q j s))
      linarith
    · have h6 : i.succ ≤ j := by
        by_contra h6
        have h7 : ¬i.castSucc < j := fun h7 => h6 (Fin.castSucc_lt_iff_succ_le.1 h7)
        exact hsx.not_gt (by simpa [h7] using hs i)
      have h7 := abs_le.1 ((hHsub _ _).trans h2)
      have h8 := hG h6
      have h9 := hjump i
      have h10 : H (Q j s) ≤ M - α / 8 := by
        simp only at h8
        linarith
      have h11 := mul_sub_le_arsinh_sub h5 (by linarith) (by linarith : H (Q j s) ≤ M)
      linarith
  have h1 := abs_re_sub_lt_of_heights hf hd hl (x := x i) (h := Real.arsinh M) (fun s hs => ?_)
    (fun s hs => ?_) ((by linarith : 0 < Real.cos κ).trans_le (hcos i))
  · by_contra! h2
    refine (hcos i).not_gt ?_
    rw [← Real.cos_abs]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hκ.le (by linarith [pi_pos]) h2
  · obtain ⟨j, hj⟩ := hne (-1) (by simp) s (by rw [hs]; ring)
    have h2 := (hQ j s hj).2.2.2
    have h3 : Complex.exp (-(l.re - 3 * π / 2 : ℝ) * Complex.I) =
        Complex.exp (-l.re * Complex.I) * -Complex.I := by
      rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add, ← Complex.exp_periodic (_ + _)]
      congr 1
      push_cast
      ring
    rw [hs, h3, ← mul_assoc, mul_neg, Complex.neg_im, Complex.mul_I_im, Real.arsinh_neg] at h2
    have h4 := abs_le.1 h2
    exact ⟨fun h5 => by linarith [(key s j hj).1 h5], fun h5 => by linarith [(key s j hj).2 h5]⟩
  · obtain ⟨j, hj⟩ := hne 1 (by simp) s (by rw [hs]; ring)
    have h2 := (hQ j s hj).2.2.2
    have h3 : Complex.exp (-(l.re + 3 * π / 2 : ℝ) * Complex.I) =
        Complex.exp (-l.re * Complex.I) * Complex.I := by
      trans Complex.exp (-l.re * Complex.I) * Complex.exp (π / 2 * Complex.I)
      · rw [← Complex.exp_add, ← Complex.exp_periodic]
        congr 1
        push_cast
        ring
      · rw [Complex.exp_pi_div_two_mul_I]
    rw [hs, h3, ← mul_assoc, Complex.mul_I_im] at h2
    have h4 := abs_le.1 h2
    exact ⟨fun h5 => by linarith [(key s j hj).1 h5], fun h5 => by linarith [(key s j hj).2 h5]⟩

end KnotContact
