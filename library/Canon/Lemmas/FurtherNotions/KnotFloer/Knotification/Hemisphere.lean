/-
Paths on a hemisphere from the equator to the pole.
-/
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Paths to the pole

A path on a hemisphere which starts on the equator and meets the pole only at its end is homotopic
to a meridian through such paths.

## Main results

* `FurtherNotions.KnotFloer.exists_disc_square`: the same in the disc.
* `FurtherNotions.KnotFloer.exists_hemisphere_square`: the homotopy.
-/

noncomputable section

open Set Metric Filter Topology

namespace FurtherNotions.KnotFloer

/-- A path which meets the centre of the plane only at its end has a continuous angle until then. -/
theorem exists_angle {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hp0 : ∀ t ∈ Ico (0 : ℝ) 1, p t ≠ 0) : ∃ φ : ℝ → ℝ, ContinuousOn φ (Ico 0 1) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, (‖p t‖ : ℂ) * Circle.exp (φ t) = p t := by
  let τ : ℝ → ℝ := fun x => max x 0 / (1 + max x 0)
  have h0 : ∀ x : ℝ, 0 < 1 + max x 0 := fun x => add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  have hτ : ∀ x, τ x ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨div_nonneg (le_max_right _ _) (h0 x).le, (div_lt_one (h0 x)).2 (by linarith)⟩
  have hτc : Continuous τ := Continuous.div (by fun_prop) (by fun_prop) fun x => (h0 x).ne'
  obtain ⟨H, hH, hH'⟩ := FloerAnalysis.Surgery.exists_continuous_exp_eq
    (φ := fun x => Jordan.dir (p (τ x))) (Jordan.continuousOn_dir.comp_continuous
      (hp.comp_continuous hτc fun x => Ico_subset_Icc_self (hτ x)) fun x => hp0 _ (hτ x))
  refine ⟨fun t => H (t / (1 - t)), hH.comp_continuousOn (continuousOn_id.div (by fun_prop)
    fun t ht => (sub_pos.2 ht.2).ne'), fun t ht => ?_⟩
  have h1 : 0 < 1 - t := sub_pos.2 ht.2
  have h2 : τ (t / (1 - t)) = t := by
    change max (t / (1 - t)) 0 / (1 + max (t / (1 - t)) 0) = t
    rw [max_eq_left (div_nonneg ht.1 h1.le)]
    field_simp
    ring
  rw [hH', h2, Jordan.norm_mul_dir (hp0 t ht)]

/-- **The disc**: a path from the circle to the centre, which it meets only at its end, is homotopic
to a radius through such paths. -/
theorem exists_disc_square {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1)) (h0 : ‖p 0‖ = 1)
    (h1 : p 1 = 0) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ ≤ 1) (hne : ∀ t ∈ Ico (0 : ℝ) 1, p t ≠ 0) :
    ∃ Q : ℝ × ℝ → ℂ, ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Q (0, t) = p t ∧ Q (1, t) = (1 - t : ℝ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖Q (s, 0)‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖Q (s, t)‖ ≤ 1 ∧
        (Q (s, t) = 0 ↔ t = 1) := by
  obtain ⟨φ, hφ, hφp⟩ := exists_angle hp hne
  let r : ℝ × ℝ → ℝ := fun x => (1 - x.1) * ‖p x.2‖ + x.1 * (1 - x.2)
  let Q : ℝ × ℝ → ℂ := fun x => r x * Circle.exp ((1 - x.1) * φ x.2)
  have hr0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ r x := fun x hx =>
    add_nonneg (mul_nonneg (sub_nonneg.2 hx.1.2) (norm_nonneg _))
      (mul_nonneg hx.1.1 (sub_nonneg.2 hx.2.2))
  have hQ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖Q x‖ = r x := fun x hx => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0 x hx)]
  have hrc : ContinuousOn r (Icc 0 1 ×ˢ Icc 0 1) := by
    have h2 : ContinuousOn (fun x : ℝ × ℝ => ‖p x.2‖) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hp.comp continuousOn_snd fun x hx => hx.2).norm
    fun_prop
  have hr1 : ∀ s, r (s, 1) = 0 := fun s => by simp [r, h1]
  refine ⟨Q, fun x hx => ?_, fun t ht => ⟨?_, ?_⟩, fun s hs => ⟨?_, fun t ht => ⟨?_, ?_⟩⟩⟩
  · rcases hx.2.2.lt_or_eq with h | h
    · have h2 : ContinuousWithinAt (fun x : ℝ × ℝ => φ x.2) (Icc 0 1 ×ˢ Icc 0 1) x :=
        (continuousWithinAt_inter ((isOpen_Iio.preimage continuous_snd).mem_nhds h)).1
          ((hφ _ ⟨hx.2.1, h⟩).comp continuousWithinAt_snd fun y hy => ⟨hy.1.2.1, hy.2⟩)
      exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hrc x hx)).mul
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt
          (Circle.exp.continuous.continuousAt.comp_continuousWithinAt
            ((continuousWithinAt_const.sub continuousWithinAt_fst).mul h2)))
    · have h2 : r x = 0 := by
        rw [← hr1 x.1, ← h]
      have h3 : Q x = 0 := by simp [Q, h2]
      rw [ContinuousWithinAt, h3]
      refine squeeze_zero_norm' (a := r) ?_ (h2 ▸ hrc x hx)
      filter_upwards [self_mem_nhdsWithin] with y hy using (hQ y hy).le
  · rcases ht.2.lt_or_eq with h | rfl
    · simpa [Q, r] using hφp t ⟨ht.1, h⟩
    · simp [Q, hr1, h1]
  · simp [Q, r]
  · rw [hQ _ ⟨hs, left_mem_Icc.2 zero_le_one⟩]
    simp [r, h0]
  · rw [hQ _ ⟨hs, ht⟩]
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hs.2) (hn t ht)
    have h3 := mul_le_of_le_one_right hs.1 (sub_le_self 1 ht.1)
    exact (add_le_add h2 h3).trans (by linarith)
  · rw [← norm_eq_zero, hQ _ ⟨hs, ht⟩]
    refine ⟨fun h => ?_, fun h => h ▸ hr1 s⟩
    by_contra h2
    have h3 : t < 1 := ht.2.lt_of_ne h2
    have h4 := norm_pos_iff.2 (hne t ⟨ht.1, h3⟩)
    change (1 - s) * ‖p t‖ + s * (1 - t) = 0 at h
    rcases hs.1.eq_or_lt with rfl | h5
    · simp at h
      exact h4.ne' (norm_eq_zero.2 h)
    · linarith [mul_pos h5 (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 hs.2) h4.le]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The hemisphere**: a path from the equator to the pole, which it meets only at its end, is
homotopic to a meridian through such paths. -/
theorem exists_hemisphere_square {σ : ℝ} (hσ : σ ^ 2 = 1) {u : ℝ → sphere (0 : E3) 1}
    (hu : ContinuousOn u (Icc 0 1)) (h0 : (u 0).1 0 = 0) (h1 : (u 1).1 1 = 0 ∧ (u 1).1 2 = 0)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (u t).1 0)
    (hne : ∀ t ∈ Ico (0 : ℝ) 1, ¬((u t).1 1 = 0 ∧ (u t).1 2 = 0)) :
    ∃ V : ℝ × ℝ → sphere (0 : E3) 1, Continuous V ∧
      (∀ t ∈ Icc (0 : ℝ) 1, V (0, t) = u t ∧
        (V (1, t)).1 = !₂[σ * √(1 - (1 - t) ^ 2), 1 - t, 0]) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (V (s, 0)).1 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (V (s, t)).1 0 ∧
        ((V (s, t)).1 1 = 0 ∧ (V (s, t)).1 2 = 0 ↔ t = 1) := by
  let p : ℝ → ℂ := fun t => ⟨(u t).1 1, (u t).1 2⟩
  have hup : ∀ t, (u t).1 0 ^ 2 + ‖p t‖ ^ 2 = 1 := fun t => by
    have h2 : ‖(u t).1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have hpc : ContinuousOn p (Icc 0 1) := by
    have h2 : ∀ k, ContinuousOn (fun t => (u t).1 k) (Icc 0 1) := fun k =>
      ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val).comp_continuousOn hu
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ((h2 1).prodMk (h2 2))
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_disc_square hpc
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa [h0] using hup 0))
    (Complex.ext h1.1 h1.2)
    (fun t _ => (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (by linarith [hup t, sq_nonneg ((u t).1 0)]))
    fun t ht h => hne t ht ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  let c : ℝ → ℝ := fun x => projIcc (0 : ℝ) 1 zero_le_one x
  have hc : ∀ x ∈ Icc (0 : ℝ) 1, c x = x := fun x hx => by simp [c, projIcc_of_mem _ hx]
  let Q' : ℝ × ℝ → ℂ := fun x => Q (c x.1, c x.2)
  have hQ'c : Continuous Q' := hQ.comp_continuous (by fun_prop) fun x =>
    ⟨Subtype.prop _, Subtype.prop _⟩
  have hQ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Q' (s, t) = Q (s, t) := fun s hs t ht => by
    simp only [Q', hc s hs, hc t ht]
  have hQ'n : ∀ x, ‖Q' x‖ ≤ 1 := fun x => ((hQ2 _ (Subtype.prop _)).2 _ (Subtype.prop _)).1
  let V : ℝ × ℝ → E3 := fun x => !₂[σ * √(1 - ‖Q' x‖ ^ 2), (Q' x).re, (Q' x).im]
  have hV : ∀ x, V x ∈ sphere (0 : E3) 1 := fun x => by
    have h2 : ‖V x‖ ^ 2 = 1 := by
      have h3 := Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg _) (hQ'n x)))
      have h4 := Complex.sq_norm (Q' x)
      rw [Complex.normSq_apply] at h4
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [V, Real.norm_eq_abs, sq_abs]
      change (σ * √(1 - ‖Q' x‖ ^ 2)) ^ 2 + (Q' x).re ^ 2 + (Q' x).im ^ 2 = 1
      rw [mul_pow, hσ, h3]
      linarith
    exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2)
  refine ⟨fun x => ⟨V x, hV x⟩, ?_, fun t ht => ⟨Subtype.ext ?_, ?_⟩, fun s hs =>
    ⟨?_, fun t ht => ⟨?_, ?_⟩⟩⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    · exact continuous_const.mul (by fun_prop)
    · exact Complex.continuous_re.comp hQ'c
    · exact Complex.continuous_im.comp hQ'c
  · have h2 : Q' (0, t) = p t := (hQ' 0 (left_mem_Icc.2 zero_le_one) t ht).trans (hQ1 t ht).1
    have h3 : √(1 - ‖p t‖ ^ 2) = σ * (u t).1 0 := by
      rw [← Real.sqrt_sq (hh t ht), mul_pow, hσ, one_mul, ← eq_sub_of_add_eq (hup t)]
    ext k
    fin_cases k
    · change σ * √(1 - ‖Q' (0, t)‖ ^ 2) = (u t).1 0
      rw [h2, h3, ← mul_assoc, ← sq, hσ, one_mul]
    · exact congrArg Complex.re h2
    · exact congrArg Complex.im h2
  · have h2 : Q' (1, t) = (1 - t : ℝ) :=
      (hQ' 1 (right_mem_Icc.2 zero_le_one) t ht).trans (hQ1 t ht).2
    simp only [V, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re,
      Complex.ofReal_im]
  · change σ * √(1 - ‖Q' (s, 0)‖ ^ 2) = 0
    rw [hQ' s hs 0 (left_mem_Icc.2 zero_le_one), (hQ2 s hs).1]
    simp
  · change 0 ≤ σ * (σ * √(1 - ‖Q' (s, t)‖ ^ 2))
    rw [← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_nonneg _
  · rw [← ((hQ2 s hs).2 t ht).2, ← hQ' s hs t ht]
    exact (Complex.ext_iff (z := Q' (s, t)) (w := 0)).symm

end FurtherNotions.KnotFloer
