/-
The forms of the chords from a Morse string link to a small push-off are integrable.
-/
import Canon.Lemmas.Kontsevich.PushOff.Bounds
import Canon.Lemmas.Kontsevich.PushOff.Bridge

/-!
# Integrability of the forms of the chords to the push-off

For a small push-off the forms of the chords between a Morse string link and its push-off have only
the singularities of the positions and of the framing vectors at the ends of the edges, which are
inverse square roots. So they are integrable functions of the height.

## Main results

* `Kontsevich.PushOff.continuousOn_pushForm`: the forms are continuous.
* `Kontsevich.PushOff.eventually_integrable_letterForm`: they are integrable.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture MeasureTheory Set stringLinkIntegral Invariance Filter Topology
open scoped ContDiff

variable {m : ℕ} {F : FramedTangleB m 0} {M : StringPicture m} {a b : Fin M.c → ℝ} {ε : ℝ}

/-- The framing vector at the point of an edge is a smooth function of the height. -/
theorem contDiffOn_edgeFrame (hP : M.PresentsBy F.toTangleB a b) (e : Fin M.c) :
    ContDiffOn ℝ ∞ (edgeFrame F M a b e) (Ioo (M.lo e) (M.hi e)) :=
  (contDiff_planar_arcFrame F (M.strand e)).comp_contDiffOn fun _ ht =>
    (hP.contDiffAt_edgeParam ⟨ht.1, ht.2⟩).contDiffWithinAt

/-- The form of a chord to the push-off is continuous at the common heights of the two edges, if the
two points do not meet. -/
theorem continuousOn_pushForm (hP : M.PresentsBy F.toTangleB a b) (q : Fin M.c × Fin M.c)
    (hne : ∀ t, M.Alive q.1 t → M.Alive q.2 t →
      M.pos q.1 t - M.pos q.2 t - ε * edgeFrame F M a b q.2 t ≠ 0) :
    ContinuousOn (pushForm F M a b ε q) {t | M.Alive q.1 t ∧ M.Alive q.2 t} := by
  have h1 : {t | M.Alive q.1 t ∧ M.Alive q.2 t} ⊆ Ioo (M.lo q.1) (M.hi q.1) := fun t ht => ht.1
  have h2 : {t | M.Alive q.1 t ∧ M.Alive q.2 t} ⊆ Ioo (M.lo q.2) (M.hi q.2) := fun t ht => ht.2
  have hd : ∀ {g : ℝ → ℂ} {u v : ℝ}, ContDiffOn ℝ ∞ g (Ioo u v) →
      ContinuousOn (deriv g) (Ioo u v) := fun hg =>
    hg.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have p1 := hP.contDiffOn_pos q.1
  have p2 := hP.contDiffOn_pos q.2
  have p3 := contDiffOn_edgeFrame hP q.2
  exact ((((hd p1).mono h1).sub ((hd p2).mono h2)).sub
      (continuousOn_const.mul ((hd p3).mono h2))).div
    (((p1.continuousOn.mono h1).sub (p2.continuousOn.mono h2)).sub
      (continuousOn_const.mul (p3.continuousOn.mono h2))) fun t ht => hne t ht.1 ht.2

/-- The weight of an edge is integrable. -/
theorem integrableOn_edgeWeight (M : StringPicture m) (e : Fin M.c) :
    IntegrableOn (M.edgeWeight e) (Ioo (M.lo e) (M.hi e)) :=
  ((PowerSingularity.integrableOn_abs_sub_rpow (by norm_num) (M.lo e) _ _).add
    (PowerSingularity.integrableOn_abs_sub_rpow (by norm_num) (M.hi e) _ _)).congr_fun
    (fun _ ht => (Picture.edgeWeight_eq_rpow (M := M.toPicture) ⟨ht.1, ht.2⟩).symm)
    measurableSet_Ioo

/-- The letters are measurable functions of the height. -/
theorem measurable_letterForm (hP : M.PresentsBy F.toTangleB a b) (q : Fin M.c × Fin M.c)
    (hne : ∀ t, M.Alive q.1 t → M.Alive q.2 t →
      M.pos q.1 t - M.pos q.2 t - ε * edgeFrame F M a b q.2 t ≠ 0) :
    Measurable (letterForm F M a b ε q) := by
  classical
  have h : ContinuousOn (fun t => (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (M.dir q.1 * M.dir q.2 * pushForm F M a b ε q t)) {t | M.Alive q.1 t ∧ M.Alive q.2 t} :=
    continuousOn_const.mul (continuousOn_const.mul (continuousOn_pushForm hP q hne))
  have := h.measurable_piecewise (g := (0 : ℝ → ℂ)) continuousOn_const
    (Picture.isOpen_alive M.toPicture q.1 q.2).measurableSet
  rwa [piecewise_eq_indicator] at this

theorem norm_dir (M : StringPicture m) (e : Fin M.c) : ‖M.dir e‖ = 1 := by
  unfold StringPicture.dir
  split_ifs <;> simp

/-- The norm of a letter is at most the norm of the form. -/
theorem norm_letterForm_le (F : FramedTangleB m 0) (M : StringPicture m) (a b : Fin M.c → ℝ) (ε : ℝ)
    (q : Fin M.c × Fin M.c) (t : ℝ) : ‖letterForm F M a b ε q t‖ ≤
      {t | M.Alive q.1 t ∧ M.Alive q.2 t}.indicator (fun t => ‖pushForm F M a b ε q t‖) t := by
  rw [letterForm, norm_indicator_eq_indicator_norm]
  refine indicator_le_indicator ?_
  have h1 : ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    refine inv_le_one_of_one_le₀ ?_
    have := Real.two_le_pi
    norm_num
    linarith
  rw [norm_mul, norm_mul, norm_mul, norm_dir, norm_dir, one_mul, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- **The letters are integrable** for small push-offs. -/
theorem eventually_integrable_letterForm
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hT : F.toTangleB.IsMorse) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q, Integrable (letterForm F M a b ε q) := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_le hP hT
  obtain ⟨c, hc, ε₀, hε₀, hdist⟩ := exists_le_norm_pos_sub hF hP
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε q
  have hlow : ∀ t, M.Alive q.1 t → M.Alive q.2 t →
      c * ε ≤ ‖M.pos q.1 t - M.pos q.2 t - ε * edgeFrame F M a b q.2 t‖ := fun t h1 h2 => by
    have := hdist ε (by rw [abs_of_pos hε.1]; exact hε.2) q.1 q.2 t h1 h2
    rw [abs_of_pos hε.1] at this
    nlinarith [norm_nonneg (M.pos q.1 t - M.pos q.2 t)]
  have hcε : 0 < c * ε := mul_pos hc hε.1
  have hne : ∀ t, M.Alive q.1 t → M.Alive q.2 t →
      M.pos q.1 t - M.pos q.2 t - ε * edgeFrame F M a b q.2 t ≠ 0 := fun t h1 h2 =>
    norm_pos_iff.1 (hcε.trans_le (hlow t h1 h2))
  have hint : Integrable ({t | M.Alive q.1 t ∧ M.Alive q.2 t}.indicator fun t =>
      (c * ε)⁻¹ * ((1 + ε) * D) * (M.edgeWeight q.1 t + M.edgeWeight q.2 t)) := by
    rw [integrable_indicator_iff (Picture.isOpen_alive M.toPicture q.1 q.2).measurableSet]
    exact (((integrableOn_edgeWeight M q.1).mono_set fun t ht => ht.1).add
      ((integrableOn_edgeWeight M q.2).mono_set fun t ht => ht.2)).const_mul _
  refine hint.mono' (measurable_letterForm hP q hne).aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_letterForm_le F M a b ε q t).trans ?_)
  refine indicator_le_indicator' fun ht => ?_
  have hw : ∀ e, 0 ≤ M.edgeWeight e t := fun e => add_nonneg (by positivity) (by positivity)
  rw [pushForm, norm_div, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul (inv_anti₀ hcε (hlow t ht.1 ht.2)) ?_ (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
  have h1 := (hD q.1 t ht.1).1
  have h2 := (hD q.2 t ht.2).1
  have h3 := mul_le_mul_of_nonneg_left (hD q.2 t ht.2).2 hε.1.le
  have h4 : 0 ≤ ε * (D * M.edgeWeight q.1 t) := mul_nonneg hε.1.le (mul_nonneg hD0 (hw q.1))
  nlinarith

end Kontsevich.PushOff

end
