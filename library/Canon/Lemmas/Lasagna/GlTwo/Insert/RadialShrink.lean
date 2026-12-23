/-
A radial isotopy that shrinks a ball into a smaller one.
-/
import Canon.Lemmas.Analysis.GermPush
import Canon.Lemmas.Lasagna.UnitBall.Radial

/-!
# Radial shrinking

A radial diffeomorphism of `ℝ⁴` that multiplies by a small factor on a ball and is the identity
outside a larger one, at the end of an isotopy supported in the larger ball.

## Main result

* `Lasagna.GlTwo.exists_radialShrink`
-/

open scoped ContDiff
open Set Metric Function CompactFamily

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {f : ℝ → ℝ} {a : ℝ}

/-- A radial profile that is `1` from the unit sphere on is the end of an isotopy of the space
supported in the unit ball. -/
theorem exists_isIsotopy_radialMap (hf : RadialProfile f a) (hf1 : ∀ t, 1 ≤ t → f t = 1) :
    ∃ φ : ℝ → E4 → E4, IsIsotopy (closedBall 0 1) φ ∧ φ 1 = radialMap f := by
  set Φ : ℝ → E4 → E4 := fun s y => y + s • (radialMap f y - y) with hΦ
  have hsm : ContDiff ℝ ∞ fun q : ℝ × E4 => Φ q.1 q.2 :=
    contDiff_snd.add
      (contDiff_fst.smul ((hf.contDiff_radialMap.comp contDiff_snd).sub contDiff_snd))
  have hfix : ∀ s y, y ∉ closedBall (0 : E4) 1 → Φ s y = y := fun s y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [hΦ, radialMap, hf1 _ hy.le]
  have hd : ∀ s y, fderiv ℝ (Φ s) y =
      ContinuousLinearMap.id ℝ E4 + s • (fderiv ℝ (radialMap f) y - .id ℝ E4) := fun s y =>
    ((hasFDerivAt_id y).add ((((hf.contDiff_radialMap.differentiable (by simp) y).hasFDerivAt).sub
      (hasFDerivAt_id y)).const_smul s)).fderiv
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (fderiv ℝ (Φ s) y).det ≠ 0 := fun s hs y => by
    by_cases hy : y ∈ closedBall (0 : E4) 1
    · rw [show Φ s = radialMap fun t => 1 + s * (f t - 1) from funext fun z => by
        simp only [hΦ, radialMap]
        module]
      exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _
        ((hf.mix hs).bijective_fderiv_radialMap hy))).ne_zero
    · have h : Φ s =ᶠ[nhds y] id :=
        (isClosed_closedBall.isOpen_compl.eventually_mem hy).mono fun z hz => hfix s z hz
      rw [h.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 < (fderiv ℝ (Φ s) y).det := fun s hs y => by
    by_contra h
    have hc : Continuous fun u => (fderiv ℝ (Φ u) y).det := by
      simp only [hd]
      exact ContinuousLinearMap.continuous_det.comp (by fun_prop)
    have h1 : (1 : ℝ) = (fderiv ℝ (Φ 0) y).det := by
      rw [hd]
      simp [ContinuousLinearMap.det]
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.1 hc.continuousOn
      ⟨not_lt.1 h, h1 ▸ zero_le_one⟩
    exact hne u ⟨hu.1, hu.2.trans hs.2⟩ y hu0
  obtain ⟨hφ, hend⟩ := exists_isIsotopy hsm (fun y => by simp [hΦ]) (isCompact_closedBall _ _)
    hfix fun s hs => ⟨CompactFamily.bijective hsm (isCompact_closedBall _ _) hfix
      (fun y => by simp [hΦ]) hne hs, hpos s hs⟩
  exact ⟨_, hφ, funext fun y => (hend y).trans (by simp [hΦ])⟩

/-- **Radial shrinking.**  Multiplication by `ε` on the ball of radius `p` is the end of an
isotopy supported in the ball of radius `q`, by radial maps whose profiles increase. -/
theorem exists_radialShrink {ε p q : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 < p)
    (hpq : p < q) :
    ∃ (k : ℝ → ℝ) (φ : ℝ → E4 → E4), IsIsotopy (closedBall 0 q) φ ∧
      (∀ y, φ 1 y = k ‖y‖ • y) ∧ (∀ r, 0 < k r) ∧ (∀ r ≤ p, k r = ε) ∧
      (∀ r, q ≤ r → k r = 1) ∧
      StrictMonoOn (fun r => r * k r) (Ici 0) := by
  have hq : 0 < q := hp.trans hpq
  have ha : p / q < 1 := (div_lt_one hq).2 hpq
  set f : ℝ → ℝ := fun t => ε + (1 - ε) * Real.smoothTransition ((t - p / q) / (1 - p / q))
  have hf0 : ∀ t ≤ p / q, f t = ε := fun t ht => by
    simp [f, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 ha).le)]
  have hf1 : ∀ t, 1 ≤ t → f t = 1 := fun t ht => by
    simp only [f, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 ha)).2 (sub_le_sub_right ht _))]
    ring
  have hmono : Monotone f := fun s t hst => by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
      (sub_nonneg.2 hε1))
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 ha).le
  have hfpos : ∀ t, 0 < f t := fun t =>
    add_pos_of_pos_of_nonneg hε (mul_nonneg (sub_nonneg.2 hε1) (Real.smoothTransition.nonneg _))
  have hprof : RadialProfile f (p / q) :=
    { contDiff := contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
      pos := div_pos hp hq
      le_one := ha.le
      eq_zero := fun t ht => by rw [hf0 t ht, hf0 0 (div_pos hp hq).le]
      map_one := hf1 1 le_rfl
      factor_pos := fun t _ => hfpos t
      deriv_pos := fun t ht =>
        add_pos_of_pos_of_nonneg (hfpos t) (mul_nonneg hmono.deriv_nonneg ht.1) }
  obtain ⟨φ, hφ, hend⟩ := exists_isIsotopy_radialMap hprof hf1
  refine ⟨fun r => f (r / q), _,
    (hφ.conj (ContinuousLinearEquiv.smulLeft (Units.mk0 q hq.ne'))).mono
      (isCompact_closedBall _ _) ?_, fun y => ?_, fun r => hfpos _,
    fun r hr => hf0 _ (by gcongr), fun r hr => hf1 _ ((one_le_div hq).2 hr),
    fun r hr t _ hrt => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    show ‖q • z‖ ≤ q
    rw [norm_smul, Real.norm_of_nonneg hq.le]
    exact mul_le_of_le_one_right hq.le hz
  · show q • φ 1 (q⁻¹ • y) = f (‖y‖ / q) • y
    rw [hend, radialMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq.le), smul_comm,
      smul_inv_smul₀ hq.ne', inv_mul_eq_div]
  · exact mul_lt_mul hrt (hmono (by gcongr)) (hfpos _) ((mem_Ici.1 hr).trans hrt.le)

end Lasagna.GlTwo
