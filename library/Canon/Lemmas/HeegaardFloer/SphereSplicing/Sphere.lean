/-
Two maps of the strip that agree off a disc differ by a sphere.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# The sphere between two maps of the strip

Two maps `u` and `u'` of the strip that agree off a disc in its interior make up a sphere, `u'` on
one hemisphere and `u` on the other, and `u'` is `u` with this sphere spliced in: on a disc the
outer ring carries `u` squeezed radially, the middle ring `u` turned inside out and the core `u'`,
and the two copies of `u` cancel by a homotopy that rests on the boundary of the disc.

## Main results

* `HeegaardFloer.SphereSplicing.exists_isSpliced`: of two maps that agree off a disc the second is
  the first with a sphere spliced in.
-/

open Set Filter Topology unitInterval
open HeegaardFloer.StripRep (distFrom)

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {X : Type*}

/-- The factor by which the core of the disc is stretched. -/
private def stretch (ρ : ℝ) (a : I × ℂ) : ℝ :=
  (1 - a.1) * (2 + ρ / max ‖a.2‖ (ρ / 2)) + a.1

/-- The factor by which the rings about the core are scaled: the radius is folded. -/
private def fold (ρ : ℝ) (a : I × ℂ) : ℝ :=
  (|stretch ρ a * ‖a.2‖ - (2 - a.1) * ρ| + a.1 * ρ) / max ‖a.2‖ (ρ / 4)

/-- The homotopy on the disc of radius `ρ`, from `U` with the sphere attached to `U'`. -/
private def cancel (U U' : ℂ → X) (ρ : ℝ) (a : I × ℂ) : X :=
  if stretch ρ a * ‖a.2‖ ≤ ρ then U' (stretch ρ a • a.2) else U (fold ρ a • a.2)

variable {ρ : ℝ} {U U' : ℂ → X}

private theorem continuous_stretch (hρ : 0 < ρ) : Continuous (stretch ρ) := by
  unfold stretch
  have h (a : I × ℂ) : max ‖a.2‖ (ρ / 2) ≠ 0 := (lt_max_of_lt_right (by positivity)).ne'
  fun_prop (disch := exact h _)

private theorem continuous_fold (hρ : 0 < ρ) : Continuous (fold ρ) := by
  unfold fold
  have h (a : I × ℂ) : max ‖a.2‖ (ρ / 4) ≠ 0 := (lt_max_of_lt_right (by positivity)).ne'
  have := continuous_stretch hρ
  fun_prop (disch := exact h _)

private theorem stretch_mem (hρ : 0 < ρ) (a : I × ℂ) : 0 < stretch ρ a ∧ stretch ρ a ≤ 4 := by
  have h : 0 < max ‖a.2‖ (ρ / 2) := lt_max_of_lt_right (by positivity)
  have h1 : 0 < ρ / max ‖a.2‖ (ρ / 2) := by positivity
  have h2 : ρ / max ‖a.2‖ (ρ / 2) ≤ 2 := by
    rw [div_le_iff₀ h]
    linarith [le_max_right ‖a.2‖ (ρ / 2)]
  have := a.1.2.1
  have := a.1.2.2
  unfold stretch
  constructor <;> nlinarith

private theorem continuous_cancel [TopologicalSpace X] (hρ : 0 < ρ) (hU : Continuous U)
    (hU' : Continuous U') (h : ∀ z, ‖z‖ = ρ → U' z = U z) : Continuous (cancel U U' ρ) := by
  have hs := continuous_stretch hρ
  have hf := continuous_fold hρ
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun a ha => ?_
  obtain ⟨h0, h4⟩ := stretch_mem hρ a
  have hr : ρ / 4 ≤ ‖a.2‖ := by nlinarith [norm_nonneg a.2]
  have hr0 : 0 < ‖a.2‖ := by linarith
  have hfold : fold ρ a = stretch ρ a := by
    have h1 : ρ - (2 - a.1) * ρ ≤ 0 := by nlinarith [a.1.2.2]
    rw [fold, ha, max_eq_left hr, abs_of_nonpos h1, div_eq_iff hr0.ne', ha]
    ring
  rw [hfold]
  exact h _ (by rw [norm_smul, Real.norm_of_nonneg h0.le, ha])

private theorem cancel_zero {z : ℂ} (hρ : 0 < ρ) (hz : ρ / 2 ≤ ‖z‖) :
    cancel U U' ρ (0, z) = U ((2 - ρ / ‖z‖) • z) := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hs : stretch ρ (0, z) * ‖z‖ = 2 * ‖z‖ + ρ := by
    simp only [stretch, max_eq_left hz, Set.Icc.coe_zero]
    field_simp
    ring
  have hf : fold ρ (0, z) = 2 - ρ / ‖z‖ := by
    have h1 : 0 ≤ 2 * ‖z‖ + ρ - (2 - 0) * ρ := by linarith
    simp only [fold, hs, Set.Icc.coe_zero, max_eq_left (by linarith : ρ / 4 ≤ ‖z‖),
      abs_of_nonneg h1]
    field_simp
    ring
  rw [cancel, if_neg (by rw [hs]; linarith), hf]

private theorem cancel_one {z : ℂ} (hz : ‖z‖ ≤ ρ) : cancel U U' ρ (1, z) = U' z := by
  have hs : stretch ρ (1, z) = 1 := by simp [stretch]
  rw [cancel, if_pos (by rwa [hs, one_mul]), hs, one_smul]

private theorem cancel_of_norm_eq {z : ℂ} (hρ : 0 < ρ) (hz : ‖z‖ = ρ) (h : U' z = U z) (t : I) :
    cancel U U' ρ (t, z) = U z := by
  have hs : stretch ρ (t, z) = 3 - 2 * t := by
    simp only [stretch, hz, max_eq_left (by linarith : ρ / 2 ≤ ρ), div_self hρ.ne']
    ring
  have hf : fold ρ (t, z) = 1 := by
    have h1 : 0 ≤ (3 - 2 * t) * ρ - (2 - t) * ρ := by nlinarith [t.2.2]
    simp only [fold, hs, hz, max_eq_left (by linarith : ρ / 4 ≤ ρ), abs_of_nonneg h1]
    field_simp
    ring
  rw [cancel, hf, one_smul, hs, ite_eq_right_iff]
  intro ht
  have : (t : ℝ) = 1 := le_antisymm t.2.2 (by simp only [hz] at ht; nlinarith)
  rw [this, ← h]
  norm_num

/-- The core of the disc, the open disc of radius `ρ / 2`, as the plane of the sphere. -/
private def core (ρ : ℝ) (w : ℂ) : ℂ := (ρ / 2 / (1 + ‖w‖)) • w

private theorem core_div {z : ℂ} (hz : ‖z‖ < ρ / 2) :
    core ρ (z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ)) = z := by
  have h0 : 0 < ρ / 2 - ‖z‖ := by linarith
  have h1 : 0 < ρ := by linarith [norm_nonneg z]
  have hw : z / ((ρ / 2 - ‖z‖ : ℝ) : ℂ) = (ρ / 2 - ‖z‖)⁻¹ • z := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hn : 1 + ‖(ρ / 2 - ‖z‖)⁻¹ • z‖ = ρ / 2 * (ρ / 2 - ‖z‖)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    linear_combination -(mul_inv_cancel₀ h0.ne')
  rw [core, hw, hn, smul_smul, div_mul_cancel_left₀ (by positivity), inv_inv,
    mul_inv_cancel₀ h0.ne', one_smul]

private theorem tendsto_core [TopologicalSpace X] (hρ : 0 < ρ) (hU : Continuous U) :
    Tendsto (fun w => cancel U U' ρ (0, core ρ w)) (coclosedCompact ℂ) (𝓝 (U 0)) := by
  rw [coclosedCompact_eq_cocompact]
  have hfar := tendsto_norm_cocompact_atTop (E := ℂ)
  have hcore (w : ℂ) : ‖core ρ w‖ = ρ / 2 * ‖w‖ / (1 + ‖w‖) := by
    rw [core, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hring : ∀ᶠ w in cocompact ℂ, cancel U U' ρ (0, core ρ w) =
      U (fold ρ (0, core ρ w) • core ρ w) ∧
      ‖fold ρ (0, core ρ w) • core ρ w‖ = 2 * ρ / (1 + ‖w‖) := by
    filter_upwards [hfar.eventually_gt_atTop 1] with w hw
    have h1 : ρ / 4 < ‖core ρ w‖ := by
      rw [hcore, lt_div_iff₀ (by positivity)]
      nlinarith
    have h2 : ‖core ρ w‖ ≤ ρ / 2 := by
      rw [hcore, div_le_iff₀ (by positivity)]
      nlinarith
    have h0 : 0 < ‖core ρ w‖ := by linarith
    have hs : stretch ρ (0, core ρ w) = 4 := by
      simp only [stretch, max_eq_right h2, Set.Icc.coe_zero]
      field_simp
      norm_num
    have h3 : 4 * ‖core ρ w‖ - (2 - 0) * ρ ≤ 0 := by linarith
    refine ⟨by rw [cancel, if_neg (by rw [hs]; linarith)], ?_⟩
    have hf : fold ρ (0, core ρ w) = (2 * ρ - 4 * ‖core ρ w‖) / ‖core ρ w‖ := by
      simp only [fold, hs, Set.Icc.coe_zero, abs_of_nonpos h3, max_eq_left h1.le]
      ring
    rw [hf, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h0.le),
      div_mul_cancel₀ _ h0.ne', hcore]
    field_simp
    ring
  refine Tendsto.congr' (hring.mono fun w hw => hw.1.symm) (hU.continuousAt.tendsto.comp ?_)
  exact squeeze_zero_norm' (hring.mono fun w hw => hw.2.le)
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hfar))

/-- Two maps of the strip that agree off a disc in its interior can be read on the plane, pressed
radially onto the disc. -/
private theorem exists_pressed [TopologicalSpace X] {u u' : ℝ × ℝ → X} {c : ℝ × ℝ} (hρ : 0 < ρ)
    (hdisc : ∀ q, distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hu : ContinuousOn u strip) (hu' : ContinuousOn u' strip)
    (h : ∀ q ∈ strip, ρ ≤ distFrom c q → u' q = u q) :
    ∃ P : ℂ → ℝ × ℝ, Continuous (u ∘ P) ∧ Continuous (u' ∘ P) ∧
      (∀ z, ‖z‖ = ρ → (u' ∘ P) z = (u ∘ P) z) ∧
      ∀ z, ‖z‖ ≤ ρ → P z = c + Complex.equivRealProdCLM z := by
  let e := Complex.equivRealProdCLM
  have hdist (z : ℂ) : distFrom c (c + e z) = ‖z‖ := by
    change ‖e.symm (c + e z) - e.symm c‖ = _
    rw [← map_sub, add_sub_cancel_left, e.symm_apply_apply]
  have hm (z : ℂ) : 0 < max ρ ‖z‖ := lt_max_of_lt_left hρ
  have hP : Continuous fun z : ℂ => c + e ((ρ / max ρ ‖z‖) • z) := by
    have h0 (z : ℂ) := (hm z).ne'
    fun_prop (disch := exact h0 _)
  have hPs (z : ℂ) : c + e ((ρ / max ρ ‖z‖) • z) ∈ strip := by
    refine prod_mono_left Ioo_subset_Icc_self (hdisc _ ?_)
    rw [hdist, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (hm z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  have hPz {z : ℂ} (hz : ‖z‖ ≤ ρ) : c + e ((ρ / max ρ ‖z‖) • z) = c + e z := by
    rw [max_eq_left hz, div_self hρ.ne', one_smul]
  exact ⟨_, hu.comp_continuous hP hPs, hu'.comp_continuous hP hPs,
    fun z hz => h _ (hPs z) (by beta_reduce; rw [hPz hz.le, hdist, hz]), fun z hz => hPz hz⟩

/-- Of two maps of the strip that agree off a disc in its interior the second is the first with a
sphere spliced in. -/
theorem exists_isSpliced [TopologicalSpace X] {u u' : ℝ × ℝ → X} {c : ℝ × ℝ} (hρ : 0 < ρ)
    (hdisc : ∀ q, distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hu : ContinuousOn u strip) (hu' : ContinuousOn u' strip)
    (h : ∀ q ∈ strip, ρ ≤ distFrom c q → u' q = u q) :
    ∃ S : C(OnePoint ℂ, X), StripRep.IsSpliced u u' S c ρ := by
  let e := Complex.equivRealProdCLM
  have hdist (q : ℝ × ℝ) : distFrom c q = ‖e.symm (q - c)‖ := by rw [map_sub]; rfl
  obtain ⟨P, hU, hU', hUU, hPz⟩ := exists_pressed hρ hdisc hu hu' h
  have hPq {q : ℝ × ℝ} (hq : distFrom c q ≤ ρ) : P (e.symm (q - c)) = q := by
    rw [hPz _ (by rwa [← hdist]), e.apply_symm_apply, add_sub_cancel]
  have hK := continuous_cancel hρ hU hU' hUU
  have hcore : Continuous (core ρ) := by
    have h0 (w : ℂ) : 1 + ‖w‖ ≠ 0 := by positivity
    unfold core
    fun_prop (disch := exact h0 _)
  -- the homotopy
  let H (t : ℝ) (q : ℝ × ℝ) : X := if distFrom c q ≤ ρ then
    cancel (u ∘ P) (u' ∘ P) ρ (projIcc 0 1 zero_le_one t, e.symm (q - c)) else u q
  have hrest {q : ℝ × ℝ} (hr : ρ ≤ distFrom c q) (t : ℝ) : H t q = u q := by
    by_cases hr' : distFrom c q ≤ ρ
    · have hn : ‖e.symm (q - c)‖ = ρ := by rw [← hdist, le_antisymm hr' hr]
      rw [← hPq hr', ← Function.comp_apply (f := u), ← cancel_of_norm_eq hρ hn (hUU _ hn), hPq hr']
      exact if_pos hr'
    · exact if_neg hr'
  refine ⟨OnePoint.continuousMapMk ⟨fun w => cancel (u ∘ P) (u' ∘ P) ρ (0, core ρ w), by fun_prop⟩
    _ (tendsto_core hρ hU), hρ, hdisc, ?_, H, ?_, fun q hq => ⟨?_, ?_, fun hr t _ => hrest hr t⟩⟩
  · change (u ∘ P) 0 = u c
    rw [Function.comp_apply, hPz _ (by simpa using hρ.le), map_zero, add_zero]
  · have hd : Continuous fun a : ℝ × ℝ × ℝ => distFrom c a.2 := by
      simp only [hdist]
      fun_prop
    refine ContinuousOn.if (fun a ha => ?_) (Continuous.continuousOn (by fun_prop))
      ((hu.comp continuousOn_snd fun a ha => ha.2).mono inter_subset_left)
    have hq : distFrom c a.2 = ρ := frontier_le_subset_eq hd continuous_const ha.2
    exact (if_pos hq.le).symm.trans (hrest hq.ge a.1)
  · have hz : Complex.equivRealProd.symm q - Complex.equivRealProd.symm c = e.symm (q - c) := by
      rw [map_sub]
      rfl
    rw [StripRep.attachSphere, hz, ← hdist]
    by_cases hr : ρ ≤ distFrom c q
    · rw [if_pos hr, hrest hr]
    · rw [if_neg hr]
      rw [not_le] at hr
      refine (if_pos hr.le).trans ?_
      rw [show projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from projIcc_left _]
      split_ifs with hr2
      · have h0 : 0 < distFrom c q := by linarith
        have h1 : ‖(2 - ρ / distFrom c q) • e.symm (q - c)‖ ≤ ρ := by
          have h2 : 0 ≤ 2 - ρ / distFrom c q := by
            rw [sub_nonneg, div_le_iff₀ h0]
            linarith
          rw [norm_smul, Real.norm_of_nonneg h2, ← hdist, sub_mul, div_mul_cancel₀ _ h0.ne']
          linarith
        rw [hdist] at hr2
        rw [cancel_zero hρ hr2, Function.comp_apply, ← hdist, hPz _ h1, map_smul,
          e.apply_symm_apply]
      · rw [hdist, not_le] at hr2
        rw [hdist]
        exact congrArg (fun z => cancel (u ∘ P) (u' ∘ P) ρ (0, z)) (core_div hr2).symm
  · by_cases hr : distFrom c q ≤ ρ
    · refine (if_pos hr).trans ?_
      rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = 1 from projIcc_right _,
        cancel_one (by rwa [← hdist]), Function.comp_apply, hPq hr]
    · rw [hrest (not_le.1 hr).le, h q hq (not_le.1 hr).le]

end HeegaardFloer.SphereSplicing
