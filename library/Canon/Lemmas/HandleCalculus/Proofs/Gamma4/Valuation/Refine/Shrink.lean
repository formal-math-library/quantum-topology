/-
Shrinking a pocket to the standard puck.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Steady
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.FreeSide
import Canon.Lemmas.Manifold.GermExtension

/-!
# Shrinking pockets

Let the function of a marking of a pocket fall upwards wherever it is horizontally stationary
below the box level. Adding more and more of a function of the height squeezes the lower end of
the pocket into the solid cylinder; there the function of the marking gives way to that of the
cylinder, and the height part is brought down to that of the puck. All these pockets have their
tangencies below the cylinder with the inside above.

## Main results

* `HandleCalculus.Gamma4.IsPocket.exists_shrink`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm capProfile capWeight)

/-- The height part at the end of the shrinking. -/
def shrinkHeight (w : ℝ) : ℝ := 1 - capProfile (-3 - w)

/-- The weight which tells the lower part from the upper one. -/
def shrinkWeight (w : ℝ) : ℝ := Real.smoothTransition ((-5 / 2 - w) * (5 / 2))

/-- The height part is smooth. -/
theorem contDiff_shrinkHeight : ContDiff ℝ ∞ shrinkHeight :=
  contDiff_const.sub (Canon.Alexander.contDiff_capProfile.comp (contDiff_const.sub contDiff_id))

/-- The weight is smooth. -/
theorem contDiff_shrinkWeight : ContDiff ℝ ∞ shrinkWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

/-- The height part is not negative. -/
theorem shrinkHeight_nonneg (w : ℝ) : 0 ≤ shrinkHeight w :=
  sub_nonneg.2 (Canon.Alexander.capProfile_le_one _)

/-- The height part vanishes above height `-3`. -/
theorem shrinkHeight_of_le {w : ℝ} (h : -3 ≤ w) : shrinkHeight w = 0 := by
  rw [shrinkHeight, Canon.Alexander.capProfile_of_nonpos (by linarith), sub_self]

/-- The derivative of the height part is that of the cap profile. -/
theorem deriv_shrinkHeight (w : ℝ) : deriv shrinkHeight w = deriv capProfile (-3 - w) := by
  have h : HasDerivAt (fun w => capProfile (-3 - w)) (deriv capProfile (-3 - w) * -1) w :=
    (Canon.Alexander.contDiff_capProfile.differentiable (by simp) _).hasDerivAt.comp w
      ((hasDerivAt_id w).const_sub (-3))
  rw [(show HasDerivAt shrinkHeight _ w from h.const_sub 1).deriv]
  ring

/-- Above height `-3` it is flat. -/
theorem deriv_shrinkHeight_of_le {w : ℝ} (h : -3 ≤ w) : deriv shrinkHeight w = 0 :=
  IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun v => by
    rw [shrinkHeight_of_le h]
    exact shrinkHeight_nonneg v

/-- The height part does not increase. -/
theorem deriv_shrinkHeight_nonpos (w : ℝ) : deriv shrinkHeight w ≤ 0 := by
  rw [deriv_shrinkHeight]
  exact Canon.Alexander.antitone_capProfile.deriv_nonpos

/-- Below height `-3` it falls at least as fast as a straight line through that height. -/
theorem deriv_shrinkHeight_le {w : ℝ} (h : w < -3) :
    deriv shrinkHeight w ≤ -(shrinkHeight w / (-3 - w)) := by
  set t := -3 - w with ht
  have ht0 : 0 < t := by linarith
  have hw := (Canon.Alexander.contDiff_capWeight.differentiable (by simp) t).hasDerivAt
  have hd : HasDerivAt capProfile
      (deriv capWeight t + (-deriv capWeight t * (1 - t) + (1 - capWeight t) * -1)) t :=
    hw.add ((hw.const_sub 1).mul ((hasDerivAt_id t).const_sub 1))
  have hanti : deriv capWeight t ≤ 0 := Antitone.deriv_nonpos fun a b hab =>
    sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _
  have he : shrinkHeight w / t = 1 - capWeight t := by
    rw [div_eq_iff ht0.ne', shrinkHeight, ← ht, capProfile]
    ring
  rw [deriv_shrinkHeight, ← ht, hd.deriv, he]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hanti ht0.le]

/-- The height part grows downwards. -/
theorem shrinkHeight_anti {v w : ℝ} (h : v ≤ w) : shrinkHeight w ≤ shrinkHeight v :=
  sub_le_sub_left (Canon.Alexander.antitone_capProfile (by linarith)) 1

/-- Below height `-5` it is at least two. -/
theorem two_le_shrinkHeight {w : ℝ} (h : w ≤ -5) : 2 ≤ shrinkHeight w := by
  rw [shrinkHeight, capProfile, Canon.Alexander.capWeight_of_half_le (by linarith)]
  linarith

/-- The weight is between zero and one. -/
theorem shrinkWeight_mem (w : ℝ) : shrinkWeight w ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight vanishes, flatly, above height `-5/2`. -/
theorem shrinkWeight_of_le {w : ℝ} (h : -5 / 2 ≤ w) :
    shrinkWeight w = 0 ∧ deriv shrinkWeight w = 0 := by
  have h0 : shrinkWeight w = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  exact ⟨h0, IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun v => by
    rw [h0]
    exact (shrinkWeight_mem v).1⟩

/-- The weight is one, flatly, below height `-29/10`. -/
theorem shrinkWeight_of_ge {w : ℝ} (h : w ≤ -29 / 10) :
    shrinkWeight w = 1 ∧ deriv shrinkWeight w = 0 := by
  have h1 : shrinkWeight w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨h1, IsLocalMax.deriv_eq_zero <| Eventually.of_forall fun v => by
    rw [h1]
    exact (shrinkWeight_mem v).2⟩

/-- The function of a shrinking pocket, from the function `F` of its marking. -/
def shrinkFun (F : ℂ × ℝ → ℝ) (r s : ℝ) (p : ℂ × ℝ) : ℝ :=
  F p + (r * shrinkWeight p.2 * (wallFun p - F p) + s * shrinkHeight p.2)

/-- Its differential. -/
theorem fderiv_shrinkFun {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (r s : ℝ) (p v : ℂ × ℝ) :
    fderiv ℝ (shrinkFun F r s) p v =
      (1 - r * shrinkWeight p.2) * fderiv ℝ F p v +
        r * shrinkWeight p.2 * (2 * inner ℝ p.1 v.1) +
        (r * deriv shrinkWeight p.2 * (wallFun p - F p) + s * deriv shrinkHeight p.2) * v.2 := by
  have hFd := (hF.differentiable (by simp) p).hasFDerivAt
  have hg := (contDiff_wallFun.differentiable (by simp) p).hasFDerivAt
  have hβ : HasFDerivAt (fun q : ℂ × ℝ => shrinkWeight q.2)
      (deriv shrinkWeight p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    (contDiff_shrinkWeight.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_snd
  have hρ : HasFDerivAt (fun q : ℂ × ℝ => shrinkHeight q.2)
      (deriv shrinkHeight p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    (contDiff_shrinkHeight.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_snd
  have h := hFd.fun_add (((hβ.const_mul r).fun_mul (hg.fun_sub hFd)).fun_add (hρ.const_mul s))
  unfold shrinkFun
  rw [h.fderiv]
  simp [fderiv_wallFun]
  ring

namespace IsPocket

variable {K : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The function of a marking of a pocket through the solid cylinder. -/
theorem ballFun_slab (h : IsPocket K) (hφ : φ '' unitBall = K) {p : ℂ × ℝ}
    (hw : p.2 ∈ Ioo (-5 : ℝ) (-2)) :
    (‖p.1‖ < 1 → ballFun φ p < 0) ∧
      (‖p.1‖ = 1 → ballFun φ p = 0 ∧ 0 < fderiv ℝ (ballFun φ) p (p.1, 0)) := by
  have hc := (contDiff_ballFun φ).continuous
  have hK : ∀ q, q ∈ K ↔ ballFun φ q ≤ 0 := fun q => by rw [← hφ, image_unitBall_eq]; rfl
  have hcp : ∀ {v : ℝ}, v ≤ -2 → capProfile (v + 2) = 1 := fun hv =>
    Canon.Alexander.capProfile_of_nonpos (by linarith)
  have hin : ∀ q : ℂ × ℝ, ‖q.1‖ < 1 → q.2 ∈ Ioo (-5 : ℝ) (-2) → ballFun φ q < 0 := by
    intro q hq hqw
    have hsub : ball (0 : ℂ) 1 ×ˢ Ioo (-5 : ℝ) (-2) ⊆ interior K :=
      interior_maximal (fun y hy => h.solid y ⟨hy.2.1.le, by linarith [hy.2.2]⟩ (by
        rw [hcp hy.2.2.le, sq_le_one_iff₀ (norm_nonneg _)]
        exact (mem_ball_zero_iff.1 hy.1).le)) (isOpen_ball.prod isOpen_Ioo)
    have hm := hsub (show q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-5 : ℝ) (-2) from
      ⟨mem_ball_zero_iff.2 hq, hqw⟩)
    rw [← hφ, interior_image] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    show sqNorm (φ.symm (φ y)) - 1 < 0
    rw [φ.symm_apply_apply]
    exact sub_neg.2 hy
  have hwall : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → q.2 ∈ Ioo (-5 : ℝ) (-2) → ballFun φ q = 0 := by
    intro q hq hqw
    refine le_antisymm ((hK q).1 (h.solid q ⟨hqw.1.le, by linarith [hqw.2]⟩
      (by rw [hcp hqw.2.le, hq, one_pow]))) (not_lt.1 fun hlt => ?_)
    have ht : Tendsto (fun e : ℝ => ((1 + e) • q.1, q.2)) (𝓝[>] 0) (𝓝 q) :=
      ((((continuous_const.add continuous_id).smul continuous_const).prodMk
        continuous_const).tendsto' (0 : ℝ) q (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨e, he, he0 : 0 < e⟩ :=
      ((ht.eventually (hc.continuousAt.eventually_lt_const hlt)).and self_mem_nhdsWithin).exists
    have := h.column _ ((hK _).2 he.le) hqw.1.le
    simp only [hcp hqw.2.le, norm_smul, hq, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + e)]
      at this
    nlinarith
  refine ⟨fun h1 => hin p h1 hw, fun h1 => ⟨hwall p h1 hw, ?_⟩⟩
  have hd := (contDiff_ballFun φ).differentiable (by simp) p
  refine fderiv_radial_pos hd h1 (fderiv_ballFun_ne_zero φ (hwall p h1 hw)) ?_ ?_
  · filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hw] with q hq hq1
    exact hwall q hq1 hq
  · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
    refine hin _ ?_ (by simpa using hw)
    show ‖p.1 + t • p.1‖ < 1
    rw [show p.1 + t • p.1 = (1 + t) • p.1 by rw [add_smul, one_smul], norm_smul, h1, mul_one,
      Real.norm_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]

/-- The parameters of the shrinking: the height part comes in, the wall takes over, and the
height part goes down to one. -/
theorem shrink_params {S : ℝ} (hS : 1 ≤ S) (t : ℝ) :
    let r := Real.smoothTransition (3 * t - 1)
    let s := S * Real.smoothTransition (3 * t) + (1 - S) * Real.smoothTransition (3 * t - 2)
    r ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ s ∧ (r = 0 ∨ s = S ∨ r = 1 ∧ 1 ≤ s) := by
  intro r s
  have h1 := Real.smoothTransition.nonneg (3 * t)
  have h2 := Real.smoothTransition.le_one (3 * t - 2)
  have h3 := Real.smoothTransition.nonneg (3 * t - 2)
  refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  rcases le_or_gt t (1 / 3) with ht | ht
  · have hr : r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hs : s = S * Real.smoothTransition (3 * t) := by
      simp only [s, Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith)]
      ring
    exact ⟨hs ▸ mul_nonneg (by linarith) h1, Or.inl hr⟩
  have e1 : Real.smoothTransition (3 * t) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hs : s = S + (1 - S) * Real.smoothTransition (3 * t - 2) := by simp only [s, e1, mul_one]
  have hs1 : 1 ≤ s := by
    rw [hs]
    nlinarith [mul_nonneg (sub_nonneg.2 hS) (sub_nonneg.2 h2)]
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt t (2 / 3) with ht' | ht'
  · refine Or.inr (Or.inl ?_)
    rw [hs, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  · exact Or.inr (Or.inr ⟨Real.smoothTransition.one_of_one_le (by linarith), hs1⟩)

/-- For a large enough height part the functions of shrinking pockets fall upwards where they are
horizontally stationary. -/
theorem exists_shrink_bound (h : IsPocket K) (hφ : φ '' unitBall = K)
    (hrad : ∀ p ∈ K, p.2 < -5 / 2 → (∀ a : ℂ, fderiv ℝ (ballFun φ) p (a, 0) = 0) →
      fderiv ℝ (ballFun φ) p (0, 1) < 0) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, 0 ≤ s → (r = 0 ∨ s = S ∨ r = 1 ∧ 1 ≤ s) →
      ∀ p ∈ K, p.2 < -5 / 2 → shrinkFun (ballFun φ) r s p = 0 →
        (∀ a : ℂ, fderiv ℝ (shrinkFun (ballFun φ) r s) p (a, 0) = 0) →
        fderiv ℝ (shrinkFun (ballFun φ) r s) p (0, 1) < 0 := by
  set F := ballFun φ
  have hF : ContDiff ℝ ∞ F := contDiff_ballFun φ
  have hFd : ∀ v, Continuous fun q => fderiv ℝ F q v := fun v =>
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  let base : ℝ × (ℂ × ℝ) → ℝ := fun q => (1 - q.1) * F q.2 + q.1 * wallFun q.2
  let dbase : ℂ → ℝ × (ℂ × ℝ) → ℝ := fun a q =>
    (1 - q.1) * fderiv ℝ F q.2 (a, 0) + q.1 * (2 * inner ℝ q.2.1 a)
  have hbase : Continuous base :=
    ((continuous_const.sub continuous_fst).mul (hF.continuous.comp continuous_snd)).add
      (continuous_fst.mul (contDiff_wallFun.continuous.comp continuous_snd))
  have hdbase : ∀ a, Continuous (dbase a) := fun a =>
    ((continuous_const.sub continuous_fst).mul ((hFd _).comp continuous_snd)).add
      (continuous_fst.mul (continuous_const.mul
        ((continuous_fst.comp continuous_snd).inner continuous_const)))
  set slab := closedBall (0 : ℂ) 1 ×ˢ Icc (-4 : ℝ) (-3)
  set Z := Icc (0 : ℝ) 1 ×ˢ slab ∩ {q | dbase 1 q = 0 ∧ dbase Complex.I q = 0}
  have hZ : IsCompact Z := (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    isCompact_Icc)).inter_right ((isClosed_eq (hdbase _) continuous_const).inter
      (isClosed_eq (hdbase _) continuous_const))
  have hwall : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → ∀ w ∈ Ioo (-5 : ℝ) (-2),
      0 < (1 - r) * fderiv ℝ F (u, w) (u, 0) + r * (2 * inner ℝ u u) := by
    intro r hr u hu w hw
    obtain ⟨-, hpos⟩ := (h.ballFun_slab hφ (p := (u, w)) hw).2 hu
    rw [real_inner_self_eq_norm_sq, hu]
    rcases hr.1.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) hpos.le]
  have hneg : ∀ q ∈ Z, base q < 0 := by
    rintro ⟨r, u, w⟩ ⟨⟨hr, hu, hw⟩, hd1, hdI⟩
    rw [mem_closedBall_zero_iff] at hu
    have hw' : w ∈ Ioo (-5 : ℝ) (-2) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rcases hu.lt_or_eq with hu | hu
    · have h1 := (h.ballFun_slab hφ (p := (u, w)) hw').1 hu
      have h2 : wallFun (u, w) < 0 := by
        rw [wallFun, sub_neg, sq_lt_one_iff₀ (norm_nonneg _)]
        exact hu
      rcases hr.1.eq_or_lt with e | e
      · simp only [base, show r = 0 from e.symm]; linarith
      · simp only [base]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr.2) h1.le]
    · exfalso
      refine (hwall r hr u hu w hw').ne' ?_
      simp only [dbase] at hd1 hdI
      have e : ((u, 0) : ℂ × ℝ) = u.re • ((1 : ℂ), (0 : ℝ)) + u.im • (Complex.I, (0 : ℝ)) := by
        simp
      have e' : inner ℝ u u = u.re * inner ℝ u (1 : ℂ) + u.im * inner ℝ u Complex.I := by
        simp [Complex.inner, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [e, map_add, map_smul, map_smul, e', smul_eq_mul, smul_eq_mul]
      linear_combination u.re * hd1 + u.im * hdI
  obtain ⟨η, hη, hηZ⟩ : ∃ η > 0, ∀ q ∈ Z, base q ≤ -η := by
    rcases Z.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, by simp [e]⟩
    obtain ⟨q, hq, hmax⟩ := hZ.exists_isMaxOn e hbase.continuousOn
    exact ⟨-base q, neg_pos.2 (hneg q hq), fun y hy => (hmax hy).trans_eq (neg_neg _).symm⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-4 : ℝ))
    (b := -3))).exists_bound_of_continuousOn (hFd (0, 1)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, -3) ⟨by simp, by norm_num⟩)
  set t₀ := min 1 (η / (M + 1))
  have ht₀ : 0 < t₀ := lt_min one_pos (div_pos hη (by linarith))
  have hρ₀ : 0 < shrinkHeight (-3 - t₀) := by
    rw [shrinkHeight, show -3 - (-3 - t₀) = t₀ by ring, sub_pos]
    exact Canon.Alexander.capProfile_lt_one ht₀
  set S := 2 / shrinkHeight (-3 - t₀) + 1
  have hS1 : 1 ≤ S := by linarith [div_pos two_pos hρ₀]
  refine ⟨S, hS1, fun r hr s hs hcase p hp hw h0 hh => ?_⟩
  have hd := fderiv_shrinkFun hF r s p
  rw [hd]
  simp only [inner_zero_right, mul_zero, add_zero, mul_one]
  have hρ' := deriv_shrinkHeight_nonpos p.2
  have hh' : ∀ a : ℂ, (1 - r * shrinkWeight p.2) * fderiv ℝ F p (a, 0) +
      r * shrinkWeight p.2 * (2 * inner ℝ p.1 a) = 0 := fun a => by
    have := hh a
    rw [hd] at this
    simpa using this
  rcases eq_or_ne r 0 with rfl | hr0
  · have := hrad p hp hw fun a => by simpa using hh' a
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    nlinarith
  have hr' : 0 < r := lt_of_le_of_ne hr.1 hr0.symm
  rcases le_or_gt (-3) p.2 with h3 | h3
  · -- in the collar nothing is stationary
    exfalso
    have hw' : p.2 ∈ Ioo (-5 : ℝ) (-2) := ⟨by linarith, by linarith⟩
    have hl : r * shrinkWeight p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 (shrinkWeight_mem _).1,
        mul_le_one₀ hr.2 (shrinkWeight_mem _).1 (shrinkWeight_mem _).2⟩
    have hcol := h.column p hp hw'.1.le
    rw [Canon.Alexander.capProfile_of_nonpos (by linarith [hw'.2]),
      sq_le_one_iff₀ (norm_nonneg _)] at hcol
    simp only [shrinkFun, shrinkHeight_of_le h3, mul_zero, add_zero] at h0
    rcases hcol.lt_or_eq with hu | hu
    · have h1 := (h.ballFun_slab hφ hw').1 hu
      have h2 : wallFun p < 0 := by
        rw [wallFun, sub_neg, sq_lt_one_iff₀ (norm_nonneg _)]
        exact hu
      rcases hl.1.eq_or_lt with e | e
      · rw [← e] at h0
        simp only [F] at h0
        linarith
      · simp only [F] at h0
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hl.2) h1.le]
    · exact (hwall _ hl p.1 hu p.2 hw').ne' (hh' p.1)
  obtain ⟨e1, e1'⟩ := shrinkWeight_of_ge (show p.2 ≤ -29 / 10 by linarith)
  rw [e1'] at *
  simp only [e1, mul_one, mul_zero, zero_mul, zero_add]
  have hb : base (r, p) + s * shrinkHeight p.2 = 0 := by
    simp only [shrinkFun, e1, mul_one] at h0
    simp only [base]
    linear_combination h0
  rcases hcase with hc | hc | ⟨hc, hc'⟩
  · exact absurd hc hr0
  · have hb1 : -1 ≤ base (r, p) := by
      have hF1 : -1 ≤ F p := by
        show -1 ≤ sqNorm _ - 1
        unfold sqNorm
        nlinarith
      have hg1 : -1 ≤ wallFun p := by simp only [wallFun]; nlinarith
      simp only [base]
      nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (show (0 : ℝ) ≤ F p + 1 by linarith),
        mul_nonneg hr.1 (show (0 : ℝ) ≤ wallFun p + 1 by linarith)]
    have hSρ : shrinkHeight p.2 < shrinkHeight (-3 - t₀) := by
      have h2 : 2 ≤ S * shrinkHeight (-3 - t₀) := by
        rw [add_mul, div_mul_cancel₀ _ hρ₀.ne', one_mul]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left (le_refl S) hρ₀.le]
    have ht : -3 - p.2 < t₀ := by
      by_contra hle
      linarith [shrinkHeight_anti (show p.2 ≤ -3 - t₀ by linarith)]
    have hw4 : -4 < p.2 := by linarith [min_le_left (1 : ℝ) (η / (M + 1))]
    have hcol := h.column p hp (by linarith)
    rw [Canon.Alexander.capProfile_of_nonpos (by linarith), sq_le_one_iff₀ (norm_nonneg _)] at hcol
    have hslab : p ∈ slab := ⟨mem_closedBall_zero_iff.2 hcol, hw4.le, h3.le⟩
    have hd0 : ∀ a, dbase a (r, p) = 0 := fun a => by
      have := hh' a
      rw [e1, mul_one] at this
      exact this
    have hle := hηZ (r, p) ⟨⟨hr, hslab⟩, hd0 1, hd0 Complex.I⟩
    have hρ := deriv_shrinkHeight_le h3
    have hbd := (abs_le.1 (hM p hslab)).2
    have ht0 : 0 < -3 - p.2 := by linarith
    have hkey : s * deriv shrinkHeight p.2 ≤ -(η / (-3 - p.2)) := by
      calc s * deriv shrinkHeight p.2 ≤ s * -(shrinkHeight p.2 / (-3 - p.2)) :=
            mul_le_mul_of_nonneg_left hρ hs
        _ = -(s * shrinkHeight p.2 / (-3 - p.2)) := by ring
        _ ≤ -(η / (-3 - p.2)) := neg_le_neg (div_le_div_of_nonneg_right (by linarith) ht0.le)
    have hlt : M + 1 < η / (-3 - p.2) := by
      rw [lt_div_iff₀ ht0]
      have := (lt_div_iff₀ (show 0 < M + 1 by linarith)).1
        (ht.trans_le (min_le_right _ _))
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hbd (sub_nonneg.2 hr.2), mul_nonneg hr.1 hM0]
  · rw [hc, sub_self, zero_mul, zero_add, deriv_shrinkHeight]
    exact mul_neg_of_pos_of_neg (by linarith)
      (Canon.Alexander.deriv_capProfile_neg (by linarith))

/-- **Shrinking a pocket to the puck.** If the function of a marking of a pocket falls upwards
where it is horizontally stationary below height `-5/2`, a path of diffeomorphisms, resting above
that height and outside a given neighbourhood of the pocket, carries the pocket through subsets
of itself with tangencies below that height turned up, onto the puck. -/
theorem exists_shrink (h : IsPocket K) (hφ : φ '' unitBall = K)
    (hrad : ∀ p ∈ K, p.2 < -5 / 2 → (∀ a : ℂ, fderiv ℝ (ballFun φ) p (a, 0) = 0) →
      fderiv ℝ (ballFun φ) p (0, 1) < 0) {O : Set (ℂ × ℝ)} (hO : IsOpen O)
    (hKO : ∀ p ∈ K, p.2 ≤ -5 / 2 → p ∈ O) :
    ∃ Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Θ ∧ (∀ p, Θ 0 p = p) ∧
      (∀ t p, p ∉ O ∨ -5 / 2 ≤ p.2 → Θ t p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Θ t '' K ⊆ K ∧
        ∀ x τ, IsTangency (Θ t '' K) x τ → x.2 < -5 / 2 → τ < 0) ∧
      Θ 1 '' K = puckBall := by
  obtain ⟨S, hS, hbound⟩ := h.exists_shrink_bound hφ hrad
  set F := ballFun φ
  have hF : ContDiff ℝ ∞ F := contDiff_ballFun φ
  have hK : ∀ q, q ∈ K ↔ F q ≤ 0 := fun q => by rw [← hφ, image_unitBall_eq]; rfl
  obtain ⟨χ, hχ, hχ01, hχ1, C, -, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    h.isBall.isCompact (hO.union (isOpen_lt continuous_const continuous_snd))
    (fun p hp => (le_or_gt p.2 (-5 / 2)).imp (hKO p hp) id)
  let r : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  let s : ℝ → ℝ := fun t =>
    S * Real.smoothTransition (3 * t) + (1 - S) * Real.smoothTransition (3 * t - 2)
  have hst : ∀ c : ℝ, ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (3 * t - c) := fun c =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hr : ContDiff ℝ ∞ r := hst 1
  have hs : ContDiff ℝ ∞ s := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id))).add (contDiff_const.mul (hst 2))
  let H : ℝ × (ℂ × ℝ) → ℝ := fun q => F q.2 + χ q.2 *
    (r q.1 * shrinkWeight q.2.2 * (wallFun q.2 - F q.2) + s q.1 * shrinkHeight q.2.2)
  have hH : ContDiff ℝ ∞ H := (hF.comp contDiff_snd).add ((hχ.comp contDiff_snd).mul
    ((((hr.comp contDiff_fst).mul
        (contDiff_shrinkWeight.comp (contDiff_snd.comp contDiff_snd))).mul
      ((contDiff_wallFun.comp contDiff_snd).sub (hF.comp contDiff_snd))).add
      ((hs.comp contDiff_fst).mul
        (contDiff_shrinkHeight.comp (contDiff_snd.comp contDiff_snd)))))
  -- outside the pocket the functions are positive
  have hpos : ∀ t p, p ∉ K → 0 < H (t, p) := by
    intro t p hp
    obtain ⟨hr01, hs0, hcase⟩ := shrink_params hS t
    have hFp : 0 < F p := lt_of_not_ge fun hle => hp ((hK p).2 hle)
    have hρ := shrinkHeight_nonneg p.2
    set l := χ p * (r t * shrinkWeight p.2) with hl
    have hl0 : 0 ≤ l := mul_nonneg (hχ01 p).1 (mul_nonneg hr01.1 (shrinkWeight_mem _).1)
    have hl1 : l ≤ 1 := mul_le_one₀ (hχ01 p).2 (mul_nonneg hr01.1 (shrinkWeight_mem _).1)
      (mul_le_one₀ hr01.2 (shrinkWeight_mem _).1 (shrinkWeight_mem _).2)
    have e : H (t, p) = (1 - l) * F p + l * wallFun p + χ p * (s t * shrinkHeight p.2) := by
      simp only [H, hl]; ring
    rw [e]
    have hsρ : 0 ≤ χ p * (s t * shrinkHeight p.2) := mul_nonneg (hχ01 p).1 (mul_nonneg hs0 hρ)
    rcases lt_or_ge 0 (wallFun p) with hg | hg
    · rcases hl1.lt_or_eq with hlt | heq
      · nlinarith [mul_pos (sub_pos.2 hlt) hFp, mul_nonneg hl0 hg.le]
      · rw [heq]; linarith
    by_cases hl' : l = 0
    · rw [hl']; linarith
    have hu : ‖p.1‖ ≤ 1 := by
      rw [wallFun, sub_nonpos, sq_le_one_iff₀ (norm_nonneg _)] at hg
      exact hg
    have hw : p.2 < -5 := by
      by_contra hge
      rcases le_or_gt (-5 / 2) p.2 with h52 | h52
      · exact hl' (by rw [hl, (shrinkWeight_of_le h52).1, mul_zero, mul_zero])
      · refine hp (h.solid p ⟨not_lt.1 hge, by linarith⟩ ?_)
        rw [Canon.Alexander.capProfile_of_nonpos (by linarith)]
        exact pow_le_one₀ (norm_nonneg _) hu
    have hr0 : r t ≠ 0 := fun h0 => hl' (by rw [hl, h0, zero_mul, mul_zero])
    have hs1 : 1 ≤ s t := by
      rcases hcase with hc | hc | hc
      · exact absurd hc hr0
      · rw [show s t = S from hc]; exact hS
      · exact hc.2
    have hχl : l ≤ χ p := mul_le_of_le_one_right (hχ01 p).1
      (mul_le_one₀ hr01.2 (shrinkWeight_mem _).1 (shrinkWeight_mem _).2)
    have hg1 : -1 ≤ wallFun p := by simp only [wallFun]; nlinarith
    have h2 := two_le_shrinkHeight hw.le
    have h2' : 2 ≤ s t * shrinkHeight p.2 := by nlinarith
    have hc0 : 0 < χ p := lt_of_le_of_ne (hχ01 p).1 fun h0 => hl' (by rw [hl, ← h0, zero_mul])
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) hFp.le,
      mul_le_mul_of_nonneg_left h2' (hχ01 p).1, mul_le_mul_of_nonneg_left hg1 hl0]
  have hzeroK : ∀ t p, H (t, p) ≤ 0 → p ∈ K := fun t p hle =>
    by_contra fun hp => (hpos t p hp).not_ge hle
  -- near the pocket they are the functions of the shrinking
  have hnear : ∀ t p, p ∈ K →
      (fun y => H (t, y)) =ᶠ[𝓝 p] shrinkFun F (r t) (s t) := fun t p hp => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hp)] with y hy
    simp only [H, shrinkFun, hy, one_mul]
  have hslice : ∀ t p v, fderiv ℝ H (t, p) (0, v) = fderiv ℝ (fun y => H (t, y)) p v := by
    intro t p v
    have h := (hH.differentiable (by simp) (t, p)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right t p)
    rw [show fderiv ℝ (fun y => H (t, y)) p = _ from h.fderiv]
    rfl
  have hturn : ∀ t p, H (t, p) = 0 → p.2 < -5 / 2 →
      (∀ a : ℂ, fderiv ℝ (fun y => H (t, y)) p (a, 0) = 0) →
        fderiv ℝ (fun y => H (t, y)) p (0, 1) < 0 := by
    intro t p h0 hw hh
    have hp := hzeroK t p h0.le
    obtain ⟨hr01, hs0, hcase⟩ := shrink_params hS t
    rw [(hnear t p hp).fderiv_eq] at hh ⊢
    exact hbound _ hr01 _ hs0 hcase p hp hw ((hnear t p hp).eq_of_nhds.symm.trans h0) hh
  have hreg : ∀ t p, H (t, p) = 0 → fderiv ℝ (fun y => H (t, y)) p ≠ 0 := by
    intro t p h0 hd
    rcases lt_or_ge p.2 (-5 / 2) with hw | hw
    · have := hturn t p h0 hw fun a => by rw [hd]; rfl
      rw [hd] at this
      exact lt_irrefl _ this
    · have hp := hzeroK t p h0.le
      obtain ⟨e1, e1'⟩ := shrinkWeight_of_le hw
      have e2 := shrinkHeight_of_le (show -3 ≤ p.2 by linarith)
      have hF0 : F p = 0 := by
        simpa [(hnear t p hp).eq_of_nhds, shrinkFun, e1, e2] using h0
      refine fderiv_ballFun_ne_zero φ hF0 (ContinuousLinearMap.ext fun v => ?_)
      rw [(hnear t p hp).fderiv_eq] at hd
      have := DFunLike.congr_fun hd v
      rw [fderiv_shrinkFun hF, e1, e1', deriv_shrinkHeight_of_le (show -3 ≤ p.2 by linarith)]
        at this
      simpa using this
  obtain ⟨θ, θi, hθ, hθi, hl, hr', h0, hfix, hsign⟩ := exists_isotopy_resting hH
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod h.isBall.isCompact)
    (fun t ht p hp => ⟨ht, hzeroK t p hp.le⟩) fun t _ p hp => by
      by_contra! hall
      refine hreg t p hp (ContinuousLinearMap.ext fun v => ?_)
      rw [← hslice]
      exact hall v
  let Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toEquiv := ⟨θ t, θi t, hl t, hr' t⟩
      contMDiff_toFun := (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hθi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hH0 : ∀ p, H (0, p) = F p := fun p => by
    simp [H, r, s, Real.smoothTransition.zero_of_nonpos]
  have himg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, y ∈ Θ t '' K ↔ H (t, y) ≤ 0 := by
    intro t ht y
    obtain ⟨q, rfl⟩ : ∃ q, Θ t q = y := (Θ t).surjective y
    refine (Function.Injective.mem_set_image (f := ⇑(Θ t)) (Θ t).injective).trans ?_
    rw [hK, ← hH0]
    obtain ⟨h1, h2⟩ := hsign t ht q
    show _ ↔ H (t, θ t q) ≤ 0
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]
  refine ⟨Θ, ⟨hθ, hθi⟩, h0, fun t p hp => hfix p (fun u => ?_) t,
    fun t ht => ⟨fun y hy => hzeroK t y ((himg t ht y).1 hy), fun x τ hτ hx => ?_⟩, ?_⟩
  · have hconst : ∀ u' : ℝ, H (u', p) = H (u, p) := fun u' => by
      rcases le_or_gt (-5 / 2) p.2 with hw | hw
      · simp [H, (shrinkWeight_of_le hw).1, shrinkHeight_of_le (show -3 ≤ p.2 by linarith)]
      · have hpO : p ∉ O := hp.resolve_right hw.not_ge
        have hc : p ∉ C := fun hc => (hCU hc).elim hpO fun h' => by
          simp only [mem_ofPred_eq] at h'
          linarith
        simp [H, hχ0 p hc]
    have hd : HasDerivAt (fun u' : ℝ => H (u', p)) (fderiv ℝ H (u, p) (1, 0)) u :=
      (hH.differentiable (by simp) (u, p)).hasFDerivAt.comp_hasDerivAt_of_eq u
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u p)) rfl
    exact hd.unique ((hasDerivAt_const u (H (u, p))).congr_of_eventuallyEq
      (Eventually.of_forall hconst))
  · rw [← hφ, ← image_trans] at hτ
    obtain ⟨hx0, hxh, hxv⟩ := isTangency_image_iff.1 hτ
    have hxH : H (t, x) = 0 := by
      obtain ⟨q, rfl⟩ : ∃ q, Θ t q = x := (Θ t).surjective x
      rw [ballFun_trans, (Θ t).symm_apply_apply] at hx0
      exact ((hsign t ht q).1).1 ((hH0 q).trans hx0)
    have hHd : DifferentiableAt ℝ (fun y => H (t, y)) x :=
      (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    obtain ⟨l, hl, e⟩ := exists_pos_ratio (G := ballFun (φ.trans (Θ t))) hHd
      ((contDiff_ballFun _).differentiable (by simp) x) hxH hx0 (hreg t x hxH)
      (fderiv_ballFun_ne_zero _ hx0)
      (Eventually.of_forall fun y hy => by
        have hm : y ∈ φ.trans (Θ t) '' unitBall := by
          rw [image_trans, hφ, himg t ht]; exact hy.le
        rw [image_unitBall_eq] at hm
        exact hm)
    have hv : fderiv ℝ (fun y => H (t, y)) x (0, 1) < 0 := hturn t x hxH hx fun a => by
      have := hxh a
      rw [e, smul_apply, smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_left hl.ne'
    rw [e, smul_apply, smul_eq_mul] at hxv
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hle)
      (mul_nonpos_of_nonneg_of_nonpos hl.le hv.le)]
  · ext y
    rw [himg 1 ⟨zero_le_one, le_rfl⟩]
    have e : ∀ p ∈ K, H (1, p) = (1 - shrinkWeight p.2) * F p + shrinkWeight p.2 * wallFun p +
        shrinkHeight p.2 := fun p hp => by
      rw [(hnear 1 p hp).eq_of_nhds, shrinkFun]
      have h1 : r 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have h2 : s 1 = 1 := by
        simp only [s, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * 1 by norm_num),
          Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * 1 - 2 by norm_num)]
        ring
      rw [h1, h2]; ring
    constructor
    · intro hy
      have hyK := hzeroK 1 y hy
      rw [e y hyK] at hy
      have hy1 := h.le_neg_one y hyK
      rcases le_or_gt y.2 (-3) with hw | hw
      · rw [(shrinkWeight_of_ge (show y.2 ≤ -29 / 10 by linarith)).1] at hy
        simp only [wallFun, shrinkHeight] at hy
        have hcp : 0 ≤ capProfile (-3 - y.2) := le_trans (sq_nonneg ‖y.1‖) (by linarith)
        have hw4 : -4 ≤ y.2 := by
          by_contra hlt
          rw [Canon.Alexander.capProfile_eq_mul] at hcp
          nlinarith [Canon.Alexander.capFactor_pos (-3 - y.2)]
        refine ⟨⟨hw4, hy1⟩, ?_⟩
        rw [Canon.Alexander.capProfile_of_nonpos (show y.2 + 2 ≤ 0 by linarith), mul_one]
        linarith
      · refine ⟨⟨by linarith, hy1⟩, ?_⟩
        rw [Canon.Alexander.capProfile_of_nonpos (show -3 - y.2 ≤ 0 by linarith), one_mul]
        exact h.column y hyK (by linarith)
    · rintro ⟨⟨hw4, hy1⟩, hy⟩
      have hyK : y ∈ K := by
        refine h.solid y ⟨by linarith, hy1⟩ (hy.trans ?_)
        refine mul_le_of_le_one_left ?_ (Canon.Alexander.capProfile_le_one _)
        rw [Canon.Alexander.capProfile_eq_mul]
        exact mul_nonneg (by linarith) (Canon.Alexander.capFactor_pos _).le
      rw [e y hyK]
      rcases le_or_gt y.2 (-3) with hw | hw
      · rw [(shrinkWeight_of_ge (show y.2 ≤ -29 / 10 by linarith)).1]
        rw [Canon.Alexander.capProfile_of_nonpos (show y.2 + 2 ≤ 0 by linarith), mul_one] at hy
        simp only [wallFun, shrinkHeight]
        linarith
      · rw [shrinkHeight_of_le hw.le, add_zero]
        have hFy : F y ≤ 0 := (hK y).1 hyK
        rcases le_or_gt (-5 / 2) y.2 with h52 | h52
        · rw [(shrinkWeight_of_le h52).1]; linarith
        · have hg : wallFun y ≤ 0 := by
            rw [wallFun, sub_nonpos]
            exact (h.column y hyK (by linarith)).trans (Canon.Alexander.capProfile_le_one _)
          nlinarith [(shrinkWeight_mem y.2).1, (shrinkWeight_mem y.2).2]

end IsPocket

end HandleCalculus.Gamma4

end
