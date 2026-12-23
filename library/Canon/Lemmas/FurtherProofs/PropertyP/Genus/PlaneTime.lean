/-
The times on the ends of a covering of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PuncturedPlane

/-!
# Times on the ends of a covering of the plane

## Main definitions

* `FurtherProofs.PropertyP.outerTime`: the time far out in the plane.
* `FurtherProofs.PropertyP.PuncturedPlane.innerTime`: the time on the ends at the zeros.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Real

noncomputable section

namespace FurtherProofs.PropertyP

namespace PuncturedPlane

/-- The time far out in the plane. -/
def outerTime (z : ℂ) : ℝ := lateTime (log (‖z‖ ^ 2 / 9) / (4 * π))

theorem outerTime_outerPoint (s : ℂ) : outerTime (outerPoint s) = lateTime (s.re + 2) := by
  have h1 : ‖outerPoint s‖ ^ 2 / 9 = exp (4 * π * (s.re + 2)) := by
    rw [norm_outerPoint, mul_pow, ← exp_nat_mul]
    norm_num
    ring_nf
  rw [outerTime, h1, log_exp, mul_div_cancel_left₀ _ (by positivity)]

theorem outerTime_of_le {z : ℂ} (hz : ‖z‖ ≤ 3) : outerTime z = -1 := by
  refine lateTime_of_nonpos (div_nonpos_of_nonpos_of_nonneg (log_nonpos (by positivity) ?_)
    (by positivity))
  rw [div_le_one (by norm_num)]
  nlinarith [norm_nonneg z]

theorem exists_outerPoint_eq {z : ℂ} (hz : z ≠ 0) : ∃ s, outerPoint s = z := by
  refine ⟨Complex.log (z / 3) / (2 * π) - 2, ?_⟩
  have h1 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  rw [outerPoint, sub_add_cancel, mul_div_cancel₀ _ h1, Complex.exp_log (by simpa using hz)]
  exact mul_div_cancel₀ _ three_ne_zero

theorem contDiff_outerTime : ContDiff ℝ ∞ outerTime := contDiff_iff_contDiffAt.2 fun z => by
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z three_pos] with w hw
    exact outerTime_of_le (by simpa [hz] using (Metric.mem_ball.1 hw).le)
  · exact contDiff_lateTime.contDiffAt.comp z (((((contDiff_norm_sq ℝ).div_const 9).contDiffAt).log
      (by positivity)).div_const _)

/-- The slope of the time. -/
theorem abs_fderiv_outerTime_le {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    |fderiv ℝ outerTime z v| ≤ ‖v‖ / (2 * π * ‖z‖) := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 / 9) ((9 : ℝ)⁻¹ • 2 • innerSL ℝ z) z := by
    simpa only [div_eq_inv_mul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (9 : ℝ)⁻¹
  have h2 := (hasDerivAt_lateTime (log (‖z‖ ^ 2 / 9) / (4 * π))).comp_hasFDerivAt z
    ((h1.log (by positivity)).mul_const (4 * π)⁻¹)
  have h3 : fderiv ℝ outerTime z v = smoothTransition (log (‖z‖ ^ 2 / 9) / (4 * π) / 2) *
      (inner ℝ z v / (2 * π * ‖z‖ ^ 2)) := by
    refine (DFunLike.congr_fun h2.fderiv v).trans (congrArg (fun c : ℝ =>
      smoothTransition (log (‖z‖ ^ 2 / 9) / (4 * π) / 2) * c) ?_)
    simp
    field_simp
    ring
  rw [h3, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans ?_
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * π * ‖z‖ ^ 2), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z v)
    (by positivity : 0 ≤ 2 * π * ‖z‖)
  linarith

variable {k : ℕ} (Z : PuncturedPlane k)

theorem branch_branch (l : Fin Z.card) (z : ℂ) : Z.branch l (Z.branch l z) = z := by
  rcases Z.branch_eq l with h | h <;> simp [h]

theorem outerTime_inv_eq {w s : ℂ} (h : ‖w‖ = ‖Z.innerRoot s‖) :
    outerTime (3 * Z.radius * w⁻¹) = lateTime (s.re + 2) := by
  have h1 : ‖3 * Z.radius * w⁻¹‖ = ‖outerPoint s‖ := by
    rw [norm_mul (3 * (Z.radius : ℂ)), norm_inv, h, innerRoot, norm_mul (3 * (Z.radius : ℂ)),
      norm_inv, mul_inv, inv_inv]
    exact mul_inv_cancel_left₀ (norm_ne_zero_iff.2 Z.three_mul_radius_ne_zero) _
  rw [← outerTime_outerPoint, outerTime, h1, outerTime]

theorem exists_innerRoot_eq {w : ℂ} (hw : w ≠ 0) : ∃ s, Z.innerRoot s = w := by
  obtain ⟨s, hs⟩ := exists_outerPoint_eq (mul_ne_zero Z.three_mul_radius_ne_zero (inv_ne_zero hw))
  refine ⟨s, ?_⟩
  rw [innerRoot, hs, mul_inv, inv_inv, mul_inv_cancel_left₀ Z.three_mul_radius_ne_zero]

variable [NeZero k]

/-- The time far out has slope at most one. -/
theorem abs_frameDeriv_outerTime_le (i : Fin 2) (p : RootSpace k Z.toFun) :
    |frameDeriv (Z.frame) i (fun p => outerTime p.proj) p| ≤ 1 := by
  have h1 : frameDeriv (Z.frame) i (fun p => outerTime p.proj) p =
      fderiv ℝ outerTime p.proj (Z.factor p.proj • (![1, Complex.I] i : ℂ)) := by
    refine (mfderiv_comp_apply p
      ((contDiff_outerTime.contMDiff _).mdifferentiableAt (by simp))
      ((RootSpace.contMDiff_proj (n := ∞) p).mdifferentiableAt (by simp)) _).trans ?_
    rw [mfderiv_proj_frame, mfderiv_eq_fderiv]
    rfl
  rw [h1]
  rcases lt_or_ge ‖p.proj‖ 3 with h2 | h2
  · have h3 : outerTime =ᶠ[𝓝 p.proj] fun _ => -1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with z hz
      exact outerTime_of_le (le_of_lt hz)
    rw [h3.fderiv_eq]
    simp
  · have h3 : 0 < ‖p.proj‖ := by linarith
    refine (abs_fderiv_outerTime_le (norm_pos_iff.1 h3) _).trans ?_
    have h4 : ‖(![1, Complex.I] i : ℂ)‖ = 1 := by fin_cases i <;> simp
    rw [norm_smul, h4, Z.factor_of_ge h2, mul_one, norm_of_nonneg (by positivity),
      div_self (by positivity)]

/-- **The ends far out.** -/
theorem isSurfaceTime_outerTime :
    IsSurfaceTime (fun p : RootSpace k Z.toFun => outerTime p.proj) (Z.outerEnd) where
  contMDiff := contDiff_outerTime.comp_contMDiff RootSpace.contMDiff_proj
  height ζ s hs := by
    rw [Z.proj_outerEnd hs, outerTime_outerPoint, lateTime_of_ge (by linarith)]
    ring
  exists_eq p hp := by
    have h1 : 3 < ‖p.proj‖ := by
      by_contra! h1
      rw [outerTime_of_le h1] at hp
      linarith
    obtain ⟨s, hs⟩ := exists_outerPoint_eq (norm_pos_iff.1 (three_pos.trans h1))
    rw [← hs, outerTime_outerPoint] at hp ⊢
    have h2 : 0 < s.re := by linarith [lateTime_pos_iff.1 hp]
    have h3 := Z.outerRoot_ne_zero h1.le
    have h4 : (p.root / Z.outerRoot p.proj) ^ k = 1 := by
      rw [div_pow, Z.outerRoot_pow _ h1.le, p.root_pow, div_self (Z.toFun_proj_ne_zero p)]
    refine ⟨⟨Units.mk0 _ (div_ne_zero p.root_ne_zero h3), (mem_rootsOfUnity' k _).2 h4⟩, s, ?_,
      RootSpace.ext ((Z.proj_outerEnd h2 _).trans hs) ?_⟩
    · rw [lateTime_of_ge (by linarith)]
      ring
    · rw [Z.root_outerEnd h2, hs]
      exact div_mul_cancel₀ _ h3
  disjoint ζ ξ s s' hs hs' h := by
    have h1 := congrArg RootSpace.root h
    rw [Z.root_outerEnd hs, Z.root_outerEnd hs', ← Z.proj_outerEnd hs ζ, h,
      Z.proj_outerEnd hs'] at h1
    exact Subtype.ext (Units.ext (mul_right_cancel₀
      (Z.outerRoot_ne_zero (norm_outerPoint_ge hs'.le)) h1))

/-- The time on the ends at the zeros. -/
def innerTime (p : RootSpace k Z.toFun) : ℝ := outerTime (3 * Z.radius * p.root⁻¹)

/-- **The ends at the zeros.** -/
theorem isSurfaceTime_innerTime : IsSurfaceTime (Z.innerTime) (Z.innerEnd) where
  contMDiff p := ContDiffAt.comp_contMDiffAt (g := fun w => outerTime (3 * Z.radius * w⁻¹))
    (contDiff_outerTime.contDiffAt.comp _ (contDiffAt_const.mul (contDiffAt_inv ℝ p.root_ne_zero)))
    (RootSpace.contMDiff_root Z.contDiff_toFun.contMDiff p)
  height l s hs := by
    rw [innerTime, Z.root_innerEnd hs, Z.outerTime_inv_eq (Z.norm_branch l _),
      lateTime_of_ge (by linarith)]
    ring
  exists_eq p hp := by
    have key : ∀ s, ‖p.root‖ = ‖Z.innerRoot s‖ → Z.innerTime p = s.re ∧ 0 < s.re := fun s hs => by
      rw [innerTime, Z.outerTime_inv_eq hs] at hp ⊢
      have h1 := lateTime_pos_iff.1 hp
      rw [lateTime_of_ge h1.le]
      constructor <;> linarith
    obtain ⟨s, hs⟩ := Z.exists_innerRoot_eq p.root_ne_zero
    obtain ⟨l, w, hw, hw'⟩ := Z.exists_eq p.proj (by
      rw [← p.root_pow, ← hs]
      exact Z.norm_innerRoot_pow_lt (key s (congrArg norm hs.symm)).2.le)
    obtain ⟨t, ht⟩ := Z.exists_innerRoot_eq ((map_ne_zero (Z.branch l)).2 p.root_ne_zero)
    obtain ⟨h1, h2⟩ := key t (by rw [ht, norm_branch])
    refine ⟨l, t, h1.symm, RootSpace.ext ?_ ?_⟩
    · rw [Z.proj_innerEnd h2, innerPoint, ht, ← map_pow, p.root_pow, ← hw', Z.apply_eq l w hw,
        branch_branch]
    · rw [Z.root_innerEnd h2, ht, branch_branch]
  disjoint l m s s' hs hs' h := by
    have h1 := congrArg RootSpace.proj h
    rw [Z.proj_innerEnd hs, Z.proj_innerEnd hs'] at h1
    exact Z.eq_of_eq l m _ _ (Z.norm_innerRoot_pow_lt hs.le) (Z.norm_innerRoot_pow_lt hs'.le) h1

/-! ### The rest of the covering -/

theorem three_lt_norm {z : ℂ} (h : 0 < outerTime z) : 3 < ‖z‖ := by
  by_contra! h1
  rw [outerTime_of_le h1] at h
  linarith

variable {Z} {p : RootSpace k Z.toFun}

theorem one_le_norm_root (h : 3 ≤ ‖p.proj‖) : 1 ≤ ‖p.root‖ := by
  refine (Z.one_le_norm_outerRoot _ h).trans_eq ?_
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne k)).1 ?_
  rw [← norm_pow, ← norm_pow, Z.outerRoot_pow _ h, p.root_pow]

omit [NeZero k] in
theorem norm_inv_root : ‖3 * Z.radius * p.root⁻¹‖ = 3 * Z.radius / ‖p.root‖ := by
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, norm_of_nonneg Z.radius_pos.le,
    Complex.norm_ofNat, div_eq_mul_inv]

theorem norm_inv_root_le (h : 3 ≤ ‖p.proj‖) : ‖3 * Z.radius * p.root⁻¹‖ ≤ 3 := by
  have h1 := Z.radius_pos
  have h2 := Z.radius_lt_one
  rw [norm_inv_root]
  exact (div_le_self (by linarith) (one_le_norm_root h)).trans (by linarith)

/-- The ends far out do not meet the ends at the zeros. -/
theorem innerTime_eq_of_outerTime (h : 0 < outerTime p.proj) : Z.innerTime p = -1 :=
  outerTime_of_le (norm_inv_root_le (three_lt_norm h).le)

/-- The ends at the zeros do not meet the ends far out. -/
theorem outerTime_eq_of_innerTime (h : 0 < Z.innerTime p) : outerTime p.proj = -1 :=
  outerTime_of_le (le_of_not_gt fun h1 => (three_lt_norm h).not_ge (norm_inv_root_le h1.le))

theorem norm_le_of_outerTime_le {z : ℂ} {r : ℝ} (h : outerTime z ≤ r) :
    ‖z‖ ≤ 3 * exp (2 * π * (max r 0 + 2)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero]
    positivity
  · obtain ⟨s, rfl⟩ := exists_outerPoint_eq hz
    rw [norm_outerPoint]
    rw [outerTime_outerPoint] at h
    have h1 : s.re ≤ max r 0 := by
      rcases le_total s.re 0 with h2 | h2
      · exact h2.trans (le_max_right _ _)
      · rw [lateTime_of_ge (by linarith)] at h
        exact le_max_of_le_left (by linarith)
    gcongr

/-- The covering is compact up to the ends. -/
theorem isCompact_time_le (r : ℝ) :
    IsCompact {p : RootSpace k Z.toFun | Z.innerTime p ≤ r ∧ outerTime p.proj ≤ r} := by
  set R : ℝ := 3 * exp (2 * π * (max r 0 + 2))
  have hR : 0 < R := by positivity
  have hδ : 0 < 3 * Z.radius / R := div_pos (mul_pos three_pos Z.radius_pos) hR
  let S : Set (ℂ × ℂ) :=
    {q | ‖q.1‖ ≤ R} ∩ ({q | 3 * Z.radius / R ≤ ‖q.2‖} ∩ {q | Z.toFun q.1 = q.2 ^ k})
  have hS : IsCompact S := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      Z.toFun.continuous.continuousOn
    refine ((isCompact_closedBall (0 : ℂ) R).prod
      (isCompact_closedBall (0 : ℂ) (1 + C))).of_isClosed_subset
        ((isClosed_le (by fun_prop) continuous_const).inter ((isClosed_le continuous_const
          (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))) fun q hq => ?_
    have h1 : q.1 ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 hq.1
    refine ⟨h1, mem_closedBall_zero_iff.2 ?_⟩
    have h2 := hC q.1 h1
    rw [show Z.toFun q.1 = q.2 ^ k from hq.2.2, norm_pow] at h2
    rcases le_total ‖q.2‖ 1 with h3 | h3
    · linarith [pow_nonneg (norm_nonneg q.2) k]
    · linarith [le_self_pow₀ h3 (NeZero.ne k)]
  refine (RootSpace.isInducing_val.isCompact_preimage' hS fun q hq => ?_).of_isClosed_subset
    ((isClosed_le (Z.isSurfaceTime_innerTime).contMDiff.continuous continuous_const).inter
      (isClosed_le (Z.isSurfaceTime_outerTime).contMDiff.continuous continuous_const))
    fun p hp => ⟨norm_le_of_outerTime_le hp.2, ?_, p.root_pow.symm⟩
  · exact ⟨RootSpace.mk q.1 q.2 (norm_pos_iff.1 (hδ.trans_le hq.2.1)) hq.2.2, rfl⟩
  · have h1 := norm_le_of_outerTime_le hp.1
    rw [norm_inv_root] at h1
    show 3 * Z.radius / R ≤ ‖p.root‖
    rwa [div_le_comm₀ hR (norm_pos_iff.2 p.root_ne_zero)]

end PuncturedPlane

end FurtherProofs.PropertyP
