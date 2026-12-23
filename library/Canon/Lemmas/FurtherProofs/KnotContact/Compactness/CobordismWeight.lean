/-
A weight for the almost complex structure of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Composite
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PullBackArea
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The weight of a cobordism

Below the structure is cylindrical and the weight is `F (‖p‖) / ‖p‖` with a function `F` that is one
for small covectors and a multiple of `‖p‖` near the end of this part.  In the middle the weight is
constant, so that the energy is a multiple of `dp ∧ dq`.  Above, the structure is the pull-back of a
cylindrical one, and the weight is that of a function that becomes constant again.

## Main results

* `KnotContact.Compactness.area_radial`: the energy of the form `F (‖p‖) p dq / ‖p‖`.
* `KnotContact.Compactness.exists_forall_isTwoEnded`, `KnotContact.Compactness.exists_isTwoEnded`:
  the weight.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact.Compactness

/-- A smooth function that is `A` up to `a` and `B` from `b` on, and grows if these two do. -/
theorem exists_profile {A B : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hAB : ∀ t ∈ Icc a b, A t ≤ B t) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t ≤ a, F t = A t) ∧ (∀ t, b ≤ t → F t = B t) ∧
      ∀ t, (0 < A t → 0 < B t → 0 < F t) ∧ (0 ≤ deriv A t → 0 ≤ deriv B t → 0 ≤ deriv F t ∧
        (a < t → 0 < deriv B t → 0 < deriv F t) ∧ (t < b → 0 < deriv A t → 0 < deriv F t)) := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a)) with hσ
  have hba : 0 < b - a := sub_pos.2 hab
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσm : Monotone σ := fun t t' h => Real.smoothTransition.monotone (by gcongr)
  have h0 (t : ℝ) : σ t = 0 ↔ t ≤ a := by
    rw [hσ, Real.smoothTransition.zero_iff_nonpos, div_le_iff₀ hba, zero_mul, sub_nonpos]
  have h1 (t : ℝ) : σ t = 1 ↔ b ≤ t := by
    rw [hσ, Real.smoothTransition.eq_one_iff_one_le, one_le_div hba, sub_le_sub_iff_right]
  have hσ0 (t : ℝ) : 0 ≤ σ t := Real.smoothTransition.nonneg _
  have hσ1 (t : ℝ) : 0 ≤ 1 - σ t := sub_nonneg.2 (Real.smoothTransition.le_one _)
  refine ⟨fun t => (1 - σ t) * A t + σ t * B t, by fun_prop, fun t ht => by simp [(h0 t).2 ht],
    fun t ht => by simp [(h1 t).2 ht], fun t => ⟨fun hA0 hB0 => convex_Ioi (0 : ℝ) hA0 hB0 (hσ1 t)
      (hσ0 t) (sub_add_cancel _ _), fun hA0 hB0 => ?_⟩⟩
  have hs := (hσc.differentiable (by simp) t).hasDerivAt
  have h2 := ((hs.const_sub 1).mul (hA.differentiable (by simp) t).hasDerivAt).add
    (hs.mul (hB.differentiable (by simp) t).hasDerivAt)
  have h3 : 0 ≤ deriv σ t * (B t - A t) := by
    by_cases ht : t ∈ Icc a b
    · exact mul_nonneg hσm.deriv_nonneg (sub_nonneg.2 (hAB t ht))
    have h4 : deriv σ t = 0 := by
      rcases lt_or_ge t a with h | h
      · have : σ =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [gt_mem_nhds h] with t' ht' using (h0 t').2 ht'.le
        simp [this.deriv_eq]
      · have : σ =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [lt_mem_nhds (not_le.1 fun h' => ht ⟨h, h'⟩)] with t' ht' using
            (h1 t').2 ht'.le
        simp [this.deriv_eq]
    rw [h4, zero_mul]
  have h4 : (1 - σ t) * deriv A t + σ t * deriv B t ≤
      deriv (fun t => (1 - σ t) * A t + σ t * B t) t := by
    refine le_of_le_of_eq ?_ h2.deriv.symm
    linarith
  have h5 := mul_nonneg (hσ1 t) hA0
  have h6 := mul_nonneg (hσ0 t) hB0
  refine ⟨(add_nonneg h5 h6).trans h4, fun ht hB1 => h4.trans_lt' ?_, fun ht hA1 => h4.trans_lt' ?_⟩
  · exact add_pos_of_nonneg_of_pos h5 (mul_pos ((hσ0 t).lt_of_ne fun e =>
      ht.not_ge ((h0 t).1 e.symm)) hB1)
  · exact add_pos_of_pos_of_nonneg (mul_pos ((hσ1 t).lt_of_ne fun e =>
      ht.not_ge ((h1 t).1 (sub_eq_zero.1 e.symm).symm)) hA1) h6

/-- The energy depends only on the weight near a point. -/
theorem Target.area_congr {S T : Target} {x : Phase} (h : S.weight =ᶠ[𝓝 x] T.weight) (v w : Phase) :
    S.area x v w = T.area x v w := by
  rw [Target.area, Target.area, h.fderiv_eq, h.eq_of_nhds]

section Radial

variable {J J' : Phase → Phase →L[ℝ] Phase} {x : Phase} {F : ℝ → ℝ}

theorem hasFDerivAt_radial (hx : x.2 ≠ 0) (hF : DifferentiableAt ℝ F ‖x.2‖) :
    HasFDerivAt (fun y : Phase => F ‖y.2‖ * ‖y.2‖⁻¹)
      (((deriv F ‖x.2‖ * ‖x.2‖⁻¹ - F ‖x.2‖ * ‖x.2‖⁻¹ ^ 2) * ‖x.2‖⁻¹) •
        (innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ Space Space)) x := by
  refine ((hF.hasDerivAt.mul (hasDerivAt_inv (norm_ne_zero_iff.2 hx))).comp_hasFDerivAt x
    (hasFDerivAt_norm_snd hx)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- The energy of the form `F (‖p‖) p dq / ‖p‖` for a cylindrical structure. -/
theorem area_radial (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (hF : DifferentiableAt ℝ F ‖x.2‖)
    (v : Phase) : Target.area ⟨J', fun y => F ‖y.2‖ * ‖y.2‖⁻¹⟩ x v (J x v) =
      deriv F ‖x.2‖ * (⟪x.2, v.2⟫ ^ 2 / ‖x.2‖ ^ 3 + ⟪x.2, v.1⟫ ^ 2 / ‖x.2‖) +
        F ‖x.2‖ * liouvillePairing (contactPart x v) (contactPart x (J x v)) := by
  have hr : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hT : (⟨J, fun y => ‖y.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [← Target.area_eq hT hx, Target.area, Target.area, fderiv_weight hT hx, fderiv_weight hT hx,
    (hasFDerivAt_radial hx hF).fderiv, hJ.inner_apply_fst hx]
  simp [hJ.inner_apply_snd hx]
  field_simp
  ring

theorem area_radial_nonneg (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (hF : DifferentiableAt ℝ F ‖x.2‖)
    (h0 : 0 < F ‖x.2‖) (h1 : 0 ≤ deriv F ‖x.2‖) (v : Phase) :
    0 ≤ Target.area ⟨J', fun y => F ‖y.2‖ * ‖y.2‖⁻¹⟩ x v (J x v) := by
  obtain ⟨c, hc, h⟩ := hJ.exists_le_liouvillePairing_contactPart ‖x.1‖
  have h2 : 0 ≤ liouvillePairing (contactPart x v) (contactPart x (J x v)) :=
    (by positivity : 0 ≤ c * ‖contactPart x v‖ ^ 2).trans (h x hx le_rfl v)
  rw [area_radial hJ hx hF]
  positivity

theorem area_radial_pos (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (hF : DifferentiableAt ℝ F ‖x.2‖)
    (h0 : 0 < F ‖x.2‖) (h1 : 0 < deriv F ‖x.2‖) {v : Phase} (hv : v ≠ 0) :
    0 < Target.area ⟨J', fun y => F ‖y.2‖ * ‖y.2‖⁻¹⟩ x v (J x v) := by
  obtain ⟨c, hc, h⟩ := hJ.exists_le_liouvillePairing_contactPart ‖x.1‖
  have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  refine lt_of_lt_of_le ?_ ((area_radial hJ hx hF v).ge.trans' (add_le_add_right
    (mul_le_mul_of_nonneg_left (h x hx le_rfl v) h0.le) _))
  by_contra! h2
  have h3 : 0 ≤ F ‖x.2‖ * (c * ‖contactPart x v‖ ^ 2) := by positivity
  have h4 : ⟪x.2, v.2⟫ ^ 2 / ‖x.2‖ ^ 3 + ⟪x.2, v.1⟫ ^ 2 / ‖x.2‖ ≤ 0 := by
    by_contra! h5
    linarith [mul_pos h1 h5]
  have h5 : ⟪x.2, v.2⟫ ^ 2 / ‖x.2‖ ^ 3 = 0 ∧ ⟪x.2, v.1⟫ ^ 2 / ‖x.2‖ = 0 :=
    (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 (h4.antisymm (by positivity))
  have h6 : contactPart x v = 0 := by
    rw [h5.1, h5.2, add_zero, mul_zero, zero_add] at h2
    simpa [h0.ne', hc.ne'] using h2.antisymm h3
  have h7 : ⟪v.2, x.2⟫ = 0 := by simpa [hr.ne', real_inner_comm] using h5.1
  have h8 : ⟪v.1, x.2⟫ = 0 := by simpa [hr.ne', real_inner_comm] using h5.2
  rw [contactPart, real_inner_smul_right, real_inner_smul_right, h7, h8] at h6
  refine hv (Prod.ext ?_ ?_)
  · simpa using congrArg Prod.fst h6
  · simpa [hr.ne'] using congrArg Prod.snd h6

/-- The same for a structure and a form that are pulled back. -/
theorem area_radial_pullBack (hJ : IsCylindrical J) (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    {f : Phase → ℝ} (hx : x.2 ≠ 0)
    (hf : f =ᶠ[𝓝 x] fun y => F ‖(cotangentLift φ y).2‖ * ‖(cotangentLift φ y).2‖⁻¹)
    (hF : DifferentiableAt ℝ F ‖(cotangentLift φ x).2‖) (h0 : 0 < F ‖(cotangentLift φ x).2‖)
    (h1 : 0 ≤ deriv F ‖(cotangentLift φ x).2‖) (v : Phase) :
    0 ≤ Target.area ⟨J', f⟩ x v (pullBack (cotangentLift φ) J x v) ∧
      (0 < deriv F ‖(cotangentLift φ x).2‖ → v ≠ 0 →
        0 < Target.area ⟨J', f⟩ x v (pullBack (cotangentLift φ) J x v)) := by
  set T : Target := ⟨J, fun y => F ‖y.2‖ * ‖y.2‖⁻¹⟩
  have hx' := cotangentLift_snd_ne_zero φ hx
  rw [Target.area_congr (T := T.pullBack φ 1)
      (hf.trans (.of_eq (funext fun y => (one_mul _).symm))),
    Target.area_pullBack _ (hasFDerivAt_radial hx' hF).differentiableAt, one_mul,
    fderiv_pullBack_apply]
  refine ⟨area_radial_nonneg hJ hx' hF h0 h1 _, fun h2 hv => area_radial_pos hJ hx' hF h0 h2
    fun h3 => hv ?_⟩
  rw [← (isInvertible_fderiv_cotangentLift φ x).inverse_apply_self v, h3, map_zero]

end Radial

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- The lift of the diffeomorphism of a cobordism does not shrink covectors much. -/
theorem exists_mul_norm_le (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) :
    ∃ m > 0, ∀ x : Phase, m * ‖x.2‖ ≤ ‖(cotangentLift C.map x).2‖ := by
  obtain ⟨R, hR⟩ := C.far
  have hK : IsCompact (Metric.closedBall (0 : Space) R ×ˢ Metric.sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le'
    (contDiff_cotangentLift C.map).continuous.snd.norm.continuousOn (a := 0) fun x hx =>
      norm_pos_iff.2 (cotangentLift_snd_ne_zero C.map (ne_zero_of_mem_unit_sphere ⟨x.2, hx.2⟩))
  refine ⟨min m 1, lt_min hm one_pos, fun x => ?_⟩
  rcases eq_or_ne x.2 0 with h0 | h0
  · simp [h0]
  have hr := norm_pos_iff.2 h0
  rcases le_or_gt ‖x.1‖ R with h | h
  · have h1 := hmK (scaleFibre ‖x.2‖⁻¹ x) ⟨by simpa [scaleFibre] using h,
      by simp [scaleFibre, norm_smul, hr.ne']⟩
    rw [cotangentLift_scaleFibre, scaleFibre, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul,
      le_div_iff₀ hr] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans h1
  · have h1 : C.map =ᶠ[𝓝 x.1] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with q hq using
        (hR (q, x.2) h0 hq.le).1
    rw [(cotangentLift_eventuallyEq h1).eq_of_nhds]
    exact mul_le_of_le_one_left hr.le (min_le_right _ _)

/-- A weight with two ends, given by the lengths of the covectors. -/
theorem isTwoEnded_of_lengths (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {f : Phase → ℝ} {a b κ : ℝ}
    (ha : 0 < a) (hf : ContDiffOn ℝ ∞ f punctured)
    (hab : ∀ x : Phase, ‖x.2‖ ≤ a → ‖(cotangentLift C.map x).2‖ < b)
    (h0 : ∀ x : Phase, x.2 ≠ 0 → ‖x.2‖ < a → C.acs x = J₀ x ∧ f x = ‖x.2‖⁻¹)
    (h1 : ∀ x : Phase, b < ‖(cotangentLift C.map x).2‖ →
      C.acs x = pullBack (cotangentLift C.map) J₁ x ∧ f x = κ * ‖(cotangentLift C.map x).2‖⁻¹)
    (h : ∀ x : Phase, x.2 ≠ 0 → ∀ v, 0 ≤ Target.area ⟨C.acs, f⟩ x v (C.acs x v) ∧
      (a < ‖x.2‖ → ‖(cotangentLift C.map x).2‖ < b → v ≠ 0 →
        0 < Target.area ⟨C.acs, f⟩ x v (C.acs x v))) :
    Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) {x | x.2 ≠ 0 ∧ ‖x.2‖ < a}
        {x | b < ‖(cotangentLift C.map x).2‖} := by
  have hψc : Continuous fun x => ‖(cotangentLift C.map x).2‖ :=
    (contDiff_cotangentLift C.map).continuous.snd.norm
  have hcont (x : Phase) : Continuous fun t : ℝ => scaleFibre t x := by
    unfold scaleFibre
    fun_prop
  have hcl₀ {x : Phase} (hx : x.2 ≠ 0) (h : ‖x.2‖ ≤ a) :
      x ∈ closure {x : Phase | x.2 ≠ 0 ∧ ‖x.2‖ < a} := by
    have h1 : (1 : ℝ) ∈ closure (Ioo 0 1) := by simp [closure_Ioo zero_ne_one]
    have h2 := map_mem_closure (t := {x : Phase | x.2 ≠ 0 ∧ ‖x.2‖ < a}) (hcont x) h1 fun t ht =>
      ⟨smul_ne_zero ht.1.ne' hx, by
        rw [scaleFibre, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) ht.2).trans_le h⟩
    simpa [scaleFibre] using h2
  have hcl₁ {x : Phase} (hx : x.2 ≠ 0) (h : b ≤ ‖(cotangentLift C.map x).2‖) :
      x ∈ closure {x : Phase | b < ‖(cotangentLift C.map x).2‖} := by
    have h1 : (1 : ℝ) ∈ closure (Ioi 1) := by simp
    have h2 := map_mem_closure (t := {x : Phase | b < ‖(cotangentLift C.map x).2‖}) (hcont x) h1
      fun t (ht : 1 < t) => by
        change b < ‖(cotangentLift C.map (scaleFibre t x)).2‖
        rw [cotangentLift_scaleFibre, scaleFibre, norm_smul,
          Real.norm_of_nonneg (one_pos.trans ht).le]
        exact h.trans_lt (lt_mul_of_one_lt_left
          (norm_pos_iff.2 (cotangentLift_snd_ne_zero C.map hx)) ht)
    simpa [scaleFibre] using h2
  refine ⟨C.contDiffOn, hf, C.apply_apply, C.pairing_pos, fun x hx v => (h x hx v).1,
    ⟨(isOpen_ne.preimage continuous_snd).inter (isOpen_lt continuous_snd.norm continuous_const),
      isOpen_lt continuous_const hψc⟩, fun x hx h2 h3 => ?_,
    ⟨fun x hx => (h0 x hx.1 hx.2).1, fun x hx => (h0 x hx.1 hx.2).2⟩,
    ⟨fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2⟩, ?_, fun x hx h2 h3 v hv => ?_⟩
  · have h4 : ‖x.2‖ ≤ a := closure_minimal (fun y hy => hy.2.le)
      (isClosed_le continuous_snd.norm continuous_const) h2
    have h5 : b ≤ ‖(cotangentLift C.map x).2‖ := closure_minimal (fun y hy => le_of_lt hy)
      (isClosed_le continuous_const hψc) h3
    exact (hab x h4).not_ge h5
  · obtain ⟨m, hm, hmx⟩ := exists_mul_norm_le C
    refine ⟨a / 2, (b + 1) / m, half_pos ha, fun x hx => ⟨fun h => ⟨hx, ?_⟩, fun h => ?_⟩⟩
    · exact h.trans_lt (half_lt_self ha)
    · rw [div_le_iff₀' hm] at h
      exact (lt_add_one _).trans_le (h.trans (hmx x))
  · exact (h x hx v).2 (not_le.1 fun h => h2 (hcl₀ hx h)) (not_le.1 fun h => h3 (hcl₁ hx h)) hv

/-- **The weight of cobordisms** with the same diffeomorphism and the same distance of the ends. -/
theorem exists_forall_isTwoEnded (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : ρ < κ) :
    ∃ (f : Phase → ℝ) (A₀ A₁ : Set Phase), ∀ C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C.map = φ →
      C.ratio = ρ → Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
        (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ φ κ) A₀ A₁ := by
  set ψ : Phase → ℝ := fun x => ‖(cotangentLift φ x).2‖
  obtain ⟨c, hc, hcκ⟩ : ∃ c > 1, c * ρ < κ := by
    obtain ⟨c, hc, hc'⟩ := exists_between ((one_lt_div hρ).2 hκ)
    exact ⟨c, hc, (lt_div_iff₀ hρ).1 hc'⟩
  have hc0 : 0 < c := one_pos.trans hc
  have hc1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hRc : ρ < κ / c := (lt_div_iff₀' hc0).2 hcκ
  have hd0 (t : ℝ) : 0 < deriv (fun t => c * t) t := by simpa using hc0
  obtain ⟨F, hF, hF1, hF2, hF'⟩ := exists_profile (A := fun _ => 1) (B := fun t => c * t) hc1
    contDiff_const (by fun_prop) fun t ht => (inv_le_iff_one_le_mul₀' hc0).1 ht.1
  obtain ⟨G, hG, hG1, hG2, hG'⟩ := exists_profile (A := fun t => c * t) (B := fun _ => κ) hRc
    (by fun_prop) contDiff_const fun t ht => (le_div_iff₀' hc0).1 ht.2
  have hψ0 {x : Phase} (hx : x.2 ≠ 0) : 0 < ψ x :=
    norm_pos_iff.2 (cotangentLift_snd_ne_zero φ hx)
  have hψc : Continuous ψ := (contDiff_cotangentLift φ).continuous.snd.norm
  have hopen {x : Phase} (hx : x.2 ≠ 0) : ∀ᶠ y : Phase in 𝓝 x, y.2 ≠ 0 :=
    (isOpen_ne.preimage continuous_snd).mem_nhds hx
  -- the weight and its two parts
  set f : Phase → ℝ := fun x => F ‖x.2‖ * ‖x.2‖⁻¹ + G (ψ x) * (ψ x)⁻¹ - c
  have hlow {x : Phase} (hx : x.2 ≠ 0) (h : ψ x ≤ ρ) : f x = F ‖x.2‖ * ‖x.2‖⁻¹ := by
    simp only [f]
    rw [hG1 _ h, mul_inv_cancel_right₀ (hψ0 hx).ne', add_sub_cancel_right]
  have hhigh {x : Phase} (h : 1 ≤ ‖x.2‖) : f x = G (ψ x) * (ψ x)⁻¹ := by
    simp only [f]
    rw [hF2 _ h, mul_inv_cancel_right₀ (one_pos.trans_le h).ne', add_sub_cancel_left]
  refine ⟨f, {x | x.2 ≠ 0 ∧ ‖x.2‖ < c⁻¹}, {x | κ / c < ψ x}, ?_⟩
  rintro C rfl rfl
  have hlt {x : Phase} (hx : C.ratio ≤ ψ x) : 1 < ‖x.2‖ :=
    not_le.1 fun h => (C.lift_lt x h).not_ge hx
  have hkey {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
      0 ≤ Target.area ⟨C.acs, f⟩ x v (C.acs x v) ∧ (c⁻¹ < ‖x.2‖ → ψ x < κ / c → v ≠ 0 →
        0 < Target.area ⟨C.acs, f⟩ x v (C.acs x v)) := by
    rcases le_or_gt ‖x.2‖ 1 with h | h
    · have h1 : f =ᶠ[𝓝 x] fun y => F ‖y.2‖ * ‖y.2‖⁻¹ := by
        filter_upwards [hopen hx, hψc.continuousAt.eventually (gt_mem_nhds (C.lift_lt x h))]
          with y hy hy' using hlow hy hy'.le
      have hr := norm_pos_iff.2 hx
      have hd := hF.differentiable (by simp) ‖x.2‖
      obtain ⟨h2, h3⟩ := hF' ‖x.2‖
      have h2 := h2 one_pos (mul_pos hc0 hr)
      obtain ⟨h3, h4, -⟩ := h3 (by simp) (hd0 _).le
      rw [Target.area_congr (T := ⟨J₀, fun y => F ‖y.2‖ * ‖y.2‖⁻¹⟩) h1, C.lower x hx h]
      exact ⟨area_radial_nonneg hJ₀ hx hd h2 h3 v, fun h5 _ hv =>
        area_radial_pos hJ₀ hx hd h2 (h4 h5 (hd0 _)) hv⟩
    have h1 : f =ᶠ[𝓝 x] fun y => G (ψ y) * (ψ y)⁻¹ := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h)] with y hy using
        hhigh hy.le
    rcases le_or_gt C.ratio (ψ x) with h' | h'
    · obtain ⟨h2, h3⟩ := hG' (ψ x)
      obtain ⟨h3, -, h4⟩ := h3 (hd0 _).le (by simp)
      obtain ⟨h5, h6⟩ := area_radial_pullBack (J' := C.acs) hJ₁ C.map hx h1
        (hG.differentiable (by simp) _) (h2 (mul_pos hc0 (hψ0 hx)) (hρ.trans hκ)) h3 v
      rw [C.upper x h']
      exact ⟨h5, fun _ h7 => h6 (h4 h7 (hd0 _))⟩
    · have h2 : f =ᶠ[𝓝 x] fun _ => c := by
        filter_upwards [h1, hopen hx, hψc.continuousAt.eventually (gt_mem_nhds h')]
          with y hy hy0 hy'
        rw [hy, hG1 _ hy'.le, mul_inv_cancel_right₀ (hψ0 hy0).ne']
      have h3 : Target.area ⟨C.acs, f⟩ x v (C.acs x v) = c * liouvillePairing v (C.acs x v) := by
        rw [Target.area_congr (T := ⟨C.acs, fun _ => c⟩) h2]
        simp [Target.area]
      have h4 (hv : v ≠ 0) := mul_pos hc0 (C.pairing_pos x hx v hv)
      rw [h3]
      refine ⟨?_, fun _ _ hv => h4 hv⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp [liouvillePairing]
      · exact (h4 hv).le
  refine isTwoEnded_of_lengths C (inv_pos.2 hc0) (fun x hx => ?_)
    (fun x hx => (C.lift_lt x (hx.trans hc1.le)).trans hRc)
    (fun x hx h => ⟨C.lower x hx (h.le.trans hc1.le), ?_⟩)
    (fun x h => ⟨C.upper x (hRc.le.trans h.le), ?_⟩) fun x hx => hkey hx
  · have h1 : ContDiffAt ℝ ∞ (fun y : Phase => ‖y.2‖) x := contDiffAt_snd.norm ℝ hx
    have h2 : ContDiffAt ℝ ∞ ψ x := (contDiff_cotangentLift C.map).contDiffAt.snd.norm ℝ
      (cotangentLift_snd_ne_zero C.map hx)
    exact (((hF.contDiffAt.comp x h1).mul (h1.inv (norm_ne_zero_iff.2 hx))).add
      ((hG.contDiffAt.comp x h2).mul (h2.inv (hψ0 hx).ne'))).sub contDiffAt_const
      |>.contDiffWithinAt
  · rw [hlow hx (C.lift_lt x (h.le.trans hc1.le)).le, hF1 _ h.le, one_mul]
  · rw [hhigh (hlt (hRc.le.trans h.le)).le, hG2 _ h.le]

/-- **The weight of a cobordism.** -/
theorem exists_isTwoEnded (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) {κ : ℝ} (hκ : C.ratio < κ) :
    ∃ (f : Phase → ℝ) (A₀ A₁ : Set Phase), Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁ := by
  obtain ⟨f, A₀, A₁, h⟩ := exists_forall_isTwoEnded hJ₀ hJ₁ C.map C.ratio_pos hκ
  exact ⟨f, A₀, A₁, h C rfl rfl⟩

end KnotContact.Compactness

end
