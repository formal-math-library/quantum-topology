/-
Varied almost complex structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Exists
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Series
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Variation

/-!
# Varied almost complex structures

The structures of a contact variation are cylindrical, and the equation of holomorphic maps for
them is affine in the variation.  The sums of a family of variations with coefficients of norm at
most one are contact variations with uniformly bounded derivatives.

## Main results

* `KnotContact.IsContraction.add_uncayley_eq_zero_iff`: the equation of holomorphic maps.
* `KnotContact.IsContactVariation.isCylindrical_vary`: varied structures are cylindrical.
* `KnotContact.IsVariationFamily.isContactVariation_combine`,
  `KnotContact.IsVariationFamily.hasUniformDerivBounds_combine`: the sums of the family.
-/

open Set Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {J W : Phase → Phase →L[ℝ] Phase} {x : Phase}

/-- The values of the inverse Cayley transform. -/
theorem IsContraction.uncayley_apply_eq_iff {J₀ W : Phase →L[ℝ] Phase} (hW : IsContraction J₀ W)
    (v w : Phase) : uncayley J₀ W v = w ↔ w - W w = J₀ v + W (J₀ v) := by
  have h := hW.isInvertible_sub
  constructor
  · rintro rfl
    exact h.self_apply_inverse _
  · intro hw
    have h1 : uncayley J₀ W v =
        (ContinuousLinearMap.id ℝ Phase - W).inverse (J₀ v + W (J₀ v)) := rfl
    rw [h1, ← hw]
    exact h.inverse_apply_self w

/-- **The equation of holomorphic maps** for the varied structure. -/
theorem IsContraction.add_uncayley_eq_zero_iff {J₀ W : Phase →L[ℝ] Phase}
    (hW : IsContraction J₀ W) (v w : Phase) :
    v + uncayley J₀ W w = 0 ↔ v + J₀ w = W (v - J₀ w) := by
  rw [add_eq_zero_iff_eq_neg', hW.uncayley_apply_eq_iff, map_neg, map_sub]
  constructor <;> intro h
  · linear_combination (norm := module) -h
  · linear_combination (norm := module) -h

/-- Where the field is zero, the structure does not change. -/
theorem vary_eq (hW : W x = 0) : vary J W x = J x := by
  rw [vary, hW, uncayley, sub_zero, add_zero, ContinuousLinearMap.inverse_id]
  rfl

theorem IsCompatible.pairing_nonneg {J₀ : Phase →L[ℝ] Phase} (h₀ : IsCompatible J₀) (v : Phase) :
    0 ≤ liouvillePairing v (J₀ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [liouvillePairing]
  · exact (h₀.pairing_pos v hv).le

/-- The inequality of the means for the metric of a compatible structure. -/
theorem IsCompatible.two_mul_abs_pairing_le {J₀ : Phase →L[ℝ] Phase} (h₀ : IsCompatible J₀)
    (v w : Phase) : 2 * |liouvillePairing v (J₀ w)| ≤
      liouvillePairing v (J₀ v) + liouvillePairing w (J₀ w) := by
  have h1 := h₀.pairing_nonneg (v + w)
  have h2 := h₀.pairing_nonneg (v - w)
  have h3 : liouvillePairing w (J₀ v) = liouvillePairing v (J₀ w) := by
    rw [← h₀.pairing_map, h₀.apply_apply, liouvillePairing_neg_right, ← liouvillePairing_swap]
  simp only [sub_eq_add_neg, map_add, map_neg, liouvillePairing_add_left,
    liouvillePairing_add_right, liouvillePairing_neg_left, liouvillePairing_neg_right, h3] at h1 h2
  rcases abs_cases (liouvillePairing v (J₀ w)) with h | h <;> linarith

/-- The contact plane and the plane over the Reeb line are orthogonal for `dp ∧ dq`. -/
theorem liouvillePairing_eq_zero_of_mem {v w : Phase} (hv : v ∈ contactSpace x)
    (hw : w ∈ reebPlane x) : liouvillePairing v w = 0 := by
  obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 hw
  simp [liouvillePairing, real_inner_smul_left, real_inner_smul_right, hv.1,
    real_inner_comm x.2 v.2, hv.2]

namespace IsContactVariation

/-- The variation vanishes on the plane over the Reeb line. -/
theorem apply_eq_zero (hJ : IsCylindrical J) (hW : IsContactVariation J W) (hx : x.2 ≠ 0)
    {v : Phase} (hv : v ∈ reebPlane x) : W x v = 0 := by
  obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 hv
  have h1 : ((a • x.2, b • x.2) : Phase) = (a * ‖x.2‖) • J x (0, x.2) + b • (0, x.2) := by
    rw [hJ.apply_radial x hx]
    ext1 <;> simp [smul_smul, hx]
  rw [h1, map_add, map_smul, map_smul, hW.apply_structure x hx, hW.apply_radial x hx]
  simp

/-- Contact variations have norm less than one. -/
theorem isContraction (hJ : IsCylindrical J) (hW : IsContactVariation J W) (hx : x.2 ≠ 0) :
    IsContraction (J x) (W x) where
  anticommute := hW.apply_structure x hx
  pairing_lt v hv := by
    have hc := contactPart_mem_contactSpace hx v
    have hr := sub_contactPart_mem x v
    set c := contactPart x v
    set r := v - c
    have hcr : c + r = v := add_sub_cancel _ _
    have h1 : liouvillePairing v (J x v) =
        liouvillePairing c (J x c) + liouvillePairing r (J x r) := by
      rw [← hcr, map_add, liouvillePairing_add_left, liouvillePairing_add_right,
        liouvillePairing_add_right,
        liouvillePairing_eq_zero_of_mem hc (hJ.apply_mem_reebPlane hx hr),
        liouvillePairing_swap (J x c) r,
        liouvillePairing_eq_zero_of_mem (hJ.mapsTo_contact x hx c hc) hr]
      ring
    have h2 : W x v = W x c := by
      rw [← hcr, map_add, apply_eq_zero hJ hW hx hr, add_zero]
    have h4 := hW.pairing_le x hx c hc
    have h5 := hJ.liouvillePairing_pos hx hv
    have h6 := (hJ.isCompatible hx).pairing_nonneg r
    have h7 := (hJ.isCompatible hx).pairing_nonneg c
    rw [h2]
    linarith

/-- The varied structure is cylindrical. -/
theorem isCylindrical_vary (hJ : IsCylindrical J) (hW : IsContactVariation J W) :
    IsCylindrical (vary J W) := by
  have hc {x : Phase} (hx : x.2 ≠ 0) := hW.isContraction hJ hx
  have ht {x : Phase} (hx : x.2 ≠ 0) := (hJ.isCompatible hx).isTamed_uncayley (hc hx)
  have heq {x : Phase} (hx : x.2 ≠ 0) (v : Phase) : vary J W x v - W x (vary J W x v) =
    J x v + W x (J x v) := ((hc hx).uncayley_apply_eq_iff v _).1 rfl
  refine ⟨?_, fun x hx => (ht hx).apply_apply, fun x hx => ?_, fun x hx v hv => ?_,
    fun x hx v _ hv => (ht hx).pairing_pos v hv, fun x hx v _ w _ => ?_, fun x c hx hc0 v => ?_⟩
  · exact (contDiffOn_inverse (contDiffOn_const.sub hW.contDiffOn) fun x hx =>
      (hc hx).isInvertible_sub).clm_comp
        ((contDiffOn_const.add hW.contDiffOn).clm_comp hJ.contDiffOn)
  · have h := hJ.apply_radial x hx
    have h0 : W x (J x (0, x.2)) = 0 := hW.apply_eq_zero hJ hx
      (hJ.apply_mem_reebPlane hx (mem_reebPlane.2 ⟨0, 1, by simp⟩))
    rw [← h]
    exact ((hc hx).uncayley_apply_eq_iff _ _).2 (by rw [h0, sub_zero, add_zero])
  · have h1 := hJ.mapsTo_contact x hx v hv
    have h2 := hW.mem_contact x hx (J x v)
    have h3 := hW.mem_contact x hx (vary J W x v)
    rw [← sub_add_cancel (vary J W x v) (W x (vary J W x v)), heq hx]
    constructor
    · simp [inner_add_right, h1.1, h2.1, h3.1]
    · simp [inner_add_right, h1.2, h2.2, h3.2]
  · have hinv (v : Phase) : ∃ a, a - W x a = J x v ∧ vary J W x v = a + W x a := by
      have h1 := (hc hx).isInvertible_sub.self_apply_inverse (J x v)
      refine ⟨_, h1, ((hc hx).uncayley_apply_eq_iff _ _).2 ?_⟩
      nth_rw 5 6 [← h1]
      simp
      abel
    obtain ⟨a, ha, hva⟩ := hinv v
    obtain ⟨b, hb, hwb⟩ := hinv w
    have h1 := (hJ.isCompatible hx).pairing_map v w
    rw [← ha, ← hb] at h1
    rw [hva, hwb, ← h1]
    have h2 := hW.pairing_map x hx a b
    simp only [sub_eq_add_neg, liouvillePairing_add_left, liouvillePairing_add_right,
      liouvillePairing_neg_left, liouvillePairing_neg_right]
    linarith
  · have hcx : (scaleFibre c x).2 ≠ 0 := smul_ne_zero hc0.ne' hx
    have h1 : J (scaleFibre c x) (scaleFibre c v) = scaleFibre c (J x v) :=
      hJ.apply_scale x c hx hc0 v
    refine ((hc hcx).uncayley_apply_eq_iff _ _).2 ?_
    change scaleFibre c (vary J W x v) - W (scaleFibre c x) (scaleFibre c (vary J W x v)) =
      J (scaleFibre c x) (scaleFibre c v) + W (scaleFibre c x) (J (scaleFibre c x) (scaleFibre c v))
    rw [h1, hW.apply_scale x c hx hc0, hW.apply_scale x c hx hc0]
    have h2 := congrArg (scaleFibre c) (heq hx v)
    simpa [scaleFibre, smul_sub] using h2

end IsContactVariation

/-- The translation of the symplectisation as a linear map. -/
def scaleFibreL (c : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.id ℝ Space).prodMap (c • ContinuousLinearMap.id ℝ Space)

theorem scaleFibreL_apply (c : ℝ) (x : Phase) : scaleFibreL c x = scaleFibre c x := rfl

theorem scaleFibre_inv {c : ℝ} (hc : c ≠ 0) (x : Phase) : scaleFibre c (scaleFibre c⁻¹ x) = x := by
  rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hc]
  simp [scaleFibre]

theorem _root_.HasSum.liouvillePairing_left {ι : Type*} {f : ι → Phase} {a : Phase}
    (h : HasSum f a) (w : Phase) :
    HasSum (fun i => liouvillePairing (f i) w) (liouvillePairing a w) :=
  h.map (AddMonoidHom.mk' (fun v => liouvillePairing v w) fun v v' =>
    liouvillePairing_add_left v v' w) (by
      change Continuous fun v : Phase => ⟪v.2, w.1⟫ - ⟪w.2, v.1⟫
      fun_prop)

namespace IsVariationFamily

variable {O : Set Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}

theorem combine_smul (c : ℝ) (t : Parameters) : combine μ (c • t) x = c • combine μ t x := by
  simp only [combine, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact tsum_const_smul'' c

private theorem isOpen_shell : IsOpen {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} :=
  (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)

private theorem scaleFibre_mem_shell (hx : x.2 ≠ 0) :
    scaleFibre ‖x.2‖⁻¹ x ∈ {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
  have h1 : ‖(scaleFibre ‖x.2‖⁻¹ x).2‖ = 1 := norm_smul_inv_norm hx
  rw [mem_ofPred_eq, h1]
  norm_num

variable (h : IsVariationFamily J O μ)
include h

theorem combine_eq_zero (t : Parameters) (hx : x.2 ≠ 0) (hO : x ∉ O) : combine μ t x = 0 := by
  have h1 (i : ℕ) : t i • μ i x = 0 :=
    (congrArg (t i • ·) (h.eventually_eq_zero i x hO hx).self_of_nhds).trans
      (smul_zero (A := Phase →L[ℝ] Phase) (t i : ℝ))
  simp only [combine, h1, tsum_zero]

/-- The sums converge off the zero section. -/
theorem summable (t : Parameters) (hx : x.2 ≠ 0) : Summable fun i => t i • μ i x := by
  obtain ⟨C, hC0, hC⟩ := h.bound.exists_norm_le
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  set c := ‖x.2‖
  have hy := scaleFibre_mem_shell hx
  have hy0 : (scaleFibre c⁻¹ x).2 ≠ 0 := smul_ne_zero (inv_ne_zero hc.ne') hx
  have h1 (i : ℕ) : μ i x = scaleFibreL c ∘L μ i (scaleFibre c⁻¹ x) ∘L scaleFibreL c⁻¹ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 := (h.isContactVariation i).apply_scale _ c hy0 hc (scaleFibre c⁻¹ v)
    rwa [scaleFibre_inv hc.ne', scaleFibre_inv hc.ne'] at h2
  refine .of_norm_bounded
    ((summable_norm_lp t).mul_right (‖scaleFibreL c‖ * (C * ‖scaleFibreL c⁻¹‖))) fun i => ?_
  rw [norm_smul, h1]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC i _ hy) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _)

theorem hasSum (t : Parameters) (hx : x.2 ≠ 0) (v : Phase) :
    HasSum (fun i => t i • μ i x v) (combine μ t x v) :=
  (h.summable t hx).hasSum.mapL (ContinuousLinearMap.apply ℝ Phase v)

/-- The sums depend linearly on the coefficients. -/
theorem combine_add (s t : Parameters) (hx : x.2 ≠ 0) :
    combine μ (s + t) x = combine μ s x + combine μ t x := by
  rw [combine, combine, combine, ← (h.summable s hx).tsum_add (h.summable t hx)]
  exact tsum_congr fun i => add_smul (s i : ℝ) (t i) (μ i x)

/-- The sums are invariant under translation in the symplectisation. -/
theorem combine_scaleFibre (t : Parameters) (hx : x.2 ≠ 0) {c : ℝ} (hc : 0 < c) (v : Phase) :
    combine μ t (scaleFibre c x) (scaleFibre c v) = scaleFibre c (combine μ t x v) := by
  refine (h.hasSum t (smul_ne_zero hc.ne' hx) _).unique ?_
  have h1 := (h.hasSum t hx v).mapL (scaleFibreL c)
  simp only [map_smul, scaleFibreL_apply] at h1
  simpa only [(h.isContactVariation _).apply_scale x c hx hc] using h1

/-- The sums are smooth off the zero section. -/
theorem contDiffOn_combine (t : Parameters) : ContDiffOn ℝ ∞ (combine μ t) {x | x.2 ≠ 0} := by
  intro x hx
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDerivWithin_tsum_le h.bound isOpen_shell 0
  have h1 := (hC t).1.contDiffAt (isOpen_shell.mem_nhds (scaleFibre_mem_shell hx))
  have h2 : ContDiffAt ℝ ∞ (fun y => scaleFibreL ‖x.2‖ ∘L combine μ t (scaleFibre ‖x.2‖⁻¹ y) ∘L
      scaleFibreL ‖x.2‖⁻¹) x :=
    contDiffAt_const.clm_comp ((h1.comp x (scaleFibreL ‖x.2‖⁻¹).contDiff.contDiffAt).clm_comp
      contDiffAt_const)
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with y hy
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 := h.combine_scaleFibre t (x := scaleFibre ‖x.2‖⁻¹ y)
    (smul_ne_zero (inv_ne_zero hc.ne') hy) hc (scaleFibre ‖x.2‖⁻¹ v)
  rwa [scaleFibre_inv hc.ne', scaleFibre_inv hc.ne'] at h3

/-- The sums with coefficients of norm at most one are contact variations. -/
theorem isContactVariation_combine (hJ : IsCylindrical J) {t : Parameters} (ht : ‖t‖ ≤ 1) :
    IsContactVariation J (combine μ t) where
  contDiffOn := h.contDiffOn_combine t
  apply_structure x hx v := by
    have h1 := ((h.hasSum t hx v).mapL (J x)).neg
    simp only [map_smul, ← smul_neg] at h1
    refine (h.hasSum t hx _).unique ?_
    simpa only [(h.isContactVariation _).apply_structure x hx] using h1
  apply_radial x hx := (h.hasSum t hx _).unique (by
    simpa only [(h.isContactVariation _).apply_radial x hx, smul_zero] using hasSum_zero)
  mem_contact x hx v := by
    have h1 := (h.hasSum t hx v).mapL (contactPart x)
    simp only [map_smul, contactPart_of_mem ((h.isContactVariation _).mem_contact x hx v)] at h1
    rw [(h.hasSum t hx v).unique h1]
    exact contactPart_mem_contactSpace hx _
  pairing_map x hx v w := by
    have h1 := (h.hasSum t hx v).liouvillePairing_left w
    have h2 := (h.hasSum t hx w).liouvillePairing_left v
    rw [← liouvillePairing_swap]
    refine h1.unique ?_
    simpa only [liouvillePairing_smul_left, (h.isContactVariation _).pairing_map x hx _ w,
      ← liouvillePairing_swap] using h2
  pairing_le x hx v hv := by
    have hc := hJ.isCompatible hx
    set u := combine μ t x v
    have h1 := (h.hasSum t hx v).liouvillePairing_left (J x u)
    have h2 (i : ℕ) : 2 * liouvillePairing (t i • μ i x v) (J x u) ≤
        ‖t i‖ * (liouvillePairing v (J x v) / 4 + liouvillePairing u (J x u)) := by
      have h3 := hc.two_mul_abs_pairing_le (μ i x v) u
      have h4 := (h.isContactVariation i).pairing_le x hx v hv
      rw [liouvillePairing_smul_left]
      have h5 : t i * liouvillePairing (μ i x v) (J x u) ≤
          ‖t i‖ * |liouvillePairing (μ i x v) (J x u)| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      nlinarith [norm_nonneg (t i)]
    have h3 := hasSum_le h2 (h1.mul_left 2) ((summable_norm_lp t).hasSum.mul_right _)
    rw [tsum_norm_lp] at h3
    have h4 := hc.pairing_nonneg u
    have h5 := hc.pairing_nonneg v
    nlinarith
  apply_scale x c hx hc v := h.combine_scaleFibre t hx hc v

/-- The sums with coefficients of norm at most one have uniformly bounded derivatives. -/
theorem hasUniformDerivBounds_combine :
    FloerAnalysis.HasUniformDerivBounds ⊤ (fun t : Metric.closedBall (0 : Parameters) 1 =>
      combine μ t) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
  refine ⟨fun t => ((exists_norm_iteratedFDerivWithin_tsum_le h.bound isOpen_shell
    0).choose_spec t).1, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDerivWithin_tsum_le h.bound isOpen_shell k
  refine ⟨|C|, fun t x hx => ((hC t).2 x hx).trans ?_⟩
  have h1 : ‖(t : Parameters)‖ ≤ 1 := mem_closedBall_zero_iff.1 t.2
  nlinarith [abs_nonneg C, le_abs_self C, norm_nonneg (t : Parameters)]

end IsVariationFamily

end KnotContact

end
