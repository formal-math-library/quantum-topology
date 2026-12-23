/-
The closed disc glued from two operators with opposite ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedStarSign

/-!
# Two operators glued to the closed disc

Where both of two opposite operators are invariant under scaling they agree.  So the closed disc
glued from them at a small scale is a closed star, and it has a sign that does not depend on the
scale.

## Main results

* `KnotContact.EndOperator.IsOpposite.isClosedStar`: the closed star.
* `KnotContact.EndOperator.HasGluedSign.exists_hasClosedSign`: its sign.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.EndOperator

variable {C C' : EndOperator} {r : Vec} {R ε : ℝ}

private theorem combo_eq {V : Type} [AddCommGroup V] [Module ℝ V] {a : ℝ} {u v w : V}
    (hu : a ≠ 0 → u = w) (hv : a ≠ 1 → v = w) : a • u + (1 - a) • v = w := by
  by_cases h0 : a = 0
  · rw [h0, zero_smul, zero_add, sub_zero, one_smul, hv (h0 ▸ zero_ne_one)]
  by_cases h1 : a = 1
  · rw [h1, one_smul, sub_self, zero_smul, add_zero, hu h0]
  · rw [hu h0, hv h1, ← add_smul, add_sub_cancel, one_smul]

namespace IsOpposite

variable (h : C.IsOpposite C' R)
include h

/-- The boundary conditions agree where both are constant. -/
theorem frame_div (hε : 0 < ε) {s : ℝ} (h1 : ε * R ≤ |s|) (h2 : |s| * R ≤ 1) :
    C.frame (s / ε) = C'.frame (-1 / s) := by
  have hR := h.isStatic.1
  have h3 : 0 < |s| := (mul_pos hε hR).trans_le h1
  have h4 : R ≤ |s| / ε := (le_div_iff₀' hε).2 h1
  have h5 : R ≤ 1 / |s| := (le_div_iff₀' h3).2 h2
  rcases abs_cases s with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6] at h4 h5
  · rw [h.isStatic.2.1 _ h4, h.isStatic_turned.2.2.1 _ (by rw [neg_div]; linarith), h.frame_right]
  · rw [h.isStatic.2.2.1 _ (by rw [neg_div] at h4; linarith), h.isStatic_turned.2.1 _ (by
      rwa [neg_div, ← div_neg]), h.frame_left]

/-- The terms of order zero agree where both are invariant under scaling. -/
theorem potential_div (hε : 0 < ε) {z : ℂ} (hz : z ∈ upperHalf) (h1 : ε * R ≤ ‖z‖)
    (h2 : ‖z‖ * R ≤ 1) : ε⁻¹ • C.potential (z / ε) = invertForm C'.potential z := by
  have hR := h.isStatic.1
  have h3 : 0 < ‖z‖ := (mul_pos hε hR).trans_le h1
  have h3' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hz0 : z ≠ 0 := norm_pos_iff.1 h3
  set u : ℂ := z / ‖z‖
  have hu : u ∈ upperHalf := by
    rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
    exact div_nonneg hz h3.le
  have hu1 : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self h3.ne']
  have h4 := h.isStatic.smul_potential_eq (h.isStatic.mono ((le_div_iff₀' hε).2 h1)) hu hu1
  have h5 := h.isStatic_turned.smul_potential_eq
    (h.isStatic_turned.mono ((le_div_iff₀' h3).2 h2)) (invert_mem_upperHalf hu)
    (by rw [norm_invert, hu1, inv_one])
  have h6 := h.potential u hu hu1
  have e1 : ((‖z‖ / ε : ℝ) : ℂ) * u = z / ε := by
    rw [Complex.ofReal_div]
    field_simp
    exact mul_div_cancel₀ z h3'
  have e2 : ((1 / ‖z‖ : ℝ) : ℂ) * invert u = invert z := by
    rw [Complex.ofReal_div, invert, invert]
    field_simp
    simpa using div_div_cancel₀ hz0
  rw [e1] at h4
  rw [e2] at h5
  have hc : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz0
  have e3 : ((starRingEnd ℂ) u ^ 2)⁻¹ * ((1 / ‖z‖ : ℝ) : ℂ) =
      (‖z‖ : ℂ) * ((starRingEnd ℂ) z ^ 2)⁻¹ := by
    rw [map_div₀, Complex.conj_ofReal, Complex.ofReal_div]
    field_simp
    simp
  refine ContinuousLinearMap.ext fun v => smul_right_injective _ h3.ne' ?_
  have h7 : (‖z‖ / ε) • C.potential (z / ε) v = R • C.potential (R * u) v := DFunLike.congr_fun h4 v
  have h8 : (1 / ‖z‖) • C'.potential (invert z) v = R • C'.potential (R * invert u) v :=
    DFunLike.congr_fun h5 v
  have h9 : C.potential (R * u) v = ((starRingEnd ℂ) u ^ 2)⁻¹ • C'.potential (R * invert u) v :=
    DFunLike.congr_fun h6 v
  change ‖z‖ • ε⁻¹ • C.potential (z / ε) v =
    ‖z‖ • ((starRingEnd ℂ) z ^ 2)⁻¹ • C'.potential (invert z) v
  rw [smul_smul, ← div_eq_mul_inv, h7, h9, smul_comm, ← h8, ← Complex.coe_smul, smul_smul, e3,
    mul_smul, Complex.coe_smul]

/-- The boundary condition near the origin. -/
theorem closedFrame_of_le (hε : 0 < ε) (hεR : 2 * √ε * R ≤ 1) {s : ℝ} (hs : |s| * R ≤ 1) :
    closedFrame C C' ε s = C.frame (s / ε) := by
  refine combo_eq (fun _ => rfl) fun h1 => (h.frame_div hε ?_ hs).symm
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have h2 : √ε ≤ |s| := not_lt.1 fun h2 => h1 (Real.smoothTransition.one_of_one_le (by
    linarith [(div_lt_one h0).2 h2]))
  nlinarith [Real.mul_self_sqrt hε.le]

/-- The boundary condition away from the origin. -/
theorem closedFrame_of_ge (hε : 0 < ε) (hεR : 2 * √ε * R ≤ 1) {s : ℝ} (hs : ε * R ≤ |s|) :
    closedFrame C C' ε s = C'.frame (-1 / s) := by
  refine combo_eq (fun h1 => h.frame_div hε hs ?_) fun _ => rfl
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have h2 : |s| ≤ 2 * √ε := not_lt.1 fun h2 => h1 (Real.smoothTransition.zero_of_nonpos (by
    linarith [(lt_div_iff₀ h0).2 h2]))
  exact (mul_le_mul_of_nonneg_right h2 h.isStatic.1.le).trans hεR

/-- The term of order zero near the origin. -/
theorem closedPotential_of_le (hε : 0 < ε) (hεR : 2 * √ε * R ≤ 1) {z : ℂ} (hz : z ∈ upperHalf)
    (hs : ‖z‖ * R ≤ 1) : closedPotential C C' ε z = ε⁻¹ • C.potential (z / ε) := by
  have e1 : ε⁻¹ • z = z / ε := by rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  rw [closedPotential, e1]
  refine combo_eq (fun _ => rfl) fun h1 => (h.potential_div hε hz ?_ hs).symm
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have h2 : √ε ≤ ‖z‖ := not_lt.1 fun h2 => h1 (Real.smoothTransition.one_of_one_le (by
    linarith [(div_lt_one h0).2 h2]))
  nlinarith [Real.mul_self_sqrt hε.le]

/-- The term of order zero away from the origin. -/
theorem closedPotential_of_ge (hε : 0 < ε) (hεR : 2 * √ε * R ≤ 1) {z : ℂ} (hz : z ∈ upperHalf)
    (hs : ε * R ≤ ‖z‖) : closedPotential C C' ε z = invertForm C'.potential z := by
  have e1 : ε⁻¹ • z = z / ε := by rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  rw [closedPotential, e1]
  refine combo_eq (fun h1 => h.potential_div hε hz hs ?_) fun _ => rfl
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have h2 : ‖z‖ ≤ 2 * √ε := not_lt.1 fun h2 => h1 (Real.smoothTransition.zero_of_nonpos (by
    linarith [(lt_div_iff₀ h0).2 h2]))
  exact (mul_le_mul_of_nonneg_right h2 h.isStatic.1.le).trans hεR

/-- **The closed star** glued from two operators. -/
theorem isClosedStar (hF : ContDiff ℝ ∞ C.frame) (hB : ContDiffOn ℝ ∞ C.potential upperHalf)
    (hC' : C'.IsFramed r) (hε : 0 < ε) {Λ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 ≤ η)
    (h1 : Real.exp Λ * √ε ≤ 1) (h2 : 2 * (Real.exp Λ * √ε) * R ≤ 1) :
    C.toProblem.IsClosedStar C' ε √ε Λ η (closedFrame C C' ε) (closedPotential C C' ε) := by
  have hR := h.isStatic.1
  have h0 : 0 < √ε := Real.sqrt_pos.2 hε
  have hsq : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have hexp : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have h3 : √ε ≤ Real.exp Λ * √ε := le_mul_of_one_le_left h0.le hexp
  have hεR : 2 * √ε * R ≤ 1 := le_trans (by gcongr) h2
  have h4 : ε * R ≤ Real.exp (-Λ) * √ε := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos Λ)]
    have e1 : ε * R * Real.exp Λ = √ε * (Real.exp Λ * √ε * R) := by
      linear_combination (-(R * Real.exp Λ)) * hsq
    rw [e1]
    exact mul_le_of_le_one_right h0.le (by linarith [mul_pos (h0.trans_le h3) hR])
  have h5 : ε * R ≤ 1 := by nlinarith
  have hfar {x : ℝ} (hx : 1 ≤ x * R) : ε * R < x := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ hx) hR.le
    have e1 : ε * R * R = (√ε * R) * (√ε * R) := by linear_combination (-(R * R)) * hsq
    rw [e1]
    exact mul_lt_one_of_nonneg_of_lt_one_left (mul_pos h0 hR).le (by linarith) (by linarith)
  have hle {x : ℝ} (hx : x ≤ Real.exp Λ * √ε) : x * R ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hR.le, mul_pos (h0.trans_le h3) hR]
  refine ⟨hε, ?_, h1, contDiff_iff_contDiffAt.2 fun s => ?_, fun z hz => ?_,
    fun s hs => h.closedFrame_of_le hε hεR (hle hs),
    fun z hz hs => h.closedPotential_of_le hε hεR hz (hle hs), ⟨fun s hs => ?_, fun s hs => ?_,
      fun z hz => ?_⟩, fun s hs => h.closedFrame_of_ge hε hεR (h5.trans hs),
    fun z hz hs => h.closedPotential_of_ge hε hεR hz (h5.trans hs)⟩
  · calc Real.exp Λ * ε = Real.exp Λ * √ε * √ε := by rw [mul_assoc, hsq]
      _ ≤ √ε := mul_le_of_le_one_left h0.le h1
  · rcases lt_or_ge (|s| * R) 1 with hs | hs
    · have h6 : ContDiff ℝ ∞ fun s => C.frame (s / ε) := hF.comp (contDiff_id.div_const ε)
      refine h6.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_abs.mul_const R) continuous_const).mem_nhds hs]
        with w hw
      exact h.closedFrame_of_le hε hεR (le_of_lt hw)
    · have h6 : s ≠ 0 := fun h7 => by simp [h7] at hs; linarith
      refine (hC'.1.contDiffAt.comp s (contDiffAt_const.div contDiffAt_id h6)).congr_of_eventuallyEq
        (f := fun s : ℝ => C'.frame (-1 / s)) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (hfar hs)] with w hw
      exact h.closedFrame_of_ge hε hεR (le_of_lt hw)
  · rcases lt_or_ge (‖z‖ * R) 1 with hs | hs
    · have h6 : ContDiffOn ℝ ∞ (fun z : ℂ => ε⁻¹ • C.potential (z / ε)) upperHalf :=
        (hB.comp (contDiff_id.div_const (ε : ℂ)).contDiffOn fun w hw => by
          rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
          exact div_nonneg hw hε.le).const_smul ε⁻¹
      refine (h6 z hz).congr_of_eventuallyEq ?_ (h.closedPotential_of_le hε hεR hz hs.le)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_norm.mul_const R) continuous_const).mem_nhds hs)] with w hw hw'
      exact h.closedPotential_of_le hε hεR hw (le_of_lt hw')
    · have h6 : z ≠ 0 := fun h7 => by simp [h7] at hs; linarith
      refine (contDiffWithinAt_invertForm hC'.2.2.1 hz h6).congr_of_eventuallyEq ?_
        (h.closedPotential_of_ge hε hεR hz (hfar hs).le)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (hfar hs))] with w hw hw'
      exact h.closedPotential_of_ge hε hεR hw (le_of_lt hw')
  · have h6 : ε * R ≤ |s| := by simpa using h4.trans hs.1.le
    rw [h.closedFrame_of_ge hε hεR h6, sub_self, norm_zero]
    exact hη
  · have h6 : closedFrame C C' ε =ᶠ[𝓝 s] fun s => C'.frame (-1 / s) := by
      have h7 : Real.exp (-Λ) * √ε < |s| := by simpa using hs.1
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h7] with w hw
      exact h.closedFrame_of_ge hε hεR (h4.trans (le_of_lt hw))
    rw [h6.deriv_eq, sub_self, norm_zero, mul_zero]
    exact hη
  · refine le_of_eq_of_le ?_ hη
    change ScaledHalfPlane.scale {0} z * ‖closedPotential C C' ε z - invertForm C'.potential z‖ = 0
    rw [h.closedPotential_of_ge hε hεR hz.1.2 (h4.trans hz.1.1.le), sub_self, norm_zero, mul_zero]

end IsOpposite

/-- **The sign** of the closed disc glued from two operators at a small scale. -/
theorem HasGluedSign.exists_hasClosedSign {κ : ℤˣ} (hκ : C.HasGluedSign C' r R κ) (hC : C.IsCap r)
    (hC' : C'.IsCap r) (h : C.IsOpposite C' R) : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (C.toProblem.closedStar C' r R ε (closedFrame C C' ε) (closedPotential C C' ε)).HasClosedSign
        κ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hC.exists_hasSign_of_isClose
  obtain ⟨δ₂, hδ₂, h2⟩ := hκ
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 (lt_min hδ₁ hδ₂)
  obtain ⟨N, A, M, η₁, hη₁, h1⟩ := h1 δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨Λ, η, hη, h2⟩ := h2 δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N A M
  have hclose {O : Set ℂ} {η : ℝ} (hη : 0 ≤ η) :
      IsClose {-Complex.I} O η C.frame C.frame C.potential C.potential := by
    refine ⟨fun s _ => ?_, fun s _ => ?_, fun z _ => ?_⟩ <;> simpa using hη
  obtain ⟨h3, h4, h5⟩ := h1 C.frame C.potential ⟨hC.isFramed.1, hC.isFramed.2.1, hC.isFramed.2.2.1,
    0, fun _ _ => rfl, fun _ _ _ => rfl⟩ (hclose hη₁.le)
  have hR := h.isStatic.1
  set Λ' := max Λ 0
  have hE := Real.exp_pos Λ'
  refine ⟨((1 + 2 * R) * Real.exp Λ')⁻¹ ^ 2, by positivity, fun ε hε => ?_⟩
  have h6 : (1 + 2 * R) * (Real.exp Λ' * √ε) ≤ 1 := by
    have h7 := (Real.sqrt_lt' (by positivity)).2 hε.2
    rw [← mul_assoc, ← le_inv_mul_iff₀ (by positivity), mul_one]
    exact h7.le
  have h7 : 0 ≤ Real.exp Λ' * √ε := by positivity
  have h8 := h.isClosedStar hC.isFramed.1 hC.isFramed.2.2.1 hC'.isFramed hε.1 (le_max_right Λ 0)
    hη.le (by nlinarith) (by nlinarith)
  have := h2 _ C.toProblem 1 ε √ε _ _ (hC'.image_neck_mem h.isStatic_turned)
    (C'.isNearNeck_self r R hη.le) h3 ⟨0, rfl⟩ h4 (fun j => j.elim0) h5 (hclose hη.le)
    (h8.mono (le_max_left _ _) le_rfl)
  rwa [mul_one] at this

end KnotContact.EndOperator

end
