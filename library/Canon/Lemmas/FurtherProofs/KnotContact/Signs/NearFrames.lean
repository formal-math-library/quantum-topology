/-
Fields of linear maps that carry near boundary conditions to each other.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Extension

/-!
# Near frames

The frame of a totally real boundary condition is a real linear map of `ℝ³` that extends to a
complex linear isomorphism.  So it is carried to a near frame by maps near the identity, and these
extend from the real line to the half plane, with bounds at the scale of the marked points.

## Main definitions

* `KnotContact.extendFrame`: the complex linear extension of a frame.

## Main results

* `KnotContact.exists_frameField`: the field of linear maps between near frames.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

/-- The complex linear extension of a real frame. -/
def extendFrame : ((Fin 3 → ℝ) →L[ℝ] Vec) →L[ℝ] Vec →L[ℝ] Vec :=
  (ContinuousLinearMap.compL ℝ Vec (Fin 3 → ℝ) Vec).flip
      (.pi fun i => Complex.reCLM.comp (.proj i)) +
    Complex.I • (ContinuousLinearMap.compL ℝ Vec (Fin 3 → ℝ) Vec).flip
      (.pi fun i => Complex.imCLM.comp (.proj i))

theorem extendFrame_apply (T : (Fin 3 → ℝ) →L[ℝ] Vec) (v : Vec) :
    extendFrame T v = T (fun i => (v i).re) + Complex.I • T fun i => (v i).im :=
  rfl

theorem extendFrame_ofReal (T : (Fin 3 → ℝ) →L[ℝ] Vec) (a : Fin 3 → ℝ) :
    extendFrame T (fun i => (a i : ℂ)) = T a := by
  simp [extendFrame_apply, ← Pi.zero_def]

/-- The extension of a frame that is uniformly totally real is invertible, with a bound. -/
theorem exists_inverse_extendFrame {T : (Fin 3 → ℝ) →L[ℝ] Vec} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, ‖a‖ ≤ C * ‖T a + Complex.I • T b‖) :
    ∃ e : Vec ≃L[ℝ] Vec, (e : Vec →L[ℝ] Vec) = extendFrame T ∧
      ‖(e.symm : Vec →L[ℝ] Vec)‖ ≤ 2 * C := by
  have hb (v : Vec) : ‖v‖ ≤ 2 * C * ‖extendFrame T v‖ := by
    have h1 := h (fun i => (v i).re) fun i => (v i).im
    have h2 := h (fun i => (v i).im) (-fun i => (v i).re)
    have h3 : T (fun i => (v i).im) + Complex.I • T (-fun i => (v i).re) =
        -Complex.I • extendFrame T v := by
      rw [extendFrame_apply, smul_add, smul_smul, map_neg]
      simp [add_comm]
    rw [h3, norm_smul, norm_neg, Complex.norm_I, one_mul] at h2
    rw [← extendFrame_apply] at h1
    have h4 : ‖v‖ ≤ ‖fun i => (v i).re‖ + ‖fun i => (v i).im‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
          (norm_le_pi_norm (fun i => (v i).re) i) (norm_le_pi_norm (fun i => (v i).im) i))
    linarith
  have hi : Function.Injective (extendFrame T) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have := hb v
    rw [hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let e := (LinearEquiv.ofInjectiveEndo (extendFrame T).toLinearMap hi).toContinuousLinearEquiv
  have he (v : Vec) : extendFrame T (e.symm v) = v := e.apply_symm_apply v
  refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  exact (hb (e.symm v)).trans_eq (by rw [he])

/-- **Near frames** are carried to each other by a field of linear maps near the identity. -/
theorem exists_frameField (C : ℝ) : ∃ c : ℝ, ∀ {X : Finset ℂ} {O O' : Set ℂ} {η : ℝ}
    {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec}, X.Nonempty → IsOpen O →
    (∀ z ∈ (O' ∩ upperHalf) \ X, z.im ≤ scale X z / 2 → (z.re : ℂ) ∈ O) → 0 ≤ η →
    IsTameFrame X C F → ContDiffOn ℝ ∞ F' {s | (s : ℂ) ∈ O \ X} → IsClose X O η F F' B B' →
    ∃ G : ℂ → Vec →L[ℝ] Vec, ContDiffOn ℝ ∞ G ((O' ∩ upperHalf) \ X) ∧
      (∀ s : ℝ, (s : ℂ) ∈ O \ X → ∀ a, G s (F s a) = F' s a) ∧
      ∀ z ∈ (O' ∩ upperHalf) \ X, ‖G z - .id ℝ Vec‖ ≤ c * η ∧
        scale X z * ‖fderivWithin ℝ G upperHalf z‖ ≤ c * η := by
  obtain ⟨c, hc⟩ := ScaledHalfPlane.exists_extension
  let K := ‖extendFrame‖
  let κ := K * (2 * |C|) + (K + K * (2 * |C|) * (K * |C|)) * (2 * |C|)
  refine ⟨max 1 c * κ, fun {X O O' η F F' B B'} hX hO hOO' hη hF hF' h => ?_⟩
  let m (s : ℝ) : Vec →L[ℝ] Vec :=
    (extendFrame (F' s - F s)).comp (extendFrame (F s)).inverse
  have hU : IsOpen {s : ℝ | (s : ℂ) ∈ O \ X} :=
    (hO.sdiff X.finite_toSet.isClosed).preimage Complex.continuous_ofReal
  have key (s : ℝ) (hs : (s : ℂ) ∈ O \ X) : ContDiffAt ℝ ∞ m s ∧ ‖m s‖ ≤ κ * η ∧
      scale X s * ‖deriv m s‖ ≤ κ * η := by
    have hC : 0 ≤ C := (norm_nonneg _).trans (hF.norm_le s hs.2)
    have hS := ScaledHalfPlane.scale_pos hX (z := s) hs.2
    have hV : IsOpen {s : ℝ | (s : ℂ) ∉ X} :=
      X.finite_toSet.isClosed.isOpen_compl.preimage Complex.continuous_ofReal
    have hf := hF.contDiffOn.contDiffAt (hV.mem_nhds hs.2)
    have hf' := hF'.contDiffAt (hU.mem_nhds hs)
    have hinv (t : ℝ) (ht : (t : ℂ) ∉ X) := exists_inverse_extendFrame hC (hF.le_norm t ht)
    obtain ⟨e, he, hen⟩ := hinv s hs.2
    have hm : m s = (extendFrame (F' s - F s)).comp (e.symm : Vec →L[ℝ] Vec) := by
      simp only [m, ← he, ContinuousLinearMap.inverse_equiv]
    have hms : ContDiffAt ℝ ∞ m s := by
      refine (extendFrame.contDiff.contDiffAt.comp s (hf'.sub hf)).clm_comp ?_
      refine ContDiffAt.comp s (g := ContinuousLinearMap.inverse) ?_
        (extendFrame.contDiff.contDiffAt.comp s hf)
      rw [← he]
      exact contDiffAt_map_inverse e
    have h1 : (deriv m s).comp (extendFrame (F s)) + (m s).comp (extendFrame (deriv F s)) =
        extendFrame (deriv F' s - deriv F s) := by
      have h2 := (hms.differentiableAt (by simp)).hasDerivAt.clm_comp
        (extendFrame.hasFDerivAt.comp_hasDerivAt s (hf.differentiableAt (by simp)).hasDerivAt)
      have h3 := extendFrame.hasFDerivAt.comp_hasDerivAt s
        ((hf'.differentiableAt (by simp)).hasDerivAt.sub
          (hf.differentiableAt (by simp)).hasDerivAt)
      refine (h2.congr_of_eventuallyEq ?_).unique h3
      filter_upwards [hV.mem_nhds hs.2] with t ht
      obtain ⟨e', he', -⟩ := hinv t ht
      refine ContinuousLinearMap.ext fun v => ?_
      simp [m, ← he', ContinuousLinearMap.inverse_equiv]
    have h2 : deriv m s = (extendFrame (deriv F' s - deriv F s) -
        (m s).comp (extendFrame (deriv F s))).comp (e.symm : Vec →L[ℝ] Vec) := by
      rw [← h1, add_sub_cancel_right, ← he]
      exact ContinuousLinearMap.ext fun v => by simp
    have hb (T : (Fin 3 → ℝ) →L[ℝ] Vec) : ‖extendFrame T‖ ≤ K * ‖T‖ := extendFrame.le_opNorm T
    have h3 : ‖m s‖ ≤ K * η * (2 * C) := by
      rw [hm]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact (hb _).trans (by gcongr; exact h.frame s hs)
    have hκ : κ = K * (2 * C) + (K + K * (2 * C) * (K * C)) * (2 * C) := by
      simp only [κ, abs_of_nonneg hC]
    have hK : 0 ≤ K := norm_nonneg extendFrame
    refine ⟨hms, h3.trans ?_, ?_⟩
    · have : 0 ≤ (K + K * (2 * C) * (K * C)) * (2 * C) * η := by positivity
      rw [hκ]
      linarith
    · have h4 := hF.norm_deriv_le s hs.2
      have h5 := h.deriv s hs
      have h6 : ‖deriv m s‖ ≤ (K * ‖deriv F' s - deriv F s‖ + K * η * (2 * C) * (K * ‖deriv F s‖)) *
          (2 * C) := by
        rw [h2]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add (hb _)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
        gcongr
        exact hb _
      have h7 : 0 ≤ K * (2 * C) * η := by positivity
      calc scale X s * ‖deriv m s‖ ≤ _ := mul_le_mul_of_nonneg_left h6 hS.le
        _ = (K * (scale X s * ‖deriv F' s - deriv F s‖) +
            K * η * (2 * C) * (K * (scale X s * ‖deriv F s‖))) * (2 * C) := by ring
        _ ≤ (K * η + K * η * (2 * C) * (K * C)) * (2 * C) := by gcongr
        _ ≤ κ * η := by
          rw [hκ]
          linarith
  obtain ⟨g, hg, hgm, hb⟩ := hc (m := m) hX hO hOO' (by positivity)
    (fun s hs => (key s hs).1.contDiffWithinAt) fun s hs => (key s hs).2
  refine ⟨fun z => .id ℝ Vec + g z, contDiffOn_const.add hg, fun s hs a => ?_, fun z hz => ?_⟩
  · obtain ⟨e, he, -⟩ := exists_inverse_extendFrame ((norm_nonneg _).trans (hF.norm_le s hs.2))
      (hF.le_norm s hs.2)
    have h1 : (extendFrame (F s)).inverse (F s a) = fun i => (a i : ℂ) := by
      rw [← he, ContinuousLinearMap.inverse_equiv, ← extendFrame_ofReal, ← he]
      exact e.symm_apply_apply _
    simp [hgm, m, h1, extendFrame_ofReal]
  · have hη' : 0 ≤ κ * η := (norm_nonneg _).trans (hb z hz).1
    rw [add_sub_cancel_left, fderivWithin_const_add]
    refine ⟨(hb z hz).1.trans ?_, (hb z hz).2.trans ?_⟩
    · rw [mul_assoc]
      exact le_mul_of_one_le_left hη' (le_max_left _ _)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη'

end KnotContact

end
