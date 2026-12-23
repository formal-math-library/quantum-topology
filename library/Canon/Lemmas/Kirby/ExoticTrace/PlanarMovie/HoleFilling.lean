/-
Continuing a height across the holes of a planar domain with one maximum in each hole.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Filling the holes of a height

Let the function `h` on the plane increase towards finitely many round discs in collars of their
circles.  Inside the discs it can be changed to a function with a single critical point in each, a
non-degenerate maximum at the centre, with different values at different centres.

## Main results

* `Kirby.ExoticTrace.exists_holeFilling`.
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {h : ℂ → ℝ} {η T₁ : ℝ}

/-- The derivative of the square of the distance from a point, along the ray from it. -/
theorem hasFDerivAt_norm_sub_sq (z a : ℂ) :
    HasFDerivAt (fun w => ‖w - a‖ ^ 2) (2 • (innerSL ℝ (z - a))) z := by
  simpa using ((hasFDerivAt_id z).sub_const a).norm_sq

/-- The second derivative of the square of the distance from a point. -/
theorem fderiv_fderiv_norm_sub_sq_apply (z a v : ℂ) :
    fderiv ℝ (fderiv ℝ fun w : ℂ => ‖w - a‖ ^ 2) z v v = 2 * ‖v‖ ^ 2 := by
  have e : (fderiv ℝ fun w : ℂ => ‖w - a‖ ^ 2) = fun w => 2 • (innerSL ℝ (w - a)) :=
    funext fun w => (hasFDerivAt_norm_sub_sq w a).fderiv
  have h1 : HasFDerivAt (fun w : ℂ => 2 • (innerSL ℝ (w - a)))
      (2 • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) z :=
    (((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a))).const_smul 2
  rw [e, h1.fderiv]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← real_inner_self_eq_norm_sq v]
  rfl

/-- **Filling the holes.**  Let the closed discs of centres `c j` and radii `r j + η` be disjoint
and of radius less than one, and let `h` decrease away from `c j` on the collar
`r j ≤ ‖z - c j‖ ≤ r j + η`, with values above `T₁` and at most `1 / 2`.  Then some smooth
function equals `h` off the discs, lies between `T₁` and `1` on them and has, on each of them,
only the centre as critical point: a non-degenerate maximum, with different values at different
centres. -/
theorem exists_holeFilling (hh : ContDiff ℝ ∞ h) (hη : 0 < η) (hr : ∀ j, 0 ≤ r j)
    (hr1 : ∀ j, r j + η < 1) (hT₁ : T₁ < 1 / 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i + η)) (closedBall (c j) (r j + η)))
    (hcollar : ∀ j z, r j ≤ ‖z - c j‖ → ‖z - c j‖ ≤ r j + η →
      fderiv ℝ h z (z - c j) < 0 ∧ T₁ < h z ∧ h z ≤ 1 / 2) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ z, (∀ j, r j + η < ‖z - c j‖) → G =ᶠ[𝓝 z] h) ∧
      (∀ j, ∀ z ∈ closedBall (c j) (r j + η), T₁ < G z ∧ G z < 1) ∧
      (∀ j, ∀ z ∈ closedBall (c j) (r j + η), z ≠ c j → fderiv ℝ G z (z - c j) < 0) ∧
      (∀ j, 1 / 2 < G (c j) ∧ fderiv ℝ G (c j) = 0 ∧
        ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ G) (c j) v v < 0) ∧
      Function.Injective fun j => G (c j) := by
  classical
  let α : ℝ := 1 / (4 * (m + 2))
  let k : Fin m → ℝ := fun j => 1 / 2 + ((j : ℕ) + 1) / (2 * (m + 2))
  let τ : Fin m → ℂ → ℝ := fun j z => k j - α * ‖z - c j‖ ^ 2
  let μ : Fin m → ℂ → ℝ := fun j z => 1 - Real.smoothTransition
    ((‖z - c j‖ ^ 2 - (r j + η / 2) ^ 2) / ((r j + η) ^ 2 - (r j + η / 2) ^ 2))
  let G : ℂ → ℝ := fun z => h z + ∑ j, μ j z * (τ j z - h z)
  have hα : 0 < α := by positivity
  have hden : ∀ j, 0 < (r j + η) ^ 2 - (r j + η / 2) ^ 2 := fun j => by nlinarith [hr j]
  have hτsm : ∀ j, ContDiff ℝ ∞ (τ j) := fun j =>
    contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hμsm : ∀ j, ContDiff ℝ ∞ (μ j) := fun j =>
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _))
  have hμ0 : ∀ j z, r j + η ≤ ‖z - c j‖ → μ j z = 0 := fun j z hz => by
    have h1 : 1 ≤ (‖z - c j‖ ^ 2 - (r j + η / 2) ^ 2) /
        ((r j + η) ^ 2 - (r j + η / 2) ^ 2) := by
      rw [le_div_iff₀ (hden j), one_mul]
      nlinarith [hr j]
    simp only [μ, Real.smoothTransition.one_of_one_le h1, sub_self]
  have hμ1 : ∀ j z, ‖z - c j‖ ≤ r j + η / 2 → μ j z = 1 := fun j z hz => by
    have h1 : (‖z - c j‖ ^ 2 - (r j + η / 2) ^ 2) /
        ((r j + η) ^ 2 - (r j + η / 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (z - c j)]) (hden j).le
    simp only [μ, Real.smoothTransition.zero_of_nonpos h1, sub_zero]
  have hμI : ∀ j z, 0 ≤ μ j z ∧ μ j z ≤ 1 := fun j z =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hτI : ∀ j z, ‖z - c j‖ ≤ r j + η → 1 / 2 < τ j z ∧ τ j z < 1 := fun j z hz => by
    have h0 : 0 ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.2
    have h2 : α * ‖z - c j‖ ^ 2 ≤ α * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hα.le
      nlinarith [norm_nonneg (z - c j), hr1 j]
    have h3 : ((j : ℕ) + 1 : ℝ) / (2 * (m + 2)) = (2 * ((j : ℕ) + 1)) * α := by
      simp only [α]
      field_simp
      ring
    have h4 : (4 * ((m : ℝ) + 2)) * α = 1 := by
      simp only [α]
      field_simp
    have h5 : 0 ≤ α * ‖z - c j‖ ^ 2 := by positivity
    simp only [τ, k, h3]
    constructor
    · nlinarith
    · nlinarith
  have hGsm : ContDiff ℝ ∞ G :=
    hh.add (ContDiff.sum fun j _ => (hμsm j).mul ((hτsm j).sub hh))
  have hfar : ∀ z, (∀ j, r j + η < ‖z - c j‖) → G =ᶠ[𝓝 z] h := fun z hz => by
    have h1 : ∀ᶠ w in 𝓝 z, ∀ j, r j + η < ‖w - c j‖ := eventually_all.2 fun j =>
      (continuous_id.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds (hz j))
    filter_upwards [h1] with w hw
    simp [G, fun j => hμ0 j w (hw j).le]
  have hnear : ∀ j z, z ∈ closedBall (c j) (r j + η) →
      G =ᶠ[𝓝 z] fun w => h w + μ j w * (τ j w - h w) := fun j z hz => by
    have h1 : ∀ i, i ≠ j → ∀ᶠ w in 𝓝 z, r i + η < ‖w - c i‖ := fun i hi => by
      refine (continuous_id.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds ?_)
      by_contra hle
      exact Set.disjoint_left.1 (hdisj i j hi) (mem_closedBall_iff_norm.2 (not_lt.1 hle)) hz
    have h2 : ∀ᶠ w in 𝓝 z, ∀ i, i ≠ j → r i + η < ‖w - c i‖ :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 (h1 i)
    filter_upwards [h2] with w hw
    simp only [G, add_right_inj]
    exact Finset.sum_eq_single j (fun i _ hi => by rw [hμ0 i w (hw i hi).le, zero_mul])
      fun hj => absurd (Finset.mem_univ j) hj
  have hτd : ∀ j z, fderiv ℝ (τ j) z = -(α • (2 • innerSL ℝ (z - c j))) := fun j z =>
    (((hasFDerivAt_norm_sub_sq z (c j)).const_smul α).const_sub (k j)).fderiv
  have hμd : ∀ j z, fderiv ℝ (μ j) z (z - c j) ≤ 0 := fun j z => by
    have h1 := (((hasFDerivAt_norm_sub_sq z (c j)).sub_const ((r j + η / 2) ^ 2)).mul_const
      ((r j + η) ^ 2 - (r j + η / 2) ^ 2)⁻¹)
    have h2 := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      ((‖z - c j‖ ^ 2 - (r j + η / 2) ^ 2) *
        ((r j + η) ^ 2 - (r j + η / 2) ^ 2)⁻¹)).hasDerivAt.comp_hasFDerivAt z h1
    have h3 : HasFDerivAt (μ j) _ z := h2.const_sub 1
    rw [h3.fderiv]
    simp only [neg_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
      nsmul_eq_mul, Left.neg_nonpos_iff]
    have h4 := inv_pos.2 (hden j)
    refine mul_nonneg Real.smoothTransition.monotone.deriv_nonneg ?_
    positivity
  refine ⟨G, hGsm, hfar, fun j z hz => ?_, fun j z hz hne => ?_, fun j => ?_, fun i j hij => ?_⟩
  · rw [(hnear j z hz).eq_of_nhds]
    have hz' : ‖z - c j‖ ≤ r j + η := mem_closedBall_iff_norm.1 hz
    obtain ⟨hτ1, hτ2⟩ := hτI j z hz'
    obtain ⟨hμ'0, hμ'1⟩ := hμI j z
    by_cases hin : ‖z - c j‖ ≤ r j + η / 2
    · rw [hμ1 j z hin]
      constructor <;> linarith
    · obtain ⟨-, hh1, hh2⟩ := hcollar j z (by linarith [not_le.1 hin]) hz'
      constructor <;>
        nlinarith [mul_nonneg hμ'0 (show (0 : ℝ) ≤ τ j z - h z by linarith),
          mul_nonneg (sub_nonneg.2 hμ'1) (show (0 : ℝ) ≤ τ j z - h z by linarith)]
  · have hz' : ‖z - c j‖ ≤ r j + η := mem_closedBall_iff_norm.1 hz
    have hd := (hh.differentiable (by simp) z).hasFDerivAt.add
      (((hμsm j).differentiable (by simp) z).hasFDerivAt.mul
        ((((hτsm j).differentiable (by simp) z).hasFDerivAt).sub
          (hh.differentiable (by simp) z).hasFDerivAt))
    rw [(hnear j z hz).fderiv_eq]
    erw [hd.fderiv]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply]
    have hτneg : fderiv ℝ (τ j) z (z - c j) < 0 := by
      rw [hτd]
      simp only [neg_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        smul_eq_mul, nsmul_eq_mul, Left.neg_neg_iff]
      have : 0 < ‖z - c j‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      positivity
    obtain ⟨hτ1, -⟩ := hτI j z hz'
    obtain ⟨hμ'0, hμ'1⟩ := hμI j z
    have hμ' := hμd j z
    by_cases hin : ‖z - c j‖ < r j + η / 2
    · have he : μ j =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
          (gt_mem_nhds hin)] with w hw
        exact hμ1 j w hw.le
      rw [he.fderiv_eq, he.eq_of_nhds]
      simp [-map_sub]
      linarith
    · obtain ⟨hd0, hh1, hh2⟩ := hcollar j z (by linarith [not_lt.1 hin]) hz'
      have e1 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ τ j z - h z by linarith) hμ'
      rcases hμ'0.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · nlinarith [mul_neg_of_pos_of_neg h0 hτneg,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hμ'1) hd0.le]
  · have hcj : c j ∈ closedBall (c j) (r j + η) :=
      mem_closedBall_self (by linarith [hr j])
    have he : G =ᶠ[𝓝 (c j)] τ j := by
      have h1 : ∀ᶠ w in 𝓝 (c j), ‖w - c j‖ < r j + η / 2 :=
        (continuous_id.sub continuous_const).norm.continuousAt.eventually
          (gt_mem_nhds (by simp; linarith [hr j]))
      filter_upwards [hnear j (c j) hcj, h1] with w hw hw1
      rw [hw, hμ1 j w hw1.le]
      ring
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · rw [he.eq_of_nhds]
      exact (hτI j (c j) (by simp; linarith [hr j])).1
    · rw [he.fderiv_eq, hτd]
      simp
    · have e2 : fderiv ℝ (τ j) = fun z => (-α) • fderiv ℝ (fun w => ‖w - c j‖ ^ 2) z :=
        funext fun z => by
          rw [hτd, (hasFDerivAt_norm_sub_sq z (c j)).fderiv, neg_smul]
      have hsq : DifferentiableAt ℝ (fderiv ℝ fun w : ℂ => ‖w - c j‖ ^ 2) (c j) :=
        ((((contDiff_id (n := ∞)).sub contDiff_const).norm_sq ℝ).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) _
      rw [he.fderiv.fderiv_eq, e2, fderiv_fun_const_smul hsq, smul_apply, smul_apply,
        fderiv_fderiv_norm_sub_sq_apply, smul_eq_mul]
      have : 0 < ‖v‖ := norm_pos_iff.2 hv
      nlinarith [mul_pos hα (mul_pos this this)]
  · have e : ∀ l, G (c l) = k l := fun l => by
      rw [(hnear l (c l) (mem_closedBall_self (by linarith [hr l]))).eq_of_nhds,
        hμ1 l (c l) (by simp; linarith [hr l])]
      simp [τ]
    simp only [e, k, add_right_inj] at hij
    rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at hij
    exact Fin.ext hij

end Kirby.ExoticTrace
