/-
The pair of pants is a smooth surface with boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.FurtherNotions.PantsBundle.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The pair of pants as a surface

The pair of pants is the set where a polynomial, the product of the powers with respect to its three
boundary circles, is not negative, and the polynomial is regular at its zeros.

## Main statements

* `FurtherNotions.PantsBundle.isCompact_pants`: the pair of pants is compact.
* `FurtherNotions.PantsBundle.exists_manifold_pants`: it is an oriented surface with boundary.
-/

open Set Topology
open PlanarDomain (planeOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

/-- The pair of pants is compact. -/
theorem isCompact_pants : IsCompact pants :=
  (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.add continuous_const).norm).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
    fun _ hz => mem_closedBall_zero_iff.2 hz.1

/-- The power of a point of the plane with respect to the circle of centre `c` and radius `r`. -/
def power (c : ℂ) (r : ℝ) (z : ℂ) : ℝ := ‖z - c‖ ^ 2 - r ^ 2

theorem contDiff_power (c : ℂ) (r : ℝ) : ContDiff ℝ ∞ (power c r) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const

/-- The power with respect to a circle, times another function, is regular at the points of the
circle where the other function is not zero. -/
theorem fderiv_power_mul_ne_zero {c z : ℂ} {r : ℝ} {g : ℂ → ℝ} (hr : 0 < r) (h : ‖z - c‖ = r)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) : fderiv ℝ (power c r * g) z ≠ 0 := by
  have hp : HasFDerivAt (power c r) (2 • innerSL ℝ (z - c)) z :=
    ((hasStrictFDerivAt_norm_sq (z - c)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const c)).sub_const _
  rw [(hp.mul hg.hasFDerivAt).fderiv, power, h, sub_self, zero_smul, zero_add]
  intro h0
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (z - c)) h0
  have h2 : inner ℝ (z - c) (z - c) = r ^ 2 := by rw [real_inner_self_eq_norm_sq, h]
  simp only [smul_apply, innerSL_apply_apply, h2] at h1
  simp [hgz, hr.ne'] at h1

/-- A polynomial that is not negative exactly on the pair of pants. -/
def height : ℂ → ℝ := -(power 0 3 * (power (-1) (1 / 2) * power 1 (1 / 2)))

theorem contDiff_height : ContDiff ℝ ∞ height :=
  ((contDiff_power _ _).mul ((contDiff_power _ _).mul (contDiff_power _ _))).neg

/-- The pair of pants is the set where the polynomial is not negative, and the polynomial is regular
at its zeros. -/
theorem mem_pants_iff_and_fderiv_height_ne_zero (z : ℂ) : (z ∈ pants ↔ 0 ≤ height z) ∧
    (height z = 0 → fderiv ℝ height z ≠ 0) := by
  have h1 := norm_sub_le (z + 1) (z - 1)
  have h2 := norm_sub_le (z + 1) 1
  have h3 := norm_add_le (z - 1) 1
  norm_num at h1 h2 h3
  have hlt (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : power c r z < 0 ↔ ‖z - c‖ < r := by
    rw [power, sub_neg, sq_lt_sq₀ (norm_nonneg _) hr]
  have hgt (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : 0 < power c r z ↔ r < ‖z - c‖ := by
    rw [power, sub_pos, sq_lt_sq₀ hr (norm_nonneg _)]
  have a0 := hlt 0 zero_le_three
  have a1 := hlt (-1) one_half_pos.le
  have a2 := hlt 1 one_half_pos.le
  have b0 := hgt 0 zero_le_three
  have b1 := hgt (-1) one_half_pos.le
  have b2 := hgt 1 one_half_pos.le
  rw [sub_zero] at a0 b0
  rw [sub_neg_eq_add] at a1 b1
  refine ⟨⟨?_, fun h => ?_⟩, fun h => ?_⟩
  · rintro ⟨h, h', h''⟩
    exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 fun h0 => h.not_gt (b0.1 h0))
      (mul_nonneg (not_lt.1 fun h0 => h'.not_gt (a1.1 h0))
        (not_lt.1 fun h0 => h''.not_gt (a2.1 h0))))
  · replace h : power 0 3 z * (power (-1) (1 / 2) z * power 1 (1 / 2) z) ≤ 0 := neg_nonneg.1 h
    refine ⟨not_lt.1 fun h0 => h.not_gt (mul_pos (b0.2 h0) (mul_pos (b1.2 ?_) (b2.2 ?_))),
      not_lt.1 fun h0 => h.not_gt (mul_pos_of_neg_of_neg (a0.2 ?_)
        (mul_neg_of_neg_of_pos (a1.2 h0) (b2.2 ?_))),
      not_lt.1 fun h0 => h.not_gt (mul_pos_of_neg_of_neg (a0.2 ?_)
        (mul_neg_of_pos_of_neg (b1.2 ?_) (a2.2 h0)))⟩ <;> linarith
  · rw [height, fderiv_neg, neg_ne_zero]
    have hd (c : ℂ) (r : ℝ) : DifferentiableAt ℝ (power c r) z :=
      (contDiff_power c r).differentiable (by simp) z
    have hc {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (h0 : power c r z = 0) : ‖z - c‖ = r :=
      le_antisymm (not_lt.1 fun h => ((hgt c hr).2 h).ne' h0)
        (not_lt.1 fun h => ((hlt c hr).2 h).ne h0)
    rcases mul_eq_zero.1 (neg_eq_zero.1 h) with h | h
    · have h0 := hc zero_le_three h
      refine fderiv_power_mul_ne_zero three_pos h0 ((hd _ _).mul (hd _ _))
        (mul_pos (b1.2 ?_) (b2.2 ?_)).ne' <;> rw [sub_zero] at h0 <;> linarith
    rcases mul_eq_zero.1 h with h | h
    · have h0 := hc one_half_pos.le h
      rw [mul_left_comm]
      refine fderiv_power_mul_ne_zero one_half_pos h0 ((hd _ _).mul (hd _ _))
        (mul_neg_of_neg_of_pos (a0.2 ?_) (b2.2 ?_)).ne <;> rw [sub_neg_eq_add] at h0 <;> linarith
    · have h0 := hc one_half_pos.le h
      rw [← mul_assoc, mul_comm]
      refine fderiv_power_mul_ne_zero one_half_pos h0 ((hd _ _).mul (hd _ _))
        (mul_neg_of_neg_of_pos (a0.2 ?_) (b1.2 ?_)).ne <;> linarith

/-- **The pair of pants is an oriented surface with boundary**, smoothly embedded in the plane. -/
theorem exists_manifold_pants : ∃ (P : Type) (_ : TopologicalSpace P)
    (_ : ChartedSpace (EuclideanHalfSpace 2) P) (_ : IsManifold (𝓡∂ 2) ∞ P) (b : P ≃ₜ pants)
    (oP : Manifold.Orientation (𝓡∂ 2) P), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) ∧
      oP.Preserves planeOrientation fun x => (b x : ℂ) := by
  let J := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hJ : ContDiff ℝ ∞ (height ∘ J) := contDiff_height.comp J.contDiff
  have hreg (x) (hx : (height ∘ J) x = 0) :
      Function.Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (height ∘ J) x) := by
    rw [mfderiv_eq_fderiv, fderiv_comp x (contDiff_height.differentiable (by simp) _)
      J.differentiableAt, J.fderiv]
    exact (LinearMap.surjective (f := (fderiv ℝ height (J x)).toLinearMap) fun h =>
      (mem_pants_iff_and_fderiv_height_ne_zero _).2 hx
        (ContinuousLinearMap.coe_injective h)).comp J.surjective
  obtain ⟨_, _, h1, h2, -⟩ := Manifold.exists_manifold_superlevel (m := 1) (H := height ∘ J)
    (K := J ⁻¹' pants) hJ.contMDiff (fun x => (mem_pants_iff_and_fderiv_height_ne_zero _).1) hreg
  let b : (J ⁻¹' pants) ≃ₜ pants := J.toHomeomorph.subtype fun _ => Iff.rfl
  have hb : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun x => (b x : ℂ) := J.contDiff.contMDiff.comp h1
  refine ⟨J ⁻¹' pants, inferInstance, inferInstance, inferInstance, b,
    planeOrientation.comap (fun x => (b x : ℂ)) (hb.of_le (by simp)) fun x => ?_, hb,
    Manifold.Orientation.preserves_comap _ _ _ _⟩
  have h3 := mfderiv_comp x J.differentiableAt.mdifferentiableAt (h1.mdifferentiable (by simp) x)
  change Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (J ∘ Subtype.val) x)
  rw [h3, mfderiv_eq_fderiv, J.fderiv]
  exact J.bijective.comp (h2 x)

end FurtherNotions.PantsBundle
