/-
A positive chart of space around an embedded square.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# A chart around an embedded square

An embedded square `b` in space is, after an affine change of its parameters that may turn the
second one round, the flat square `[-1, 1] × [-2, 2] × {0}` of a positive band chart of the whole
space.  A band chart can be thinned so that the cube of a band slide meets a given closed set
only if the flat square does.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace FurtherProofs.RationalSurgery.Kirby

/-- An increasing function that is the identity up to `0` and stays bounded above. -/
def softCap (s : ℝ) : ℝ := s / (1 + s * expNegInvGlue s)

/-- The denominator of the soft cap is at least one. -/
theorem one_le_softCap_denom (s : ℝ) : 1 ≤ 1 + s * expNegInvGlue s := by
  rcases le_or_gt s 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · linarith [mul_nonneg h.le (expNegInvGlue.nonneg s)]

/-- The soft cap is the identity on nonpositive numbers. -/
theorem softCap_of_nonpos {s : ℝ} (h : s ≤ 0) : softCap s = s := by
  simp [softCap, expNegInvGlue.zero_of_nonpos h]

/-- The soft cap is below `3`. -/
theorem softCap_lt (s : ℝ) : softCap s < 3 := by
  have hd := one_le_softCap_denom s
  rw [softCap, div_lt_iff₀ (by linarith)]
  rcases le_or_gt s 1 with h | h
  · linarith
  · have he : 1 / 3 < expNegInvGlue s := by
      rw [expNegInvGlue, if_neg (by linarith)]
      calc (1 : ℝ) / 3 < Real.exp (-1) := by
            rw [Real.exp_neg, one_div]
            exact inv_strictAnti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
        _ ≤ Real.exp (-s⁻¹) := Real.exp_le_exp.2 (neg_le_neg (inv_le_one_of_one_le₀ h.le))
    nlinarith [mul_lt_mul_of_pos_left he (show (0 : ℝ) < s by linarith)]

/-- The soft cap is smooth. -/
theorem contDiff_softCap : ContDiff ℝ ∞ softCap :=
  contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun s => (lt_of_lt_of_le one_pos (one_le_softCap_denom s)).ne'

/-- The soft cap increases with nonzero slope. -/
theorem deriv_softCap_pos (s : ℝ) : 0 < deriv softCap s := by
  have hd := one_le_softCap_denom s
  have he : HasDerivAt expNegInvGlue (deriv expNegInvGlue s) s :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
  have hq : HasDerivAt softCap
      ((1 * (1 + s * expNegInvGlue s)
          - s * (0 + (1 * expNegInvGlue s + s * deriv expNegInvGlue s))) /
        (1 + s * expNegInvGlue s) ^ 2) s :=
    (hasDerivAt_id s).fun_div ((hasDerivAt_const s 1).fun_add ((hasDerivAt_id s).fun_mul he))
      (by linarith)
  rw [hq.deriv]
  refine div_pos ?_ (by positivity)
  have key : s * s * deriv expNegInvGlue s < 1 := by
    rcases le_or_gt s 0 with h | h
    · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => by
        rw [expNegInvGlue.zero_of_nonpos h]; exact expNegInvGlue.nonneg r)]
      simp
    · have hev : expNegInvGlue =ᶠ[𝓝 s] fun r => Real.exp (-r⁻¹) := by
        filter_upwards [eventually_gt_nhds h] with r hr
        simp only [expNegInvGlue, if_neg (not_le.2 hr)]
      rw [hev.deriv_eq, ((((hasDerivAt_inv h.ne').fun_neg)).exp).deriv]
      have : Real.exp (-s⁻¹) < 1 := Real.exp_lt_one_iff.2 (by simp [h])
      field_simp
      simpa [one_div] using this
  nlinarith

/-- An increasing function that is the identity on `[-M, M]` and has all its values within `ε`
of that interval. -/
theorem exists_clampMap {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧ (∀ x, |x| ≤ M → h x = x) ∧
      (∀ x, |h x| < M + ε) ∧ deriv h 0 = 1 := by
  set g : ℝ → ℝ := fun s => ε / 3 * softCap (3 / ε * s)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
      (contDiff_softCap.comp (contDiff_const.mul contDiff_id))
  have hg0 : ∀ s ≤ 0, g s = s := fun s hs => by
    have : 3 / ε * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    simp only [g, softCap_of_nonpos this]
    field_simp
  have hgb : ∀ s, g s < ε := fun s => by
    have := mul_lt_mul_of_pos_left (softCap_lt (3 / ε * s)) (show 0 < ε / 3 by positivity)
    simp only [g]
    linarith
  have hgd : ∀ s, HasDerivAt g (deriv softCap (3 / ε * s)) s := fun s => by
    have h1 : HasDerivAt (fun r => softCap (3 / ε * r))
        (deriv softCap (3 / ε * s) * (3 / ε * 1)) s :=
      ((contDiff_softCap.differentiable (by simp) _).hasDerivAt).comp (h := fun r => 3 / ε * r) s
        ((hasDerivAt_id' s).const_mul (3 / ε))
    have h2 := h1.const_mul (ε / 3)
    rwa [show ε / 3 * (deriv softCap (3 / ε * s) * (3 / ε * 1)) = deriv softCap (3 / ε * s) by
      field_simp] at h2
  have hgm : StrictMono g := strictMono_of_deriv_pos fun s => by
    rw [(hgd s).deriv]; exact deriv_softCap_pos _
  set h₁ : ℝ → ℝ := fun x => M + g (x - M)
  set h : ℝ → ℝ := fun x => -M - g (-M - h₁ x)
  have hh₁ : ContDiff ℝ ∞ h₁ := contDiff_const.add (hg.comp (contDiff_id.sub contDiff_const))
  have hh : ContDiff ℝ ∞ h := contDiff_const.sub (hg.comp (contDiff_const.sub hh₁))
  have hd₁ : ∀ x, HasDerivAt h₁ (deriv softCap (3 / ε * (x - M)) * 1) x := fun x =>
    HasDerivAt.const_add M
      (HasDerivAt.comp (h₂ := g) (h := fun x => x - M) x (hgd (x - M))
        ((hasDerivAt_id' x).sub_const M))
  have hd : ∀ x, HasDerivAt h (-(deriv softCap (3 / ε * (-M - h₁ x)) *
      -(deriv softCap (3 / ε * (x - M)) * 1))) x := fun x =>
    HasDerivAt.const_sub (-M)
      (HasDerivAt.comp (h₂ := g) (h := fun x => -M - h₁ x) x (hgd (-M - h₁ x))
        ((hd₁ x).const_sub (-M)))
  have hid : ∀ x, |x| ≤ M → h x = x := fun x hx => by
    obtain ⟨h0, h1⟩ := abs_le.1 hx
    have e : h₁ x = x := by simp only [h₁, hg0 _ (sub_nonpos.2 h1)]; ring
    simp only [h, e, hg0 _ (show -M - x ≤ 0 by linarith)]
    ring
  refine ⟨h, hh, fun x => ?_, hid, fun x => abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · rw [(hd x).deriv]
    simp only [mul_one, mul_neg, neg_neg]
    exact mul_pos (deriv_softCap_pos _) (deriv_softCap_pos _)
  · simp only [h]; linarith [hgb (-M - h₁ x)]
  · have e₁ : h₁ x < M + ε := by simp only [h₁]; linarith [hgb (x - M)]
    rcases le_or_gt (-M) (h₁ x) with h' | h'
    · simp only [h, hg0 _ (sub_nonpos.2 h')]; linarith
    · have := hgm (show (0 : ℝ) < -M - h₁ x by linarith)
      rw [hg0 0 le_rfl] at this
      simp only [h]
      linarith
  · rw [(hd 0).deriv]
    have hs : ∀ r ≤ (0 : ℝ), deriv softCap r = 1 := fun r hr => by
      have huniq : UniqueDiffWithinAt ℝ (Iic r) r := uniqueDiffWithinAt_Iic r
      rw [← (contDiff_softCap.differentiable (by simp) r).derivWithin huniq]
      refine ((hasDerivWithinAt_id r (Iic r)).congr (fun s hs => ?_) ?_).derivWithin huniq
      · exact softCap_of_nonpos (le_trans hs hr)
      · exact softCap_of_nonpos hr
    have h3 : (0 : ℝ) ≤ 3 / ε := by positivity
    have e : h₁ 0 = 0 := by simp only [h₁, hg0 _ (show (0 : ℝ) - M ≤ 0 by linarith)]; ring
    rw [e, hs _ (mul_nonpos_of_nonneg_of_nonpos h3 (by linarith)),
      hs _ (mul_nonpos_of_nonneg_of_nonpos h3 (by linarith))]
    norm_num

end FurtherProofs.RationalSurgery.Kirby
