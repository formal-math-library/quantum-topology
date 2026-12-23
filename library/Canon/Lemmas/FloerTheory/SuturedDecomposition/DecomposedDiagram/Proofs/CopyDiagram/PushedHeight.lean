/-
A height pushed to the extreme values.
-/
import Canon.Lemmas.Sutured.Profile
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Pushing a height to the extreme values

A function `E` with values in `(-1, 1)` is pushed to `±1` where a second function `g` is `±1`.
Off a closed set on which `g` is not extreme the two have one sign and both increase along the
vectors concerned, so the pushed function has the zeros of `E` and increases with it.

## Main results

* `FarFloer.Sutured.exists_pushedHeight`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth function that is zero up to `a` and rises from there to one at one. -/
private theorem exists_pushProfile {a : ℝ} (ha : a < 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ≤ a, φ x = 0 ∧ deriv φ x = 0) ∧ (∀ x, 0 ≤ deriv φ x) ∧
      (∀ x, a < x → 0 < deriv φ x) ∧ φ 1 = 1 ∧ ∀ x ≤ 1, φ x ∈ Icc (0 : ℝ) 1 := by
  have hc : 0 < expNegInvGlue (1 - a) := expNegInvGlue.pos_of_pos (sub_pos.2 ha)
  set φ : ℝ → ℝ := fun x => expNegInvGlue (x - a) / expNegInvGlue (1 - a)
  have hs : ContDiff ℝ ∞ φ :=
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have hnn : ∀ x, 0 ≤ φ x := fun x => div_nonneg (expNegInvGlue.nonneg _) hc.le
  have h0 : ∀ x ≤ a, φ x = 0 ∧ deriv φ x = 0 := fun x hx => by
    have h : φ x = 0 := by
      simp only [φ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hx), zero_div]
    exact ⟨h, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => h.trans_le (hnn y))⟩
  have hpos : ∀ x, a < x → 0 < deriv φ x := fun x hx => by
    have h := ((_root_.Sutured.Profile.hasDerivAt_expNegInvGlue (sub_pos.2 hx)).comp x
      ((hasDerivAt_id x).sub_const a)).div_const (expNegInvGlue (1 - a))
    rw [show deriv φ x = _ from h.deriv]
    exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos (sub_pos.2 hx) 2)))
      one_pos) hc
  have hd : ∀ x, 0 ≤ deriv φ x := fun x =>
    (le_or_gt x a).elim (fun h => (h0 x h).2.ge) fun h => (hpos x h).le
  have h1 : φ 1 = 1 := div_self hc.ne'
  exact ⟨φ, hs, h0, hd, hpos, h1, fun x hx =>
    ⟨hnn x, (monotone_of_deriv_nonneg (hs.differentiable (by simp)) hd hx).trans_eq h1⟩⟩

/-- **The pushed height.**  Off the closed set `Z`, on which `g` is not extreme, the functions
`g` and `E` have one sign; the pushed height is `E` on `Z` and where `g` vanishes, is extreme
where `g` is, has the zeros of `E` and increases along every vector along which `E` does and,
off `Z`, also `g` does. -/
theorem exists_pushedHeight {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [CompactSpace N] {E g : N → ℝ}
    (hE : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ E) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hEI : ∀ q, |E q| < 1) (hgI : ∀ q, g q ∈ Icc (-1 : ℝ) 1) {Z : Set N} (hZ : IsClosed Z)
    (hZg : ∀ q ∈ Z, |g q| < 1) (hsign : ∀ q ∉ Z, 0 < g q * E q) :
    ∃ f : N → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q, f q = 0 ↔ E q = 0) ∧ (∀ q, g q = 1 → f q = 1) ∧ (∀ q, g q = -1 → f q = -1) ∧
      (∀ q, q ∈ Z ∨ g q = 0 → f q = E q) ∧
      ∀ q (v : TangentSpace (𝓡∂ 3) q),
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q v) →
        (q ∉ Z → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q v)) →
          0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v) := by
  obtain ⟨m, hm1, hm⟩ : ∃ m < (1 : ℝ), ∀ q ∈ Z, |g q| ≤ m := by
    rcases Z.eq_empty_or_nonempty with hem | hem
    · exact ⟨0, one_pos, fun q hq => absurd (hem ▸ hq) (notMem_empty q)⟩
    · obtain ⟨q, hq, hmax⟩ := hZ.isCompact.exists_isMaxOn hem hg.continuous.abs.continuousOn
      exact ⟨|g q|, hZg q hq, fun r hr => hmax hr⟩
  obtain ⟨a, ha0, ha1, hlev⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ q, a < |g q| → q ∉ Z :=
    ⟨(max m 0 + 1) / 2, by linarith [le_max_right m 0], by linarith [max_lt hm1 one_pos],
      fun q hq hz => by linarith [hm q hz, le_max_left m 0, max_lt hm1 one_pos]⟩
  obtain ⟨φ, hφs, hφ0, hφd, hφpos, hφ1, hφI⟩ := exists_pushProfile ha1
  set f : N → ℝ := fun q => E q * (1 - φ (g q) - φ (-g q)) + φ (g q) - φ (-g q)
  have hmid : ∀ q, |g q| ≤ a → f q = E q := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    simp [f, (hφ0 _ h2).1, (hφ0 (-g q) (by linarith)).1]
  have hbd : ∀ q, f q ∈ Icc (-1 : ℝ) 1 ∧ (f q = 0 ↔ E q = 0) ∧
      0 ≤ 1 - φ (g q) - φ (-g q) := fun q => by
    obtain ⟨hE1, hE2⟩ := abs_lt.1 (hEI q)
    rcases le_or_gt (g q) 0 with h' | h'
    · obtain ⟨hk1, hk2⟩ := hφI (-g q) (by linarith [(hgI q).1])
      simp only [f, (hφ0 _ (h'.trans ha0.le)).1]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, by linarith⟩
      rcases le_or_gt |g q| a with hq | hq
      · simp [(hφ0 (-g q) (by linarith [neg_abs_le (g q)])).1]
      · have hneg : E q < 0 := by nlinarith [hsign q (hlev q hq)]
        exact iff_of_false (ne_of_lt (by nlinarith)) hneg.ne
    · obtain ⟨hk1, hk2⟩ := hφI (g q) (hgI q).2
      simp only [f, (hφ0 (-g q) (by linarith)).1]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, by linarith⟩
      rcases le_or_gt |g q| a with hq | hq
      · simp [(hφ0 (g q) ((le_abs_self _).trans hq)).1]
      · have hpos : 0 < E q := by nlinarith [hsign q (hlev q hq)]
        exact iff_of_false (ne_of_gt (by nlinarith)) hpos.ne'
  refine ⟨f, ((hE.mul ((contMDiff_const.sub (hφs.contMDiff.comp hg)).sub
      (hφs.contMDiff.comp hg.neg))).add (hφs.contMDiff.comp hg)).sub
        (hφs.contMDiff.comp hg.neg), fun q => (hbd q).1, fun q => (hbd q).2.1, fun q hq => ?_,
    fun q hq => ?_, fun q hq => hmid q ?_, fun q v hEv hgv => ?_⟩
  · simp [f, hq, hφ1, (hφ0 (-1) (by linarith)).1]
  · simp [f, hq, hφ1, (hφ0 (-1) (by linarith)).1]
  · rcases hq with hq | hq
    · exact le_of_not_gt fun h => hlev q h hq
    · rw [hq, abs_zero]; exact ha0.le
  obtain ⟨DE, hDE, hDE'⟩ : ∃ DE : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) E q DE ∧
      0 < DE v := ⟨_, ((hE q).mdifferentiableAt (by simp)).hasMFDerivAt, hEv⟩
  obtain ⟨Dg, hDg, hDg'⟩ : ∃ Dg : E3 →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g q Dg ∧
      (q ∉ Z → 0 < Dg v) := ⟨_, ((hg q).mdifferentiableAt (by simp)).hasMFDerivAt, hgv⟩
  have hKp : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => φ (g r)) q (deriv φ (g q) • Dg) := by
    refine ((hφs.differentiable (by simp) (g q)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q
      hDg).congr_mfderiv ?_
    ext x
    show Dg x * deriv φ (g q) = deriv φ (g q) * Dg x
    exact mul_comm _ _
  have hKm : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => φ (-g r)) q (-(deriv φ (-g q)) • Dg) := by
    refine ((hφs.differentiable (by simp) (-g q)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q
      hDg.neg).congr_mfderiv ?_
    ext x
    show (-(Dg x)) * deriv φ (-g q) = -(deriv φ (-g q)) * Dg x
    ring
  have hF := ((hDE.mul ((((hasMFDerivAt_const (1 : ℝ) q).sub hKp).sub hKm))).add hKp).sub hKm
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun
    (show HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f q _ from hF).mfderiv v).symm
  change E3 at v
  show 0 < ((E q • ((0 : E3 →L[ℝ] ℝ) - deriv φ (g q) • Dg - -(deriv φ (-g q)) • Dg) +
    (1 - φ (g q) - φ (-g q)) • DE) + deriv φ (g q) • Dg - -(deriv φ (-g q)) • Dg) v
  simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
  suffices h : 0 < (1 - φ (g q) - φ (-g q)) * DE v +
      (deriv φ (g q) * (1 - E q) + deriv φ (-g q) * (1 + E q)) * Dg v from
    h.trans_eq (by ring)
  obtain ⟨hE1, hE2⟩ := abs_lt.1 (hEI q)
  rcases le_or_gt |g q| a with h' | h'
  · obtain ⟨h1, h2⟩ := abs_le.1 h'
    rw [(hφ0 _ h2).1, (hφ0 _ h2).2, (hφ0 (-g q) (by linarith)).1,
      (hφ0 (-g q) (by linarith)).2]
    simpa using hDE'
  · refine add_pos_of_nonneg_of_pos (mul_nonneg (hbd q).2.2 hDE'.le)
      (mul_pos ?_ (hDg' (hlev q h')))
    rcases lt_abs.1 h' with h'' | h''
    · exact add_pos_of_pos_of_nonneg (mul_pos (hφpos _ h'') (by linarith))
        (mul_nonneg (hφd _) (by linarith))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hφd _) (by linarith))
        (mul_pos (hφpos _ h'') (by linarith))

end FarFloer.Sutured

end
