/-
A squash of space into a neighbourhood of the unit cube.
-/
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A squash of space into a neighbourhood of the unit cube

For every open set that contains the closed unit cube there is a smooth map of space into it,
with positive Jacobian everywhere, which is the identity near the cube.

## Main results

* `LatticeConjectures.Skein.exists_flatStart`: the flat start used for it.
* `LatticeConjectures.Skein.exists_lineSquash`: the squash of the line.
* `LatticeConjectures.Skein.exists_cubeSquash`: the squash of space.
-/

open Set Filter Metric RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- A flat start `p` of the line, `p t = 0` for `t ≤ 0`, that stays within `η` of the identity and
whose tangents meet the vertical at `-a` at height at least `-(a + η)`. -/
theorem exists_flatStart {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ t ≤ 0, p t = 0) ∧ (∀ t, 0 ≤ p t) ∧
      (∀ t, (t + a) * deriv p t - p t ≤ a + η) ∧ ∀ t, t - η ≤ p t := by
  set p : ℝ → ℝ := fun t => t * expNegInvGlue (t / η)
  have hp : ContDiff ℝ ∞ p :=
    contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const η))
  have hp0 : ∀ t ≤ 0, p t = 0 := fun t ht => by
    simp only [p, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hη.le), mul_zero]
  have hpos : ∀ t, 0 ≤ p t := fun t => by
    rcases le_or_gt t 0 with h | h
    · exact (hp0 t h).ge
    · exact mul_nonneg h.le (expNegInvGlue.nonneg _)
  have hd : ∀ t, (t + a) * deriv p t - p t ≤ a + η := fun t => by
    rcases le_or_gt t 0 with h | h
    · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => (hp0 t h).symm ▸ hpos s), hp0 t h]
      linarith
    have hev : p =ᶠ[𝓝 t] fun s => s * Real.exp (-(η / s)) := by
      filter_upwards [lt_mem_nhds h] with s hs
      simp only [p, expNegInvGlue, if_neg (not_le.2 (div_pos hs hη)), inv_div]
    have hder : HasDerivAt (fun s => s * Real.exp (-(η / s)))
        (Real.exp (-(η / t)) * (1 + η / t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(η / s)) (η / t ^ 2) t := by
        refine (((hasDerivAt_inv h.ne').const_mul η).neg.congr_deriv ?_).congr_of_eventuallyEq ?_
        · field_simp
        · exact Eventually.of_forall fun s => by simp [div_eq_mul_inv]
      refine ((hasDerivAt_id t).mul h1.exp).congr_deriv ?_
      simp only [id_eq]
      field_simp
    rw [hev.deriv_eq, hder.deriv, hev.self_of_nhds]
    have hle : Real.exp (-(η / t)) * (1 + η / t) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      linarith [Real.add_one_le_exp (η / t)]
    have he : Real.exp (-(η / t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hη.le h.le))
    calc (t + a) * (Real.exp (-(η / t)) * (1 + η / t)) - t * Real.exp (-(η / t))
        = a * (Real.exp (-(η / t)) * (1 + η / t)) + η * Real.exp (-(η / t)) := by
          field_simp
          ring
      _ ≤ a * 1 + η * 1 := by gcongr
      _ = a + η := by ring
  have hlow : ∀ t, t - η ≤ p t := fun t => by
    rcases le_or_gt t 0 with h | h
    · rw [hp0 t h]
      linarith
    simp only [p, expNegInvGlue, if_neg (not_le.2 (div_pos h hη)), inv_div]
    have hexp := Real.add_one_le_exp (-(η / t))
    calc t - η = t * (1 - η / t) := by field_simp
      _ ≤ t * Real.exp (-(η / t)) := mul_le_mul_of_nonneg_left (by linarith) h.le
  exact ⟨p, hp, hp0, hpos, hd, hlow⟩

/-- A smooth increasing map of the line into a given interval around `[0, 1]` that is the identity
near it. -/
theorem exists_lineSquash {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, 0 < deriv σ x) ∧
      (∀ x ∈ Ioo (-(ε / 2)) (1 + ε / 2), σ x = x) ∧ ∀ x, σ x ∈ Ioo (-ε) (1 + ε) := by
  set a : ℝ := 1 / 2 + ε / 2
  set η : ℝ := ε / 4
  have ha : 0 < a := by positivity
  have hη : 0 < η := by positivity
  set b : ℝ := 1 / 2 + ε
  have hb : a + η < b := by simp only [a, b, η]; linarith
  obtain ⟨p, hp, hp0, hpos, hd, hlow⟩ := exists_flatStart ha hη
  set P : ℝ → ℝ := fun u => p (u - a) + p (-u - a)
  have hP : ContDiff ℝ ∞ P :=
    (hp.comp (contDiff_id.sub contDiff_const)).add (hp.comp (contDiff_id.neg.sub contDiff_const))
  have hden : ∀ u, 0 < b + P u := fun u => by
    have := add_nonneg (hpos (u - a)) (hpos (-u - a))
    simp only [P]
    linarith
  set h : ℝ → ℝ := fun u => b * u / (b + P u)
  have hh : ContDiff ℝ ∞ h :=
    (contDiff_const.mul contDiff_id).div (contDiff_const.add hP) fun u => (hden u).ne'
  refine ⟨fun x => 1 / 2 + h (x - 1 / 2), contDiff_const.add (hh.comp (contDiff_id.sub
    contDiff_const)), fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · set u : ℝ := x - 1 / 2
    have hPu : HasDerivAt P (deriv p (u - a) - deriv p (-u - a)) u := by
      refine (((hp.differentiable (by simp) _).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const a)).add ((hp.differentiable (by simp) _).hasDerivAt.comp u
          ((hasDerivAt_id u).neg.sub_const a))).congr_deriv ?_
      simp [sub_eq_add_neg]
    have hhu := ((hasDerivAt_id u).const_mul b).div (hPu.const_add b) (hden u).ne'
    rw [deriv_const_add]
    rw [deriv_comp_sub_const (f := h), show deriv h u = _ from HasDerivAt.deriv (f := h) hhu]
    refine div_pos ?_ (pow_pos (hden u) 2)
    have h1 := hd (u - a)
    have h2 := hd (-u - a)
    rw [sub_add_cancel] at h1 h2
    have hkey : u * (deriv p (u - a) - deriv p (-u - a)) - P u < b := by
      rcases le_or_gt (u - a) 0 with hu | hu
      · have e1 : deriv p (u - a) = 0 :=
          IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => (hp0 _ hu).symm ▸ hpos s)
        simp only [P, hp0 _ hu, e1]
        linarith
      · have hu' : -u - a ≤ 0 := by linarith
        have e2 : deriv p (-u - a) = 0 :=
          IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => (hp0 _ hu').symm ▸ hpos s)
        simp only [P, hp0 _ hu', e2]
        linarith
    have hb0 : 0 < b := by linarith
    simp only [id_eq, mul_one]
    nlinarith
  · have h1 : p (x - 1 / 2 - a) = 0 := hp0 _ (by simp only [a]; linarith [hx.2])
    have h2 : p (-(x - 1 / 2) - a) = 0 := hp0 _ (by simp only [a]; linarith [hx.1])
    have hb0 : b ≠ 0 := by linarith
    simp only [h, P, h1, h2, add_zero]
    field_simp
    ring
  · set u : ℝ := x - 1 / 2
    have h1 := hlow (u - a)
    have h2 := hlow (-u - a)
    have h1' := hpos (u - a)
    have h2' := hpos (-u - a)
    have hu : -(b + P u) < u ∧ u < b + P u := by
      simp only [P]
      constructor <;> linarith
    have hb0 : 0 < b := by linarith
    have hlo : -b < h u := by
      simp only [h]
      rw [lt_div_iff₀ (hden u)]
      nlinarith [hu.1]
    have hhi : h u < b := by
      simp only [h]
      rw [div_lt_iff₀ (hden u)]
      nlinarith [hu.2]
    change 1 / 2 + h u ∈ _
    simp only [b] at hlo hhi
    constructor <;> linarith

/-- **The squash of space**: a smooth map of space into a given neighbourhood of the closed unit
cube, with positive Jacobian, that is the identity near the cube. -/
theorem exists_cubeSquash {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hcube : Icc 0 1 ⊆ W) :
    ∃ s : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ s ∧
      (∀ x, 0 < det3 (fderiv ℝ s x (1, 0, 0)) (fderiv ℝ s x (0, 1, 0))
        (fderiv ℝ s x (0, 0, 1))) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, s =ᶠ[𝓝 p] id) ∧ ∀ x, s x ∈ W := by
  obtain ⟨δ, hδ, hδW⟩ := isCompact_Icc.exists_cthickening_subset_open hW hcube
  obtain ⟨σ, hσ, hσd, hσid, hσr⟩ := exists_lineSquash hδ
  refine ⟨fun x => (σ x.1, σ x.2.1, σ x.2.2), (hσ.comp contDiff_fst).prodMk
    ((hσ.comp contDiff_snd.fst).prodMk (hσ.comp contDiff_snd.snd)), fun x => ?_, fun p hp => ?_,
    fun x => hδW (mem_cthickening_of_dist_le _
      (max 0 (min (σ x.1) 1), max 0 (min (σ x.2.1) 1), max 0 (min (σ x.2.2) 1)) δ _ ?_ ?_)⟩
  · have hd := fun y => (hσ.differentiable (by simp) y).hasDerivAt.hasFDerivAt
    rw [show fderiv ℝ (fun x : ℝ × ℝ × ℝ => (σ x.1, σ x.2.1, σ x.2.2)) x = _ from
      (((hd _).comp x hasFDerivAt_fst).prodMk
        (((hd _).comp x (hasFDerivAt_fst.comp x hasFDerivAt_snd)).prodMk
          ((hd _).comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)))).fderiv]
    simp only [det3, Function.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, ContinuousLinearMap.coe_snd',
      zero_mul, mul_zero, sub_zero, sub_self, add_zero, gt_iff_lt]
    exact mul_pos (hσd _) (mul_pos (hσd _) (hσd _))
  · have hnear : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-(δ / 2)) (1 + δ / 2) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
      (show p ∈ Ioo (-(δ / 2)) (1 + δ / 2) ×ˢ
        (Ioo (-(δ / 2)) (1 + δ / 2) ×ˢ Ioo (-(δ / 2)) (1 + δ / 2)) from
        ⟨hnear _ ⟨hp.1.1, hp.2.1⟩, hnear _ ⟨hp.1.2.1, hp.2.2.1⟩,
          hnear _ ⟨hp.1.2.2, hp.2.2.2⟩⟩)] with x hx
    simp only [id_eq, hσid _ hx.1, hσid _ hx.2.1, hσid _ hx.2.2]
  · exact ⟨⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩,
      ⟨max_le zero_le_one (min_le_right _ _), max_le zero_le_one (min_le_right _ _),
        max_le zero_le_one (min_le_right _ _)⟩⟩
  · have key : ∀ t, dist (σ t) (max 0 (min (σ t) 1)) ≤ δ := fun t => by
      obtain ⟨h1, h2⟩ := hσr t
      rw [Real.dist_eq, abs_le]
      constructor
      · linarith [max_le (show (0 : ℝ) ≤ σ t + δ by linarith)
          ((min_le_left (σ t) 1).trans (by linarith : σ t ≤ σ t + δ))]
      · linarith [(le_min (by linarith : σ t - δ ≤ σ t) (by linarith : σ t - δ ≤ 1)).trans
          (le_max_right 0 (min (σ t) 1))]
    exact max_le (key _) (max_le (key _) (key _))

end LatticeConjectures.Skein
