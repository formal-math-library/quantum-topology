/-
Parameters in which a proper function is linear near its ends.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Straight ends

A smooth proper function of the line with no critical value of absolute value above `b₀` runs
monotonely to infinity outside a segment.  So it is linear of slope `1` or `-1` there in a new
parameter, which is a smooth increasing bijection of the line.

## Main results

* `FoamCat.KirbyColour.exists_band`: the segment below a given level.
* `FoamCat.KirbyColour.exists_straightening`: the new parameter.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FoamCat.KirbyColour

variable {f : ℝ → ℝ} {b₀ b : ℝ}

/-- Below a level above every critical value a proper function stays exactly on one segment. -/
theorem exists_band (hf : ContDiff ℝ ∞ f) (h0 : 0 ≤ b₀) (hb : b₀ < b)
    (hder : ∀ u, b₀ < |f u| → deriv f u ≠ 0)
    (hprop : Tendsto (fun u => |f u|) (cocompact ℝ) atTop) :
    ∃ l r, l < r ∧ |f l| = b ∧ |f r| = b ∧ (∀ u ∈ Icc l r, |f u| ≤ b) ∧
      ∀ u ∉ Icc l r, b < |f u| := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous fun u => |f u| := hf.continuous.abs
  have hcrit : ∀ u, IsLocalExtr (fun v => f v ^ 2) u → |f u| ≤ b₀ := by
    intro u hu
    by_contra h
    have h1 := hu.deriv_eq_zero
    rw [show (fun v => f v ^ 2) = fun v => f v * f v from funext fun v => sq (f v),
      ((hd u).hasDerivAt.fun_mul (hd u).hasDerivAt).deriv] at h1
    have h1' : f u * deriv f u = 0 := by linarith
    replace h1 : f u = 0 ∨ deriv f u = 0 := mul_eq_zero.1 h1'
    rcases h1 with h1 | h1
    · rw [h1, abs_zero] at h; exact h h0
    · exact hder u (not_le.1 h) h1
  obtain ⟨u₀, hu₀⟩ := hc.exists_forall_le hprop
  have hu₀b : |f u₀| ≤ b₀ := hcrit u₀ (Or.inl (Eventually.of_forall fun v => sq_le_sq.2 (hu₀ v)))
  set K := {u | |f u| ≤ b}
  have hK : IsCompact K := by
    obtain ⟨R, hR, hR'⟩ := mem_cocompact.1 (hprop.eventually (eventually_gt_atTop b))
    exact hR.of_isClosed_subset (isClosed_le hc continuous_const) fun u hu => by
      by_contra hu'
      exact not_lt.2 hu (show b < |f u| from hR' hu')
  have hne : K.Nonempty := ⟨u₀, hu₀b.trans hb.le⟩
  have hl := hK.sInf_mem hne
  have hr := hK.sSup_mem hne
  set l := sInf K
  set r := sSup K
  have hlu : l ≤ u₀ := csInf_le hK.bddBelow (hu₀b.trans hb.le)
  have hur : u₀ ≤ r := le_csSup hK.bddAbove (hu₀b.trans hb.le)
  have hout : ∀ u ∉ Icc l r, b < |f u| := fun u hu => not_le.1 fun h =>
    hu ⟨csInf_le hK.bddBelow h, le_csSup hK.bddAbove h⟩
  have hlb : |f l| = b := by
    refine le_antisymm hl (not_lt.1 fun h => ?_)
    obtain ⟨v, hv, hvl⟩ := (Eventually.and
      (eventually_mem_nhdsWithin.mono fun v (hv : v ∈ Iio l) => hout v fun h' => not_lt.2 h'.1 hv)
      ((hc.continuousAt.eventually_lt_const h).filter_mono nhdsWithin_le_nhds)).exists
    exact lt_asymm hv hvl
  have hrb : |f r| = b := by
    refine le_antisymm hr (not_lt.1 fun h => ?_)
    obtain ⟨v, hv, hvl⟩ := (Eventually.and
      (eventually_mem_nhdsWithin.mono fun v (hv : v ∈ Ioi r) => hout v fun h' => not_lt.2 h'.2 hv)
      ((hc.continuousAt.eventually_lt_const h).filter_mono nhdsWithin_le_nhds)).exists
    exact lt_asymm hv hvl
  refine ⟨l, r, ?_, hlb, hrb, fun u hu => ?_, hout⟩
  · refine lt_of_le_of_ne (hlu.trans hur) fun h => ?_
    rw [le_antisymm hlu (h ▸ hur : u₀ ≤ l)] at hlb
    linarith
  · obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu⟩
      (hf.continuous.pow 2).continuousOn
    have hv' : |f v| ≤ b := by
      rcases hv.1.eq_or_lt with h | h
      · exact h ▸ hlb.le
      rcases hv.2.eq_or_lt with h' | h'
      · exact h' ▸ hrb.le
      exact (hcrit v (Or.inr (hmax.isLocalMax (Icc_mem_nhds h h')))).trans hb.le
    exact (sq_le_sq.1 (hmax hu)).trans hv'

/-- **Straight ends.**  In the parameter `θ` the function is `-(D₀ * θ)` before the segment
`[l, r]` below the level `b` and `D₁ * θ` after it. -/
theorem exists_straightening (hf : ContDiff ℝ ∞ f) (h0 : 0 ≤ b₀) (hb : b₀ < b)
    (hder : ∀ u, b₀ < |f u| → deriv f u ≠ 0)
    (hprop : Tendsto (fun u => |f u|) (cocompact ℝ) atTop) {D₀ D₁ : ℝ} (hD₀ : D₀ * D₀ = 1)
    (hD₁ : D₁ * D₁ = 1) (hbot : ∀ᶠ u in atBot, 0 < D₀ * f u)
    (htop : ∀ᶠ u in atTop, 0 < D₁ * f u) :
    ∃ θ l r, ContDiff ℝ ∞ θ ∧ (∀ u, 0 < deriv θ u) ∧ Function.Surjective θ ∧ θ l = -b ∧
      θ r = b ∧ (∀ u ∈ Icc l r, |f u| ≤ b) ∧ (∀ u, r ≤ u → f u = D₁ * θ u) ∧
      ∀ u ≤ l, f u = -(D₀ * θ u) := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨b₁, hb₀₁, hb₁b⟩ := exists_between hb
  have hb₁ : 0 < b₁ := h0.trans_lt hb₀₁
  obtain ⟨l₁, r₁, h₁, hl₁, hr₁, -, hout₁⟩ := exists_band hf h0 hb₀₁ hder hprop
  obtain ⟨l, r, -, hl, hr, hin, hout⟩ := exists_band hf h0 hb hder hprop
  -- a half line beyond the lower level
  have habs : ∀ {D : ℝ} {v : ℝ}, D * D = 1 → 0 < D * v → D * v = |v| := fun {D v} hD hv => by
    have : |D| = 1 := by rcases mul_self_eq_one_iff.1 hD with h | h <;> simp [h]
    rw [← abs_of_pos hv, abs_mul, this, one_mul]
  have hside : ∀ u, u ≤ l₁ ∨ r₁ ≤ u → b₁ ≤ |f u| := by
    intro u hu
    by_contra h
    rcases hu with hu | hu
    · rcases hu.lt_or_eq with hu | rfl
      · exact h (hout₁ u fun h' => not_lt.2 h'.1 hu).le
      · exact h hl₁.ge
    · rcases hu.lt_or_eq with hu | rfl
      · exact h (hout₁ u fun h' => not_lt.2 h'.2 hu).le
      · exact h hr₁.ge
  have hsign : ∀ {s : Set ℝ} (D : ℝ), D * D = 1 → IsPreconnected s →
      (∀ u ∈ s, b₁ ≤ |f u|) → (∃ u ∈ s, 0 < D * f u) → ∀ u ∈ s, D * f u = |f u| := by
    intro s D hD hs hsb hex u hu
    obtain ⟨v, hv, hpos⟩ := hex
    refine habs hD (not_le.1 fun h => ?_)
    obtain ⟨w, hw, hw0⟩ :=
      hs.intermediate_value hu hv (continuous_const.mul hf.continuous).continuousOn ⟨h, hpos.le⟩
    rcases mul_eq_zero.1 hw0 with h' | h'
    · simp [h'] at hD
    · have := hsb w hw
      rw [h', abs_zero] at this
      linarith
  have hgr : ∀ u, r₁ ≤ u → D₁ * f u = |f u| := hsign D₁ hD₁ isPreconnected_Ici
    (fun u hu => hside u (Or.inr hu))
    (((eventually_ge_atTop r₁).and htop).exists.imp fun u h => ⟨h.1, h.2⟩)
  have hgl : ∀ u ≤ l₁, D₀ * f u = |f u| := hsign D₀ hD₀ isPreconnected_Iic
    (fun u hu => hside u (Or.inl hu))
    (((eventually_le_atBot l₁).and hbot).exists.imp fun u h => ⟨h.1, h.2⟩)
  have hll : l < l₁ := by
    refine not_le.1 fun h => ?_
    rcases h.lt_or_eq with h | h
    · have := hout l₁ fun h' => not_lt.2 h'.1 h
      linarith
    · rw [← h] at hl; linarith
  have hrr : r₁ < r := by
    refine not_le.1 fun h => ?_
    rcases h.lt_or_eq with h | h
    · have := hout r₁ fun h' => not_lt.2 h'.2 h
      linarith
    · rw [h] at hr; linarith
  -- no turning on the half lines
  have hmono : ∀ {s : Set ℝ} (D : ℝ), D * D = 1 → s.OrdConnected →
      (∀ u ∈ s, b₁ ≤ |f u|) → ∀ p ∈ s, ∀ q ∈ s, p < q → D * f p < D * f q →
      ∀ u ∈ s, 0 < D * deriv f u := by
    intro s D hD hs hsb p hp q hq hpq hlt u hu
    obtain ⟨w, hw, hw'⟩ := exists_deriv_eq_slope (fun x => D * f x) hpq
      (continuous_const.mul hf.continuous).continuousOn
      ((hd.const_mul D).differentiableOn)
    have hdD : ∀ x, deriv (fun x => D * f x) x = D * deriv f x := fun x =>
      ((hd x).hasDerivAt.const_mul D).deriv
    have hwpos : 0 < D * deriv f w := by
      rw [← hdD, hw']
      exact div_pos (by linarith) (sub_pos.2 hpq)
    refine not_le.1 fun h => ?_
    obtain ⟨x, hx, hx0⟩ := hs.isPreconnected.intermediate_value hu
      (hs.out hp hq ⟨hw.1.le, hw.2.le⟩)
      (continuous_const.mul (hf.continuous_deriv (by simp))).continuousOn ⟨h, hwpos.le⟩
    rcases mul_eq_zero.1 hx0 with h' | h'
    · simp [h'] at hD
    · exact hder x (hb₀₁.trans_le (hsb x hx)) h'
  have hgr' : ∀ u, r₁ ≤ u → 0 < D₁ * deriv f u := fun u hu => hmono D₁ hD₁ ordConnected_Ici
    (fun u hu => hside u (Or.inr hu)) r₁ self_mem_Ici r hrr.le hrr
    (by rw [hgr r₁ le_rfl, hgr r hrr.le, hr₁, hr]; exact hb₁b) u hu
  have hgl' : ∀ u ≤ l₁, 0 < -D₀ * deriv f u := fun u hu => hmono (-D₀) (by rw [neg_mul_neg, hD₀])
    ordConnected_Iic (fun u hu => hside u (Or.inl hu)) l hll.le l₁ self_mem_Iic hll
    (by rw [neg_mul, neg_mul, hgl l hll.le, hgl l₁ le_rfl, hl₁, hl]; linarith) u hu
  -- the parameter
  set ℓ : ℝ → ℝ := fun u => -b₁ + 2 * b₁ / (r - l) * (u - l) with hℓ
  have hlr : l < r := hll.trans (h₁.trans hrr)
  set P : ℝ → ℝ := Knot.smoothStep r₁ r with hP
  set Q : ℝ → ℝ := fun u => 1 - Knot.smoothStep l l₁ u with hQ
  have hPc : ContDiff ℝ ∞ P := Knot.contDiff_smoothStep _ _
  have hQc : ContDiff ℝ ∞ Q := contDiff_const.sub (Knot.contDiff_smoothStep _ _)
  have hℓc : ContDiff ℝ ∞ ℓ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  set θ : ℝ → ℝ := fun u =>
    ℓ u + P u * (D₁ * f u - ℓ u) + Q u * (-D₀ * f u - ℓ u) with hθ
  have hθc : ContDiff ℝ ∞ θ := (hℓc.add (hPc.mul ((contDiff_const.mul hf).sub hℓc))).add
    (hQc.mul ((contDiff_const.mul hf).sub hℓc))
  have hθr : ∀ u, r ≤ u → θ u = D₁ * f u := fun u hu => by
    simp only [hθ, hP, hQ, Knot.smoothStep_of_ge hrr hu,
      Knot.smoothStep_of_ge hll (show l₁ ≤ u by linarith)]
    ring
  have hθl : ∀ u ≤ l, θ u = -D₀ * f u := fun u hu => by
    simp only [hθ, hP, hQ, Knot.smoothStep_of_le hll hu,
      Knot.smoothStep_of_le hrr (show u ≤ r₁ by linarith)]
    ring
  have hℓ' : 0 < 2 * b₁ / (r - l) := div_pos (by linarith) (sub_pos.2 hlr)
  have hℓI : ∀ u ∈ Icc l r, ℓ u ∈ Icc (-b₁) b₁ := by
    intro u hu
    have e : 2 * b₁ / (r - l) * (r - l) = 2 * b₁ := div_mul_cancel₀ _ (sub_pos.2 hlr).ne'
    constructor <;> simp only [hℓ] <;> nlinarith [hu.1, hu.2, mul_nonneg hℓ'.le (sub_nonneg.2 hu.1),
      mul_nonneg hℓ'.le (sub_nonneg.2 hu.2)]
  have hθ' : ∀ u, 0 < deriv θ u := by
    intro u
    have dP := (hPc.differentiable (by simp) u).hasDerivAt
    have dQ := (hQc.differentiable (by simp) u).hasDerivAt
    have dℓ : HasDerivAt ℓ (2 * b₁ / (r - l)) u := by
      simpa [hℓ] using ((((hasDerivAt_id u).sub_const l).const_mul (2 * b₁ / (r - l))).const_add
        (-b₁))
    have dθ : HasDerivAt θ _ u :=
      (dℓ.add (dP.mul (((hd u).hasDerivAt.const_mul D₁).sub dℓ))).add
        (dQ.mul (((hd u).hasDerivAt.const_mul (-D₀)).sub dℓ))
    rw [dθ.deriv]
    simp only [Pi.sub_apply]
    have hP01 : P u ∈ Icc (0 : ℝ) 1 :=
      ⟨Knot.smoothStep_nonneg _ _ _, Knot.smoothStep_le_one _ _ _⟩
    have hQ01 : Q u ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Knot.smoothStep_le_one _ _ _), sub_le_self _ (Knot.smoothStep_nonneg _ _ _)⟩
    have hP' : 0 ≤ deriv P u := (Knot.monotone_smoothStep hrr).deriv_nonneg
    have hQ' : deriv Q u ≤ 0 := Antitone.deriv_nonpos fun x y hxy =>
      sub_le_sub_left (Knot.monotone_smoothStep hll hxy) 1
    rcases le_or_gt u r₁ with hu | hu
    · have eP : P u = 0 := Knot.smoothStep_of_le hrr hu
      have eP' : deriv P u = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by
        rw [eP]; exact Knot.smoothStep_nonneg _ _ _)
      rcases le_or_gt l₁ u with hu' | hu'
      · have eQ : Q u = 0 := by simp [hQ, Knot.smoothStep_of_ge hll hu']
        have eQ' : deriv Q u = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by
          rw [eQ]; exact sub_nonneg.2 (Knot.smoothStep_le_one _ _ _))
        rw [eP, eP', eQ, eQ']; linarith
      · have hprod : 0 ≤ deriv Q u * (-D₀ * f u - ℓ u) := by
          rcases le_or_gt u l with h | h
          · have eQ : Q u = 1 := by simp [hQ, Knot.smoothStep_of_le hll h]
            have eQ' : deriv Q u = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => by
              rw [eQ]; exact sub_le_self _ (Knot.smoothStep_nonneg _ _ _))
            simp [eQ']
          · refine mul_nonneg_of_nonpos_of_nonpos hQ' ?_
            rw [neg_mul, hgl u hu'.le]
            linarith [(hℓI u ⟨h.le, by linarith⟩).1, hside u (Or.inl hu'.le)]
        rw [eP, eP']
        have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 hℓ') (mem_Ioi.2 (hgl' u hu'.le))
          (sub_nonneg.2 hQ01.2) hQ01.1 (by ring)
        simp only [smul_eq_mul, mem_Ioi] at this
        linear_combination this + hprod
    · have eQ : Q u = 0 := by simp [hQ, Knot.smoothStep_of_ge hll (show l₁ ≤ u by linarith)]
      have eQ' : deriv Q u = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by
        rw [eQ]; exact sub_nonneg.2 (Knot.smoothStep_le_one _ _ _))
      have hprod : 0 ≤ deriv P u * (D₁ * f u - ℓ u) := by
        rcases le_or_gt r u with h | h
        · have eP : P u = 1 := Knot.smoothStep_of_ge hrr h
          have eP' : deriv P u = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => by
            rw [eP]; exact Knot.smoothStep_le_one _ _ _)
          simp [eP']
        · refine mul_nonneg hP' ?_
          rw [hgr u hu.le]
          linarith [(hℓI u ⟨by linarith, h.le⟩).2, hside u (Or.inr hu.le)]
      rw [eQ, eQ']
      have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 hℓ') (mem_Ioi.2 (hgr' u hu.le))
        (sub_nonneg.2 hP01.2) hP01.1 (by ring)
      simp only [smul_eq_mul, mem_Ioi] at this
      linear_combination this + hprod
  have hsurj : Function.Surjective θ := by
    refine hθc.continuous.surjective ?_ ?_
    · refine (hprop.mono_left atTop_le_cocompact).congr' ?_
      filter_upwards [eventually_ge_atTop r] with u hu
      rw [hθr u hu, hgr u (by linarith)]
    · refine (tendsto_neg_atTop_atBot.comp (hprop.mono_left atBot_le_cocompact)).congr' ?_
      filter_upwards [eventually_le_atBot l] with u hu
      rw [Function.comp_apply, hθl u hu, neg_mul, hgl u (by linarith)]
  refine ⟨θ, l, r, hθc, hθ', hsurj, ?_, ?_, hin, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hθl l le_rfl, neg_mul, hgl l hll.le, hl]
  · rw [hθr r le_rfl, hgr r hrr.le, hr]
  · rw [hθr u hu, ← mul_assoc, hD₁, one_mul]
  · rw [hθl u hu, ← mul_assoc, mul_neg, hD₀, neg_one_mul, neg_neg]

end FoamCat.KirbyColour

end
