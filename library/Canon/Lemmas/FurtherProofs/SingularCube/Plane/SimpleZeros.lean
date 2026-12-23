/-
Functions on the plane with simple zeros.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.Jordan.SmoothDisc

/-!
# Functions on the plane with simple zeros

Two functions with the same simple zeros have the same signs or opposite signs.  If the signs are
the same, then the segment between them consists of functions with these simple zeros.

## Main definitions

* `FurtherProofs.SingularCube.HaveSameZeros`: functions with the same simple zeros.
* `FurtherProofs.SingularCube.passage`: a function on the product of the line with the plane,
  which goes from a first to a second and on to a third function.

## Main results

* `FurtherProofs.SingularCube.HaveSameZeros.nonneg_or_nonpos`: the signs.
* `FurtherProofs.SingularCube.HaveSameZeros.add_eq_zero_iff`, `add_fderiv_ne_zero`: the segment.
* `FurtherProofs.SingularCube.fderiv_passage_ne_zero`: the zeros of a passage are simple.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {f g : ℂ → ℝ}

/-- Two functions have the same simple zeros. -/
structure HaveSameZeros (f g : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  contDiff' : ContDiff ℝ ∞ g
  fderiv_ne_zero {z : ℂ} : f z = 0 → fderiv ℝ f z ≠ 0
  fderiv_ne_zero' {z : ℂ} : g z = 0 → fderiv ℝ g z ≠ 0
  eq_zero_iff (z : ℂ) : f z = 0 ↔ g z = 0

namespace HaveSameZeros

/-- Near each point the signs agree or are opposite. -/
private theorem eventually_nonneg_or_nonpos (h : HaveSameZeros f g) (p : ℂ) :
    (∀ᶠ z in 𝓝 p, 0 ≤ f z * g z) ∨ ∀ᶠ z in 𝓝 p, f z * g z ≤ 0 := by
  have hf := h.contDiff.continuous
  have hg := h.contDiff'.continuous
  by_cases hp : f p = 0
  swap
  · have hp' : f p * g p ≠ 0 := mul_ne_zero hp ((h.eq_zero_iff p).not.1 hp)
    exact hp'.lt_or_gt.symm.imp (fun h1 => ((hf.mul hg).continuousAt.eventually_const_lt h1).mono
      fun z hz => hz.le) fun h1 => ((hf.mul hg).continuousAt.eventually_lt_const h1).mono
      fun z hz => hz.le
  obtain ⟨e, hpe, -, hef, -, -⟩ := PlaneCurve.exists_chart isOpen_univ (mem_univ p)
    h.contDiff.contDiffOn (h.fderiv_ne_zero hp)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (e.open_target.eventually_mem (e.map_source hpe))
  have hN : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ e z ∈ Metric.ball (e p) r :=
    (e.open_source.eventually_mem hpe).and ((e.continuousAt hpe).eventually_mem
      (Metric.ball_mem_nhds _ hr))
  -- on each side the other function has one sign
  have hside (A : Set (ℝ × ℝ)) (hA : Convex ℝ A) (hA0 : ∀ q ∈ A, q.1 ≠ 0) :
      (∀ᶠ z in 𝓝 p, e z ∈ A → 0 < g z) ∨ ∀ᶠ z in 𝓝 p, e z ∈ A → g z < 0 := by
    have hS : IsPreconnected (e.symm '' (Metric.ball (e p) r ∩ A)) :=
      ((convex_ball _ _).inter hA).isPreconnected.image _
        (e.continuousOn_symm.mono fun q hq => hB q hq.1)
    have hmem {z : ℂ} (hz : z ∈ e.source ∧ e z ∈ Metric.ball (e p) r) (hzA : e z ∈ A) :
        z ∈ e.symm '' (Metric.ball (e p) r ∩ A) := ⟨e z, ⟨hz.2, hzA⟩, e.left_inv hz.1⟩
    refine (hS.subset_or_subset (isOpen_lt continuous_const hg) (isOpen_lt hg continuous_const)
      (disjoint_left.2 fun z (hz : 0 < g z) (hz' : g z < 0) => lt_asymm hz hz') ?_).imp
      (fun h1 => hN.mono fun z hz hzA => h1 (hmem hz hzA))
      fun h1 => hN.mono fun z hz hzA => h1 (hmem hz hzA)
    rintro _ ⟨q, hq, rfl⟩
    have h1 : f (e.symm q) ≠ 0 := by
      rw [← hef _ (e.map_target (hB q hq.1)), e.right_inv (hB q hq.1)]
      exact hA0 q hq.2
    exact (lt_or_gt_of_ne ((h.eq_zero_iff _).not.1 h1)).symm
  have hgp := (h.eq_zero_iff p).1 hp
  have hfz : ∀ᶠ z in 𝓝 p, (e z).1 = f z := hN.mono fun z hz => hef z hz.1
  rcases hside {q | 0 < q.1} (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
    (fun q (hq : 0 < q.1) => hq.ne') with h1 | h1 <;>
  rcases hside {q | q.1 < 0} (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
    (fun q (hq : q.1 < 0) => hq.ne) with h2 | h2
  · refine absurd (IsLocalMin.fderiv_eq_zero ?_) (h.fderiv_ne_zero' hgp)
    filter_upwards [h1, h2, hfz] with z h3 h4 h5
    rw [hgp]
    rcases lt_trichotomy (f z) 0 with h6 | h6 | h6
    · exact (h4 (h5.trans_lt h6)).le
    · exact ((h.eq_zero_iff z).1 h6).ge
    · exact (h3 (h6.trans_eq h5.symm)).le
  · left
    filter_upwards [h1, h2, hfz] with z h3 h4 h5
    rcases lt_trichotomy (f z) 0 with h6 | h6 | h6
    · exact (mul_pos_of_neg_of_neg h6 (h4 (h5.trans_lt h6))).le
    · rw [h6, zero_mul]
    · exact (mul_pos h6 (h3 (h6.trans_eq h5.symm))).le
  · right
    filter_upwards [h1, h2, hfz] with z h3 h4 h5
    rcases lt_trichotomy (f z) 0 with h6 | h6 | h6
    · exact (mul_neg_of_neg_of_pos h6 (h4 (h5.trans_lt h6))).le
    · rw [h6, zero_mul]
    · exact (mul_neg_of_pos_of_neg h6 (h3 (h6.trans_eq h5.symm))).le
  · refine absurd (IsLocalMax.fderiv_eq_zero ?_) (h.fderiv_ne_zero' hgp)
    filter_upwards [h1, h2, hfz] with z h3 h4 h5
    rw [hgp]
    rcases lt_trichotomy (f z) 0 with h6 | h6 | h6
    · exact (h4 (h5.trans_lt h6)).le
    · exact ((h.eq_zero_iff z).1 h6).le
    · exact (h3 (h6.trans_eq h5.symm)).le

/-- A function with simple zeros does not vanish near a point. -/
theorem frequently_ne_zero (h : HaveSameZeros f g) (p : ℂ) : ∃ᶠ z in 𝓝 p, f z ≠ 0 := fun h0 => by
  have h1 : f =ᶠ[𝓝 p] fun _ => 0 := h0.mono fun z hz => not_not.1 hz
  exact h.fderiv_ne_zero h1.self_of_nhds (h1.fderiv_eq.trans (fderiv_const_apply _))

/-- **Functions with the same simple zeros** have the same signs or opposite signs. -/
theorem nonneg_or_nonpos (h : HaveSameZeros f g) :
    (∀ z, 0 ≤ f z * g z) ∨ ∀ z, f z * g z ≤ 0 := by
  have hd : Disjoint {z | ∀ᶠ y in 𝓝 z, 0 ≤ f y * g y} {z | ∀ᶠ y in 𝓝 z, f y * g y ≤ 0} := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨y, hy, hy1, hy2⟩ := ((h.frequently_ne_zero z).and_eventually (hz.and hz')).exists
    exact mul_ne_zero hy ((h.eq_zero_iff y).not.1 hy) (le_antisymm hy2 hy1)
  exact (isPreconnected_univ.subset_or_subset isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds hd fun z _ => h.eventually_nonneg_or_nonpos z).imp
    (fun h1 z => (h1 (mem_univ z)).self_of_nhds) fun h1 z => (h1 (mem_univ z)).self_of_nhds

/-- Positive combinations of functions with the same signs have the same zeros. -/
theorem add_eq_zero_iff (h : HaveSameZeros f g) (h0 : ∀ z, 0 ≤ f z * g z) {c d : ℝ} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcd : 0 < c + d) (z : ℂ) : c * f z + d * g z = 0 ↔ f z = 0 := by
  refine ⟨fun h1 => by_contra fun hf => ?_, fun h1 => by
    rw [h1, (h.eq_zero_iff z).1 h1, mul_zero, mul_zero, add_zero]⟩
  have hg := (h.eq_zero_iff z).not.1 hf
  have h2 : c * (f z * f z) + d * (f z * g z) = 0 := by linear_combination f z * h1
  have h3 := (add_eq_zero_iff_of_nonneg (mul_nonneg hc (mul_self_nonneg _))
    (mul_nonneg hd (h0 z))).1 h2
  have hc0 := (mul_eq_zero.1 h3.1).resolve_right (mul_ne_zero hf hf)
  have hd0 := (mul_eq_zero.1 h3.2).resolve_right (mul_ne_zero hf hg)
  rw [hc0, hd0, add_zero] at hcd
  exact hcd.false

/-- Positive combinations of functions with the same signs have simple zeros. -/
theorem add_fderiv_ne_zero (h : HaveSameZeros f g) (h0 : ∀ z, 0 ≤ f z * g z) {c d : ℝ} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcd : 0 < c + d) {z : ℂ} (hz : f z = 0) :
    c • fderiv ℝ f z + d • fderiv ℝ g z ≠ 0 := by
  intro h1
  have hz' := (h.eq_zero_iff z).1 hz
  -- the other derivative is not negative where the first one is positive
  have hpos {w : ℂ} (hw : 0 < fderiv ℝ f z w) : 0 ≤ fderiv ℝ g z w := by
    have hf := ((h.contDiff.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt
      w).tendsto_slope_zero_right
    have hg := ((h.contDiff'.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt
      w).tendsto_slope_zero_right
    refine ge_of_tendsto hg ?_
    filter_upwards [hf.eventually (eventually_gt_nhds hw), self_mem_nhdsWithin] with t h2 ht
    rw [hz, sub_zero, smul_eq_mul] at h2
    rw [hz', sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 ht).le
      (nonneg_of_mul_nonneg_right (h0 _) ((mul_pos_iff_of_pos_left (inv_pos.2 ht)).1 h2))
  obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ f z w := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (h.fderiv_ne_zero hz)
    rcases (show fderiv ℝ f z w ≠ 0 from hw).lt_or_gt with h2 | h2
    · exact ⟨-w, by simpa using h2⟩
    · exact ⟨w, h2⟩
  have h2 : c * fderiv ℝ f z w + d * fderiv ℝ g z w = 0 := congrArg (· w) h1
  have h3 := (add_eq_zero_iff_of_nonneg (mul_nonneg hc hw.le) (mul_nonneg hd (hpos hw))).1 h2
  have hc0 := (mul_eq_zero.1 h3.1).resolve_right hw.ne'
  rw [hc0, zero_smul, zero_add] at h1
  rw [hc0, zero_add] at hcd
  exact h.fderiv_ne_zero' hz' ((smul_eq_zero.1 h1).resolve_left hcd.ne')

/-- If two pairs of functions agree far away, then they have the same signs together. -/
theorem nonneg_of_eventually {f' g' : ℂ → ℝ} (h : HaveSameZeros f g)
    (h' : HaveSameZeros f' g') (h0 : ∀ z, 0 ≤ f z * g z)
    (he : ∀ᶠ z in cocompact ℂ, f' z * g' z = f z * g z) (z : ℂ) : 0 ≤ f' z * g' z := by
  refine h'.nonneg_or_nonpos.resolve_right (fun h1 => ?_) z
  obtain ⟨K, hK, hK'⟩ := mem_cocompact.1 he
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  obtain ⟨y, hy, hyK⟩ := ((h.frequently_ne_zero w).and_eventually
    (hK.isClosed.isOpen_compl.eventually_mem hw)).exists
  exact mul_ne_zero hy ((h.eq_zero_iff y).not.1 hy) (le_antisymm ((hK' hyK).ge.trans (h1 y)) (h0 y))

end HaveSameZeros

/-- A function which goes from `f₁` to `f₂` and on to `f₃`. -/
def passage (f₁ f₂ f₃ : ℂ → ℝ) (c d d' : ℝ) (p : ℝ × ℂ) : ℝ :=
  f₁ p.2 + Real.smoothTransition (c * p.1 + d) * (f₂ p.2 - f₁ p.2) +
    Real.smoothTransition (c * p.1 + d') * (f₃ p.2 - f₂ p.2)

/-- The transition function stands still only at its ends. -/
theorem smoothTransition_eq_zero_or_one {t : ℝ} (h : deriv Real.smoothTransition t = 0) :
    Real.smoothTransition t = 0 ∨ Real.smoothTransition t = 1 := by
  rcases le_or_gt t 0 with h1 | h1
  · exact .inl (Real.smoothTransition.zero_of_nonpos h1)
  rcases le_or_gt 1 t with h2 | h2
  · exact .inr (Real.smoothTransition.one_of_one_le h2)
  · exact ((FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos h1 h2).ne' h).elim

/-- **Simple zeros** of a function which goes from `f₁` to `f₂` and on to `f₃`. -/
theorem fderiv_passage_ne_zero {f₁ f₂ f₃ : ℂ → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₃ : ContDiff ℝ ∞ f₃) {c d d' : ℝ} (hc : 0 < c) (hd : d' ≤ d) {t : ℝ} {z : ℂ}
    (hs₁ : f₁ z = 0 → fderiv ℝ f₁ z ≠ 0) (hs₂ : f₂ z = 0 → fderiv ℝ f₂ z ≠ 0)
    (hs₃ : f₃ z = 0 → fderiv ℝ f₃ z ≠ 0)
    (h₁₂ : f₁ z = 0 → f₂ z = 0 → fderiv ℝ f₁ z = fderiv ℝ f₂ z)
    (h₂₃ : f₂ z = 0 → f₃ z = 0 → fderiv ℝ f₂ z = fderiv ℝ f₃ z)
    (hs : 0 ≤ (f₂ z - f₁ z) * (f₃ z - f₂ z)) (hz : passage f₁ f₂ f₃ c d d' (t, z) = 0) :
    fderiv ℝ (passage f₁ f₂ f₃ c d d') (t, z) ≠ 0 := by
  intro h0
  set S := Real.smoothTransition with hS
  have hSd (u : ℝ) : HasDerivAt S (deriv S u) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hSm (u : ℝ) : 0 ≤ deriv S u := Real.smoothTransition.monotone.deriv_nonneg
  have hF : ContDiff ℝ ∞ (passage f₁ f₂ f₃ c d d') := by
    have h (e : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => S (c * p.1 + e) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact ((h₁.comp contDiff_snd).add ((h d).mul ((h₂.comp contDiff_snd).sub
      (h₁.comp contDiff_snd)))).add ((h d').mul ((h₃.comp contDiff_snd).sub
      (h₂.comp contDiff_snd)))
  have hF0 : HasFDerivAt (passage f₁ f₂ f₃ c d d') (0 : ℝ × ℂ →L[ℝ] ℝ) (t, z) :=
    h0 ▸ (hF.differentiable (by simp) (t, z)).hasFDerivAt
  have hd₁ := (h₁.differentiable (by simp) z).hasFDerivAt
  have hd₂ := (h₂.differentiable (by simp) z).hasFDerivAt
  have hd₃ := (h₃.differentiable (by simp) z).hasFDerivAt
  have hz' : fderiv ℝ f₁ z + S (c * t + d) • (fderiv ℝ f₂ z - fderiv ℝ f₁ z) +
      S (c * t + d') • (fderiv ℝ f₃ z - fderiv ℝ f₂ z) = 0 :=
    ((hd₁.add ((hd₂.sub hd₁).const_mul _)).add ((hd₃.sub hd₂).const_mul _)).unique
      (hF0.comp z (hasFDerivAt_prodMk_right t z))
  have hl (e : ℝ) : HasDerivAt (fun u => S (c * u + e)) (deriv S (c * t + e) * c) t := by
    have h1 : HasDerivAt (fun u => c * u + e) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const e
    exact (hSd _).comp t h1
  have ht' : deriv S (c * t + d) * c * (f₂ z - f₁ z) +
      deriv S (c * t + d') * c * (f₃ z - f₂ z) = 0 := by
    have h9 := hF0.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    exact ((((hl d).mul_const (f₂ z - f₁ z)).const_add (f₁ z)).add
      ((hl d').mul_const (f₃ z - f₂ z))).unique h9
  have h3 : deriv S (c * t + d) * (f₂ z - f₁ z) = 0 ∧
      deriv S (c * t + d') * (f₃ z - f₂ z) = 0 := by
    have h4 : deriv S (c * t + d) * (f₂ z - f₁ z) + deriv S (c * t + d') * (f₃ z - f₂ z) = 0 :=
      ((mul_eq_zero (a := c)).1 (by linear_combination ht')).resolve_left hc.ne'
    have h5 : 0 ≤ (deriv S (c * t + d) * (f₂ z - f₁ z)) *
        (deriv S (c * t + d') * (f₃ z - f₂ z)) := by
      rw [mul_mul_mul_comm]
      exact mul_nonneg (mul_nonneg (hSm _) (hSm _)) hs
    constructor <;> nlinarith
  have hle : S (c * t + d') ≤ S (c * t + d) := Real.smoothTransition.monotone (by linarith)
  have hle0 := Real.smoothTransition.nonneg (c * t + d')
  have hle1 := Real.smoothTransition.le_one (c * t + d)
  simp only [passage, ← hS] at hz
  have h4 : (S (c * t + d) = 0 ∨ S (c * t + d) = 1) ∨ f₂ z - f₁ z = 0 :=
    (mul_eq_zero.1 h3.1).imp_left smoothTransition_eq_zero_or_one
  have h5 : (S (c * t + d') = 0 ∨ S (c * t + d') = 1) ∨ f₃ z - f₂ z = 0 :=
    (mul_eq_zero.1 h3.2).imp_left smoothTransition_eq_zero_or_one
  have hf₁ (h6 : f₁ z = 0) (h7 : f₂ z - f₁ z = 0) : f₂ z = 0 ∧ fderiv ℝ f₂ z = fderiv ℝ f₁ z := by
    have h8 : f₂ z = 0 := by linarith
    exact ⟨h8, (h₁₂ h6 h8).symm⟩
  have hf₂ (h6 : f₂ z = 0) (h7 : f₃ z - f₂ z = 0) : f₃ z = 0 ∧ fderiv ℝ f₃ z = fderiv ℝ f₂ z := by
    have h8 : f₃ z = 0 := by linarith
    exact ⟨h8, (h₂₃ h6 h8).symm⟩
  rcases h4 with (hA | hA) | hA
  · have hB : S (c * t + d') = 0 := le_antisymm (hA ▸ hle) hle0
    exact hs₁ (by simpa [hA, hB] using hz) (by simpa [hA, hB] using hz')
  · rcases h5 with (hB | hB) | hB
    · exact hs₂ (by simpa [hA, hB] using hz) (by simpa [hA, hB] using hz')
    · exact hs₃ (by simpa [hA, hB] using hz) (by simpa [hA, hB] using hz')
    · have h6 : f₂ z = 0 := by simpa [hA, hB] using hz
      exact hs₂ h6 (by simpa [hA, (hf₂ h6 hB).2] using hz')
  · rcases h5 with (hB | hB) | hB
    · have h6 : f₁ z = 0 := by simpa [hA, hB] using hz
      exact hs₁ h6 (by simpa [hB, (hf₁ h6 hA).2] using hz')
    · have hA' : S (c * t + d) = 1 := le_antisymm hle1 (hB ▸ hle)
      exact hs₃ (by simpa [hA', hB] using hz) (by simpa [hA', hB] using hz')
    · have h6 : f₁ z = 0 := by simpa [hA, hB] using hz
      have h7 := hf₁ h6 hA
      exact hs₁ h6 (by simpa [h7.2, (hf₂ h7.1 hB).2] using hz')

end FurtherProofs.SingularCube
