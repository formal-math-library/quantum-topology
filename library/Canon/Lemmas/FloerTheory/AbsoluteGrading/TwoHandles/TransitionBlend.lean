/-
A change of coordinates along a line that is a given one near the lattice points.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.CrossNeighbourhood
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Blending a change of coordinates along a line

A germ at the origin of a diffeomorphism of the plane that carries the second axis to the first is,
after a strong contraction of that axis, continued to a change of coordinates along the whole first
axis that commutes with whole turns.  The blend is monotone on the axis as the contracted germ
moves its points less far than the identity, on either side of the origin.

## Main results

* `FloerTheory.AbsoluteGrading.exists_transitionBlend`: the blend.
-/

open scoped ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The cutoff that is one up to distance `1` and zero from distance `2`. -/
def blendCutoff (v : ℝ) : ℝ :=
  Real.smoothTransition (2 - v) * Real.smoothTransition (2 + v)

/-- It is smooth. -/
theorem contDiff_blendCutoff : ContDiff ℝ ∞ blendCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- It is one in the middle. -/
theorem blendCutoff_eq_one {v : ℝ} (h : |v| ≤ 1) : blendCutoff v = 1 := by
  rw [abs_le] at h
  simp [blendCutoff, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - v by linarith),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 + v by linarith)]

/-- It is zero outside. -/
theorem blendCutoff_eq_zero {v : ℝ} (h : 2 ≤ |v|) : blendCutoff v = 0 := by
  rcases le_abs.1 h with h | h
  · simp [blendCutoff, Real.smoothTransition.zero_of_nonpos (show 2 - v ≤ 0 by linarith)]
  · simp [blendCutoff, Real.smoothTransition.zero_of_nonpos (show 2 + v ≤ 0 by linarith)]

/-- It lies between zero and one. -/
theorem blendCutoff_mem (v : ℝ) : blendCutoff v ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- It falls away from the origin. -/
theorem mul_deriv_blendCutoff_nonpos (v : ℝ) : v * deriv blendCutoff v ≤ 0 := by
  have hmono := fun x => (Real.smoothTransition.monotone).deriv_nonneg (x := x)
  have hd := fun x => ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt
  have h : HasDerivAt blendCutoff
      (deriv Real.smoothTransition (2 - v) * (-1) * Real.smoothTransition (2 + v) +
        Real.smoothTransition (2 - v) * (deriv Real.smoothTransition (2 + v) * 1)) v :=
    ((hd (2 - v)).comp v ((hasDerivAt_id v).const_sub 2)).mul
      ((hd (2 + v)).comp v ((hasDerivAt_id v).const_add 2))
  have hflat : ∀ x : ℝ, 1 < x → deriv Real.smoothTransition x = 0 := fun x hx => by
    rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_, deriv_const]
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv]
  have := Real.smoothTransition.nonneg (2 + v)
  have := Real.smoothTransition.nonneg (2 - v)
  rcases le_total 0 v with hv | hv
  · rw [hflat (2 + v) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hv (hmono (2 - v))) (Real.smoothTransition.nonneg (2 + v))]
  · rw [hflat (2 - v) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hv) (hmono (2 + v)))
      (Real.smoothTransition.nonneg (2 - v))]

/-- A bump in the height that is one up to `ρ / 2` and zero from `ρ`. -/
def heightBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℝ) :=
  ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩

/-- **The blend.**  A germ at the origin of a diffeomorphism that carries the second axis to the
first, precomposed with a contraction of that axis, extends to a map that commutes with whole
turns up to sign, keeps the first axis, is bijective on it and has bijective derivative there. -/
theorem exists_transitionBlend {Φ : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (h0O : (0 : ℝ × ℝ) ∈ O) (hΦ : ContDiffOn ℝ ∞ Φ O) (hΦ0 : Φ 0 = 0)
    (haxis : ∀ u, ((0 : ℝ), u) ∈ O → (Φ (0, u)).2 = 0)
    (hinj : Injective (fderiv ℝ Φ 0)) :
    ∃ (T : ℝ × ℝ → ℝ × ℝ) (l ρ : ℝ) (τ : ℤ), 0 < l ∧ l < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ ContDiff ℝ ∞ T ∧
      (τ = 1 ∨ τ = -1) ∧
      (∀ u r (m : ℤ), T (u + m * (2 * π), r) = T (u, r) + ((τ * m : ℤ) * (2 * π), 0)) ∧
      (∀ u, (T (u, 0)).2 = 0) ∧ Bijective (fun u => (T (u, 0)).1) ∧
      (∀ u, Bijective (fderiv ℝ T (u, 0))) ∧
      ∀ u r, |centred u| < 1 → |r| < ρ → (r, l * centred u) ∈ O ∧
        ∃ m : ℤ, T (u, r) = Φ (r, l * centred u) + ((m : ℝ) * (2 * π), 0) := by
  set L := fderiv ℝ Φ 0 with hL
  have hd : ∀ p ∈ O, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp =>
    ((hΦ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hcd : ContinuousOn (fderiv ℝ Φ) O := hΦ.continuousOn_fderiv_of_isOpen hO (by simp)
  have hline : ∀ u, ((0 : ℝ), u) ∈ O → ∀ᶠ w in 𝓝 u, ((0 : ℝ), w) ∈ O := fun u hu =>
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds (hO.mem_nhds hu)
  have hL2 : (L (0, 1)).2 = 0 := by
    have h : HasDerivAt (fun u => Φ (0, u)) (L (0, 1)) 0 :=
      (hd 0 h0O).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))) rfl
    have h2 : HasDerivAt (fun u => (Φ (0, u)).2) (L (0, 1)).2 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => q.2) (0 : ℝ) hasFDerivAt_snd h
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hline 0 h0O] with u hu using haxis u hu
  set a := (L (0, 1)).1
  set β := (L (1, 0)).2
  have ha : a ≠ 0 := fun h => by
    have := hinj (a₁ := (0, 1)) (a₂ := 0) (by rw [map_zero]; exact Prod.ext h hL2)
    simp at this
  have hβ : β ≠ 0 := fun h => by
    have := hinj (a₁ := (1, 0)) (a₂ := ((L (1, 0)).1 / a) • ((0 : ℝ), (1 : ℝ))) (by
      rw [map_smul]
      exact Prod.ext (by simp [a, div_mul_cancel₀ _ ha]) (by simp [hL2]; exact h))
    simp at this
  obtain ⟨σa, τ, hτ, hσaτ, hσa⟩ : ∃ (σa : ℝ) (τ : ℤ), (τ = 1 ∨ τ = -1) ∧ σa = τ ∧ 0 < σa * a := by
    rcases ha.lt_or_gt with h | h
    · exact ⟨-1, -1, Or.inr rfl, by simp, by linarith⟩
    · exact ⟨1, 1, Or.inl rfl, by simp, by linarith⟩
  have hσa2 : σa * σa = 1 := by rcases hτ with rfl | rfl <;> simp [hσaτ]
  obtain ⟨σb, hσb2, hσb⟩ : ∃ σb : ℝ, σb * σb = 1 ∧ 0 < σb * β := by
    rcases hβ.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  -- where the derivatives along the axes keep their signs
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ O ∧ 0 < σa * (fderiv ℝ Φ p (0, 1)).1 ∧
      σa * (fderiv ℝ Φ p (0, 1)).1 < 2 * (σa * a) ∧ 0 < σb * (fderiv ℝ Φ p (1, 0)).2 := by
    have hc : ∀ v : ℝ × ℝ, ContinuousAt (fun p => fderiv ℝ Φ p v) 0 := fun v =>
      ((hcd.continuousAt (hO.mem_nhds h0O)).clm_apply continuousAt_const)
    have e1 : ContinuousAt (fun p => σa * (fderiv ℝ Φ p (0, 1)).1) 0 :=
      continuousAt_const.mul (continuous_fst.continuousAt.comp (hc (0, 1)))
    have e2 : ContinuousAt (fun p => σb * (fderiv ℝ Φ p (1, 0)).2) 0 :=
      continuousAt_const.mul (continuous_snd.continuousAt.comp (hc (1, 0)))
    exact (hO.eventually_mem h0O).and <| (continuousAt_const.eventually_lt e1 hσa).and <|
      (e1.eventually_lt continuousAt_const (show σa * a < 2 * (σa * a) by linarith)).and <|
        continuousAt_const.eventually_lt e2 hσb
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set l := min (δ / 4) (min (1 / 2) (1 / (2 * (σa * a))))
  have hl : 0 < l := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hl1 : l < 1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hla : l * (2 * (σa * a)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  set ρ := min (δ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hsmall : ∀ r v : ℝ, |r| ≤ ρ → |v| ≤ 2 → dist (r, l * v) 0 < δ := fun r v hr hv => by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hl, max_lt_iff]
    exact ⟨hr.trans_lt ((min_le_left _ _).trans_lt (by linarith)),
      by nlinarith [min_le_left (δ / 4) (min (1 / 2) (1 / (2 * (σa * a)))), abs_nonneg v]⟩
  set ψ := heightBump ρ hρ
  set Q : ℝ × ℝ → ℝ × ℝ := fun p =>
    (blendCutoff p.1 * ψ p.2) • (Φ (p.2, l * p.1) - (σa * p.1, σb * p.2))
  have hQ0 : ∀ p : ℝ × ℝ, 2 ≤ |p.1| ∨ ρ ≤ |p.2| → Q p = 0 := by
    rintro p (h | h)
    · simp [Q, blendCutoff_eq_zero h]
    · have : ψ p.2 = 0 :=
        ψ.zero_of_le_dist (by simpa [ψ, heightBump, Real.dist_eq] using h)
      simp [Q, this]
  have hQ : ContDiff ℝ ∞ Q := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h : |p.1| ≤ 2 ∧ |p.2| ≤ ρ
    · exact (((contDiff_blendCutoff.comp contDiff_fst).mul
        (ψ.contDiff.comp contDiff_snd)).contDiffAt).smul
        (((hΦ.contDiffAt (hO.mem_nhds (hball (hsmall _ _ h.2 h.1)).1)).comp p
          (contDiff_snd.prodMk (contDiff_const.mul contDiff_fst)).contDiffAt).sub
          ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds h] with q hq
          using hQ0 q (Or.inl (le_of_lt hq))
      · filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds h] with q hq
          using hQ0 q (Or.inr (le_of_lt hq))
  set T : ℝ × ℝ → ℝ × ℝ := fun p => (σa * p.1, σb * p.2) + Q (centred p.1, p.2)
  have hπ := Real.pi_gt_three
  have hT : ContDiff ℝ ∞ T :=
    ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).add
      (contDiff_comp_centred hQ fun p hp => hQ0 p (Or.inl (by linarith)))
  have hturns : ∀ u r (m : ℤ),
      T (u + m * (2 * π), r) = T (u, r) + ((τ * m : ℤ) * (2 * π), 0) := fun u r m => by
    simp only [T, centred_add_turns, hσaτ]
    ext <;> simp
    ring
  have hψ0 : ψ 0 = 1 := ψ.one_of_mem_closedBall (by simp [ψ, heightBump]; positivity)
  have hQaxis : ∀ v, (Q (v, 0)).2 = 0 := fun v => by
    by_cases hv : |v| ≤ 2
    · simp [Q, haxis _ (hball (hsmall 0 v (by simpa using hρ.le) hv)).1]
    · simp [hQ0 (v, 0) (Or.inl (not_le.1 hv).le)]
  -- the derivative at a point of the axis
  have key : ∀ v, 0 < σa * (deriv (fun w => (σa * w + (Q (w, 0)).1)) v) ∧
      0 < σb * deriv (fun r => σb * r + (Q (v, r)).2) 0 := by
    intro v
    have hd1 : DifferentiableAt ℝ (fun w => Q (w, (0 : ℝ))) v :=
      (hQ.differentiable (by simp)).differentiableAt.comp v (by fun_prop)
    by_cases hv : |v| ≤ 2
    · have hmem := fun w (hw : |w| ≤ 2) => hball (hsmall 0 w (by simpa using hρ.le) hw)
      obtain ⟨hvO, hpos, hlt, hposb⟩ := hmem v hv
      set φ := fun w => (Φ (0, l * w)).1
      have hφ : ∀ w, |w| ≤ 2 →
          HasDerivAt φ (l * (fderiv ℝ Φ (0, l * w) (0, 1)).1) w := fun w hw => by
        have h : HasDerivAt (fun w => Φ (0, l * w)) (fderiv ℝ Φ (0, l * w) (0, l * 1)) w :=
          (hd _ (hmem w hw).1).comp_hasDerivAt_of_eq w
            ((hasDerivAt_const w (0 : ℝ)).prodMk ((hasDerivAt_id w).const_mul l)) rfl
        have h' := (hasFDerivAt_fst (p := Φ (0, l * w))).comp_hasDerivAt w h
        refine h'.congr_deriv ?_
        rw [show ((0 : ℝ), l * 1) = l • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
        simp
      -- the contracted germ moves less far than the identity
      have hfall : ∀ w, |w| ≤ 2 → w * (σa * φ w - w) ≤ 0 := by
        have hanti : AntitoneOn (fun w => σa * φ w - w) (Icc (-2) 2) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
            (fun w hw => (((hφ w (abs_le.2 hw)).const_mul σa).sub (hasDerivAt_id' w)).continuousAt
              |>.continuousWithinAt)
            (fun w hw => (((hφ w (abs_le.2 (interior_subset (s := Icc (-2 : ℝ) 2) hw))).const_mul σa).sub
              (hasDerivAt_id' w)).hasDerivWithinAt) fun w hw => ?_
          obtain ⟨-, h1, h2, -⟩ := hmem w (abs_le.2 (interior_subset (s := Icc (-2 : ℝ) 2) hw))
          nlinarith [mul_lt_mul_of_pos_left h2 hl]
        intro w hw
        have h00 : σa * φ 0 - 0 = 0 := by
          simp [φ, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hΦ0]
        rcases le_total 0 w with h | h
        · have := hanti ⟨by norm_num, by norm_num⟩ (abs_le.1 hw) h
          simp only [h00] at this
          exact mul_nonpos_of_nonneg_of_nonpos h this
        · have := hanti (abs_le.1 hw) ⟨by norm_num, by norm_num⟩ h
          simp only [h00] at this
          exact mul_nonpos_of_nonpos_of_nonneg h this
      have hprod : 0 ≤ deriv blendCutoff v * (σa * φ v - v) := by
        rcases eq_or_ne v 0 with rfl | hv0
        · simp [φ, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hΦ0]
        · have h1 := mul_nonneg_of_nonpos_of_nonpos (mul_deriv_blendCutoff_nonpos v) (hfall v hv)
          have h2 : 0 < v * v := mul_self_pos.2 hv0
          nlinarith
      have hχ := blendCutoff_mem v
      refine ⟨?_, ?_⟩
      · have hQ1 : HasDerivAt (fun w => σa * w + (Q (w, 0)).1)
            (σa * 1 + (deriv blendCutoff v * (φ v - σa * v) +
              blendCutoff v * (l * (fderiv ℝ Φ (0, l * v) (0, 1)).1 - σa * 1))) v := by
          have := (((contDiff_blendCutoff.differentiable (by simp)) v).hasDerivAt.mul
            ((hφ v hv).sub ((hasDerivAt_id v).const_mul σa)))
          exact (((hasDerivAt_id v).const_mul σa).add this).congr_of_eventuallyEq
            (Eventually.of_forall fun w => by simp [Q, φ, hψ0])
        rw [hQ1.deriv]
        have e : σa * (σa * 1 + (deriv blendCutoff v * (φ v - σa * v) +
            blendCutoff v * (l * (fderiv ℝ Φ (0, l * v) (0, 1)).1 - σa * 1))) =
            (1 - blendCutoff v) + deriv blendCutoff v * (σa * φ v - v) +
              blendCutoff v * (l * (σa * (fderiv ℝ Φ (0, l * v) (0, 1)).1)) := by
          linear_combination (1 - blendCutoff v - deriv blendCutoff v * v) * hσa2
        rw [e]
        rcases hχ.2.lt_or_eq with h | h
        · nlinarith [mul_nonneg hχ.1 (mul_pos hl hpos).le]
        · nlinarith [mul_pos hl hpos]
      · have hψd : HasDerivAt ψ (deriv ψ 0) 0 :=
          ((ψ.contDiff (n := ⊤)).differentiable (by simp) 0).hasDerivAt
        have hp2 : HasDerivAt (fun r => (Φ (r, l * v)).2) (fderiv ℝ Φ (0, l * v) (1, 0)).2 0 :=
          HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => q.2) (0 : ℝ) hasFDerivAt_snd
            ((hd _ hvO).comp_hasDerivAt_of_eq (0 : ℝ)
              (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (l * v))) rfl)
        have hQ2 : HasDerivAt (fun r => σb * r + (Q (v, r)).2)
            (σb * 1 + (blendCutoff v * deriv ψ 0 * ((Φ (0, l * v)).2 - σb * 0) +
              blendCutoff v * ψ 0 * ((fderiv ℝ Φ (0, l * v) (1, 0)).2 - σb * 1))) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_mul σb).add
            ((hψd.const_mul (blendCutoff v)).mul
              (hp2.sub ((hasDerivAt_id (0 : ℝ)).const_mul σb)))).congr_of_eventuallyEq
            (Eventually.of_forall fun r => by simp [Q])
        rw [hQ2.deriv, hψ0, haxis _ hvO]
        have e : σb * (σb * 1 + (blendCutoff v * deriv ψ 0 * (0 - σb * 0) +
            blendCutoff v * 1 * ((fderiv ℝ Φ (0, l * v) (1, 0)).2 - σb * 1))) =
            (1 - blendCutoff v) + blendCutoff v * (σb * (fderiv ℝ Φ (0, l * v) (1, 0)).2) := by
          linear_combination (1 - blendCutoff v) * hσb2
        rw [e]
        rcases hχ.2.lt_or_eq with h | h
        · nlinarith [mul_nonneg hχ.1 hposb.le]
        · rw [h]; linarith
    · have hev : ∀ᶠ w in 𝓝 v, ∀ r, Q (w, r) = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hv)]
          with w hw r using hQ0 _ (Or.inl (le_of_lt hw))
      refine ⟨?_, ?_⟩
      · rw [EventuallyEq.deriv_eq (f := fun w => σa * w) (hev.mono fun w hw => by simp [hw 0])]
        simp [hσa2]
      · rw [show (fun r => σb * r + (Q (v, r)).2) = fun r => σb * r from
          funext fun r => by simp [hev.self_of_nhds r]]
        simp [hσb2]
  -- the derivative at every point of the axis
  have hTderiv : ∀ u, 0 < σa * deriv (fun w => (T (w, 0)).1) u ∧
      0 < σb * deriv (fun r => (T (u, r)).2) 0 := by
    intro u
    refine ⟨?_, ?_⟩
    · by_cases h : centred u = -π
      · rw [EventuallyEq.deriv_eq (f := fun w => σa * w)
          ((eventually_le_abs_centred h).mono fun w hw => by
            simp [T, hQ0 (centred w, 0) (Or.inl (by linarith))])]
        simp [hσa2]
      · obtain ⟨m, hm⟩ := eventually_centred_eq h
        rw [EventuallyEq.deriv_eq (f := fun w => (fun x => σa * x + (Q (x, 0)).1)
            (w - m * (2 * π)) + σa * (m * (2 * π)))
          (hm.mono fun w hw => by simp [T, hw]; ring), deriv_add_const,
          deriv_comp_sub_const (f := fun x => σa * x + (Q (x, 0)).1)]
        exact (key _).1
    · exact (key (centred u)).2
  refine ⟨T, l, ρ / 2, τ, hl, hl1, half_pos hρ,
    by linarith [min_le_right (δ / 2) (1 / 2)], hT, hτ, hturns, fun u => ?_, ?_, fun u => ?_,
    fun u r hu hr => ?_⟩
  · simp [T, hQaxis]
  · set f := fun u => σa * (T (u, 0)).1
    have hfd : ∀ u, HasDerivAt f (σa * deriv (fun w => (T (w, 0)).1) u) u := fun u =>
      ((contDiff_fst.comp (hT.comp (contDiff_id.prodMk contDiff_const))).differentiable
        (by simp) u).hasDerivAt.const_mul σa
    have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hfd fun u => (hTderiv u).1
    have hfc : Continuous f := (continuous_iff_continuousAt.2 fun u => (hfd u).continuousAt)
    have hper : ∀ u (m : ℤ), f (u + m * (2 * π)) = f u + m * (2 * π) := fun u m => by
      simp only [f, hturns, Prod.fst_add, hσaτ]
      push_cast
      have : (τ : ℝ) * τ = 1 := by rw [← hσaτ, hσa2]
      linear_combination (m * (2 * π)) * this
    have hsurj : Surjective f := fun y => by
      set m := ⌊(y - f 0) / (2 * π)⌋
      have h1 := Int.floor_le ((y - f 0) / (2 * π))
      have h2 := Int.lt_floor_add_one ((y - f 0) / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      refine mem_range.1 (intermediate_value_univ (0 + m * (2 * π)) (0 + (m + 1 : ℤ) * (2 * π))
        hfc ⟨?_, ?_⟩)
      · rw [hper]; linarith
      · rw [hper]; push_cast; linarith
    refine ⟨fun x y h => hmono.injective (congrArg (σa * ·) h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj (σa * y)
    refine ⟨x, mul_left_cancel₀ (fun h => by simp [h] at hσa2) hx⟩
  · have hTd : HasFDerivAt T (fderiv ℝ T (u, 0)) (u, 0) :=
      (hT.differentiable (by simp) (u, 0)).hasFDerivAt
    set M := fderiv ℝ T (u, 0)
    have h10 : M (1, 0) = (deriv (fun w => (T (w, 0)).1) u, 0) := by
      have h : HasDerivAt (fun w => T (w, 0)) (M (1, 0)) u :=
        hTd.comp_hasDerivAt_of_eq u (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u (0 : ℝ))) rfl
      exact Prod.ext ((hasFDerivAt_fst (p := T (u, 0))).comp_hasDerivAt u h).deriv.symm
        (((hasFDerivAt_snd (p := T (u, 0))).comp_hasDerivAt u h).unique
          ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun w => by simp [T, hQaxis])))
    have h01 : (M (0, 1)).2 = deriv (fun r => (T (u, r)).2) 0 := by
      have h : HasDerivAt (fun r => T (u, r)) (M (0, 1)) 0 :=
        hTd.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ))) rfl
      exact ((hasFDerivAt_snd (p := T (u, 0))).comp_hasDerivAt (0 : ℝ) h).deriv.symm
    obtain ⟨hp1, hp2⟩ := hTderiv u
    have hMi : Injective M := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨x, y⟩ hxy => ?_
      rw [show ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) by simp, map_add, map_smul, map_smul,
        h10] at hxy
      obtain rfl : y = 0 := by
        have h := congrArg Prod.snd hxy
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, Prod.snd_zero,
          h01, mul_eq_zero] at h
        exact h.resolve_right fun e => by simp [e] at hp2
      have h := congrArg Prod.fst hxy
      simp only [zero_smul, add_zero, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero] at h
      obtain rfl := h.resolve_right fun e => by simp [e] at hp1
      rfl
    exact ⟨hMi, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hMi⟩
  · have hr' : |r| ≤ ρ := by linarith
    refine ⟨(hball (hsmall r _ hr' (by linarith))).1, ?_⟩
    obtain ⟨m, hm⟩ := exists_centred_add u
    refine ⟨τ * m, ?_⟩
    have hψr : ψ r = 1 := ψ.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, ψ, heightBump]
      exact hr.le)
    conv_lhs => rw [hm]
    rw [hturns]
    simp [T, Q, centred_of_mem (centred_mem u), blendCutoff_eq_one hu.le, hψr]

end FloerTheory.AbsoluteGrading
