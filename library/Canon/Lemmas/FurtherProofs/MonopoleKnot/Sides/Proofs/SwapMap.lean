/-
The map that is constant on a side is smooth and regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapBand
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Maps made constant on a side: regularity

The map that is turned to `-1` in a band next to a side is smooth, and regular over `1`, as the
cutoff of the band rises fast.

## Main results

* `MonopoleKnot.Sides.IsSwapBand.isCircleMap`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon.Sutured (rateAlong turnRate)
open Complex (exp I)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {E : N → ℂ}

namespace IsSwapBand

variable {X κ : N → ℝ} {ρ : ℝ → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N} {V : (x : N) → TangentSpace (𝓡 3) x}

/-- Outside the side the new map is given by one formula, with a constant sign in the band. -/
theorem exists_eventually_eq (B : IsSwapBand h X E ρ δ η M Φ V) (hh : Continuous h)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) {x : N} (hx : h x ≤ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ y in 𝓝 x,
      swapped h X E ρ κ y = -E y * exp ((ρ (h y) * (π * s - X y) : ℝ) * I) := by
  rcases lt_or_ge (h x) (-δ) with h1 | h1
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hh.continuousAt.eventually_lt_const h1] with y hy
    rw [swapped, if_pos (hy.le.trans (neg_nonpos.2 B.pos.le)), B.eq_zero _ hy.le, zero_mul,
        zero_mul]
  · obtain ⟨s, hs, h2⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ y in 𝓝 x, κ y = s := by
      rcases hκ x (abs_le.2 ⟨h1, by linarith [B.pos]⟩) with h2 | h2
      exacts [⟨1, Or.inl rfl, h2⟩, ⟨-1, Or.inr rfl, h2⟩]
    refine ⟨s, hs, ?_⟩
    rcases hx.lt_or_eq with hx | hx
    · filter_upwards [h2, hh.continuousAt.eventually_lt_const hx] with y hy hy'
      rw [swapped, if_pos hy'.le, hy]
    · filter_upwards [h2, hh.continuousAt.eventually_const_lt (show -δ < h x from
        neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos hx.ge B.pos))]
        with y hy hy'
      rw [swapped]
      split_ifs with h3
      · rw [hy]
      · rw [B.eq_one _ (not_le.1 h3).le, (B.apply_eq y hy'.le).2, neg_neg, ← Complex.exp_add,
          ← add_mul, ← Complex.ofReal_add, one_mul, add_sub_cancel]
        rcases hs with rfl | rfl <;> simp [Complex.exp_neg]

/-- The rate of the exponent. -/
private theorem rateAlong_exponent (B : IsSwapBand h X E ρ δ η M Φ V)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (s : ℝ) (v : N → EuclideanSpace ℝ (Fin 3)) (x : N) :
    rateAlong v (fun y => ρ (h y) * (π * s - X y)) x =
      deriv ρ (h x) * rateAlong v h x * (π * s - X x) - ρ (h x) * rateAlong v X x := by
  have hd := hh.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have hX := B.contMDiff_angle.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have hρ := (B.contDiff.differentiable (by simp)).differentiableAt (x := h x)
  rw [Canon.Sutured.rateAlong_mul v (u := fun y => ρ (h y)) (v := fun y => π * s - X y)
    (hρ.mdifferentiableAt.comp x hd) (mdifferentiableAt_const.sub hX),
    Canon.Sutured.rateAlong_real_comp v hρ hd, Canon.Sutured.rateAlong_real_comp v (u := X)
      (f := fun t => π * s - t) (by fun_prop) hX]
  simp
  ring

/-- **The new map** is a smooth map to the circle and regular over `1`. -/
theorem isCircleMap (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) :
    IsCircleMap (swapped h X E ρ κ) ∧
      ∀ x, swapped h X E ρ κ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (swapped h X E ρ κ) x ≠ 0 := by
  have hh := H.isCompactSide.contMDiff
  have hloc := fun x => B.exists_eventually_eq hh.continuous hκ (x := x)
  have hexp : ∀ s : ℝ, IsCircleMap fun y => exp ((ρ (h y) * (π * s - X y) : ℝ) * I) := fun s =>
    .exp ((B.contDiff.contMDiff.comp hh).mul (contMDiff_const.sub B.contMDiff_angle))
  have hE : IsCircleMap fun y => -E y := ⟨H.contMDiff.neg, fun y => by rw [norm_neg, H.norm_eq_one]⟩
  have hG : ∀ s : ℝ, IsCircleMap fun y => -E y * exp ((ρ (h y) * (π * s - X y) : ℝ) * I) :=
    fun s => hE.mul (hexp s)
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x hx hd => ?_⟩
  · rcases le_or_gt (h x) 0 with h1 | h1
    · obtain ⟨s, -, h2⟩ := hloc x h1
      exact ((hG s).contMDiff x).congr_of_eventuallyEq h2
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hh.continuous.continuousAt.eventually_const_lt h1] with y hy
      exact if_neg hy.not_ge
  · rcases le_or_gt (h x) 0 with h1 | h1
    · obtain ⟨s, -, h2⟩ := hloc x h1
      rw [h2.self_of_nhds]
      exact (hG s).norm_eq_one x
    · rw [swapped, if_neg h1.not_ge, norm_neg, norm_one]
  · have h1 : h x ≤ 0 := by
      by_contra h1
      rw [swapped, if_neg h1] at hx
      norm_num at hx
    obtain ⟨s, hs, h2⟩ := hloc x h1
    have hrate : ∀ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) E x +
        rateAlong (fun _ => v) (fun y => ρ (h y) * (π * s - X y)) x = 0 := fun v => by
      have h3 : turnRate (fun _ => v) (swapped h X E ρ κ) x = 0 := by
        have h4 : complexRate (fun _ => v) (swapped h X E ρ κ) x = 0 := by
          rw [complexRate, hd]
          rfl
        rw [turnRate_eq_im (((hG s).contMDiff x).congr_of_eventuallyEq h2 |>.mdifferentiableAt
          (by simp)), h4, mul_zero, Complex.zero_im]
      rwa [turnRate_congr h2, turnRate_mul (hE.contMDiff.mdifferentiableAt (by simp))
        ((hexp s).contMDiff.mdifferentiableAt (by simp)) (hE.norm_eq_one x)
        ((hexp s).norm_eq_one x), turnRate_neg, turnRate_exp (u := fun y => ρ (h y) * (π * s - X y))
          (((B.contDiff.contMDiff.comp hh).mul
            (contMDiff_const.sub B.contMDiff_angle)).mdifferentiableAt (by simp))] at h3
    simp only [B.rateAlong_exponent hh] at hrate
    rcases (B.mem_Icc (h x)).1.eq_or_lt with h3 | h3
    · have h4 : deriv ρ (h x) = 0 := IsLocalMin.deriv_eq_zero
        (.of_forall fun t => h3 ▸ (B.mem_Icc t).1)
      obtain ⟨v, hv, -⟩ := H.exists_turn x h1
      have := hrate v
      rw [h4, ← h3] at this
      linarith
    · have h4 : -δ < h x := not_le.1 fun h4 => h3.ne' (B.eq_zero _ h4)
      have h5 : |h x| ≤ δ := abs_le.2 ⟨h4.le, h1.trans B.pos.le⟩
      obtain ⟨hX, hEx⟩ := B.apply_eq x h4.le
      obtain ⟨v, hv, hvM, hvη⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) h x = 1 ∧
          |rateAlong (fun _ => v) X x| ≤ M ∧
          (|Real.sin (X x / 2)| ≤ η → rateAlong (fun _ => v) X x = 0) :=
        ⟨V x, B.speed x h5, B.bound x h5, B.still x h5⟩
      have h6 := hrate v
      have h7 : turnRate (fun _ => v) E x = rateAlong (fun _ => v) X x := by
        have h8 : E =ᶠ[𝓝 x] fun y => -exp (X y * I) :=
          (hh.continuous.continuousAt.eventually_const_lt h4).mono fun y hy =>
            (B.apply_eq y hy.le).2
        rw [turnRate_congr h8, turnRate_neg,
          turnRate_exp (B.contMDiff_angle.mdifferentiableAt (by simp))]
      rw [h7, hv] at h6
      generalize rateAlong (fun _ => v) X x = r at h6 hvM hvη
      -- the exponent vanishes
      have hρ := (B.mem_Icc (h x)).2
      have hss : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      have h9 : X x + ρ (h x) * (π * s - X x) = 0 := by
        have h8 := h2.self_of_nhds
        rw [hx, hEx, neg_neg, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add] at h8
        have h9 : |X x + ρ (h x) * (π * s - X x)| < 2 * π := by
          rw [show X x + ρ (h x) * (π * s - X x) = (1 - ρ (h x)) * X x + ρ (h x) * (π * s) by ring]
          refine (abs_add_le _ _).trans_lt ?_
          rw [abs_mul, abs_mul, abs_mul, hss, abs_of_nonneg (sub_nonneg.2 hρ), abs_of_pos h3,
            abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos, abs_nonneg (X x)]
        refine (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h9).1 (abs_lt.1 h9).2).1 ?_
        rw [← Complex.exp_ofReal_mul_I_re, ← h8, Complex.one_re]
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hsX : |s * X x| < π / 2 := by rwa [abs_mul, hss, one_mul]
      have h10 := B.slope_neg (h x) (π - s * X x) π (-(s * r)) h3
        (by linear_combination (-s) * h9 + (π * ρ (h x)) * hs2) le_rfl
        (by linarith [(abs_lt.1 hsX).1]) (by
          rwa [abs_neg, abs_mul, hss, one_mul]) fun h11 => by
            by_contra! h12
            refine h11 ?_
            rw [hvη ?_, mul_zero, neg_zero]
            have h13 : -(s * X x) = ρ (h x) * (π - s * X x) := by
              linear_combination (-s) * h9 + (π * ρ (h x)) * hs2
            have h14 : 0 < π - s * X x := sub_pos.2
                ((abs_lt.1 hsX).2.trans_le (half_le_self Real.pi_pos.le))
            have h15 : |X x| = -(s * X x) := by
              rw [← one_mul |X x|, ← hss, ← abs_mul, abs_of_neg]
              nlinarith [mul_pos h3 h14]
            refine Real.abs_sin_le_abs.trans ?_
            rw [abs_div, h15, abs_two]
            nlinarith [mul_pos h3 h14]
      refine h10.ne ?_
      linear_combination (-s) * h6 + deriv ρ (h x) * π * hs2

end IsSwapBand

end FurtherProofs.MonopoleKnot.Sides
