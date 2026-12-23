/-
Complex structures over the product of an annulus and an interval.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Handle
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitHomotopy

/-!
# Complex structures over a box with a handle

The product of an annulus and an interval is a circle times a square.  So a smooth family of complex
structures over it is homotopic to a constant one.

## Main results

* `FurtherProofs.PropertyP.exists_boxFieldPath`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth map of the line to an interval which is the identity on a smaller one. -/
private theorem exists_contDiff_abs_lt {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, |c x| < R) ∧ ∀ x, |x| ≤ r → c x = x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hR⟩
  refine ⟨fun x => χ x * x, χ.contDiff.mul contDiff_id, fun x => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge |x| R with h | h
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg x) χ.le_one).trans_lt h
    · show |χ x * x| < R
      rw [χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul, abs_zero]
      exact hr.trans hR
  · show χ x * x = x
    rw [χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]), one_mul]

/-- **Complex structures over the box** are homotopic to a constant one on a smaller box. -/
theorem exists_boxFieldPath {v : ℂ × ℝ → ℍ[ℝ]} (hv : ContDiffOn ℝ ∞ v handleBox)
    (hv1 : ∀ y ∈ handleBox, v y * v y = -1) : ∃ q : ℝ × ℂ × ℝ → ℍ[ℝ],
      ContDiffOn ℝ ∞ q {p | p.2.1 ≠ 0} ∧ (∀ p, q p * q p = -1) ∧ (∀ y, q (0, y) = unitI) ∧
      ∀ y : ℂ × ℝ, y.1 ≠ 0 → |Real.log ‖y.1‖| ≤ 7 / 2 → |y.2| ≤ 7 / 2 → q (1, y) = v y := by
  obtain ⟨c, hc, hc1, hc2⟩ := exists_contDiff_abs_lt (r := 7 / 2) (R := 4) (by norm_num)
    (by norm_num)
  -- the structures over a strip
  let E (p : ℝ × ℝ × ℝ) : ℂ × ℝ := (Complex.exp (c p.2.1 + p.1 * Complex.I), c p.2.2)
  have hE : ∀ p, E p ∈ handleBox := fun p => ⟨Complex.exp_ne_zero _, by
    simpa [E, Complex.norm_exp] using hc1 p.2.1, hc1 p.2.2⟩
  have hEs : ContDiff ℝ ∞ E := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (c p.2.1 : ℂ) + p.1 * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (hc.comp (contDiff_fst.comp contDiff_snd))).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
    exact h1.cexp.prodMk (hc.comp (contDiff_snd.comp contDiff_snd))
  have hq : ContDiff ℝ ∞ (v ∘ E) := contDiffOn_univ.1 (hv.comp hEs.contDiffOn fun p _ => hE p)
  obtain ⟨w, hw, hw1, hqw, hwp⟩ := exists_conj_unitI hq fun p => hv1 _ (hE p)
  obtain ⟨H, hH, hH1, hH0, hHw, hHp⟩ := exists_unit_homotopy (by simp) hw hw1
  have hper : ∀ {a a' : ℝ}, Complex.exp (a * Complex.I) = Complex.exp (a' * Complex.I) →
      ∀ t b, H (t, a, b) = H (t, a', b) := fun {a a'} h => hHp a a' (hwp a a' fun b => by
    simp only [Function.comp_apply, E, Complex.exp_add, h])
  let u (p : ℝ × ℂ × ℝ) : ℍ[ℝ] := H (p.1, p.2.1.arg, Real.log ‖p.2.1‖, p.2.2)
  have hexp : ∀ ζ : ℂ, ζ ≠ 0 → Complex.exp (ζ.arg * Complex.I) = ζ / ‖ζ‖ := fun ζ h => by
    rw [eq_div_iff (by simpa using h), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hu : ContDiffOn ℝ ∞ u {p | p.2.1 ≠ 0} := fun p₀ (h0 : p₀.2.1 ≠ 0) => by
    refine ContDiffAt.contDiffWithinAt ?_
    -- a smooth angle nearby
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => Complex.log (p.2.1 / p₀.2.1)) p₀ := by
      have h2 : p₀.2.1 / p₀.2.1 ∈ Complex.slitPlane := by simp [div_self h0]
      exact ((Complex.contDiffAt_log (n := ∞) h2).restrict_scalars ℝ).comp p₀
        (f := fun p : ℝ × ℂ × ℝ => p.2.1 / p₀.2.1) (by fun_prop)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => H (p.1,
        (Complex.log (p.2.1 / p₀.2.1)).im + p₀.2.1.arg, Real.log ‖p.2.1‖, p.2.2)) p₀ :=
      hH.contDiffAt.comp p₀ (contDiffAt_fst.prodMk (((Complex.imCLM.contDiff.contDiffAt.comp p₀
        h1).add contDiffAt_const).prodMk (((contDiffAt_fst.comp p₀ contDiffAt_snd).norm ℝ h0).log
          (norm_ne_zero_iff.2 h0) |>.prodMk (contDiffAt_snd.comp p₀ contDiffAt_snd))))
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ContinuousAt (fun p : ℝ × ℂ × ℝ => p.2.1) p₀ := by fun_prop
    filter_upwards [h3.eventually_ne h0] with p hp
    refine hper ?_ _ _
    rw [hexp _ hp, Complex.ofReal_add, add_mul, Complex.exp_add, hexp _ h0, Complex.log_im,
      hexp _ (div_ne_zero hp h0), norm_div]
    have h4 : (‖p.2.1‖ : ℂ) ≠ 0 := by simpa using hp
    have h5 : (‖p₀.2.1‖ : ℂ) ≠ 0 := by simpa using h0
    push_cast
    field_simp
  refine ⟨fun p => star (u p) * unitI * u p, ?_, fun p => ?_, fun y => ?_, fun y h0 h1 h2 => ?_⟩
  · have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
    exact (((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hu).mul contDiffOn_const).mul hu
  · calc star (u p) * unitI * u p * (star (u p) * unitI * u p)
      _ = star (u p) * unitI * (u p * star (u p)) * unitI * u p := by simp only [mul_assoc]
      _ = star (u p) * (unitI * unitI) * u p := by
        rw [self_mul_star_of_norm_eq_one (hH1 _), mul_one, mul_assoc (star (u p))]
      _ = -1 := by
        rw [unitI_mul_self, mul_neg_one, neg_mul, star_mul_self_of_norm_eq_one (hH1 _)]
  · simp [u, hH0]
  · show star (H (1, _)) * unitI * H (1, _) = v y
    rw [hHw, ← hqw]
    refine congrArg v (Prod.ext ?_ (hc2 _ h2))
    show Complex.exp (c (Real.log ‖y.1‖) + y.1.arg * Complex.I) = y.1
    rw [hc2 _ h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0),
      Complex.norm_mul_exp_arg_mul_I]

end FurtherProofs.PropertyP
