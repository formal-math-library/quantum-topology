/-
Slopes of smooth maxima and rounded minima along curves.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Cuts

/-!
# Weights of smooth maxima

Along a curve the smooth maximum and the rounded minimum move at a convex combination of the rates
of their two numbers.  So they increase where each number increases or has no weight.

## Main results

* `HandleCalculus.Trisect.softSign_eq_zero_iff`, `deriv_softSign_zero_pos`: the step at zero.
* `HandleCalculus.Trisect.exists_hasDerivAt_softMax`, `exists_hasDerivAt_roundMin`.
-/

noncomputable section

open Real Filter Bridge.HeegaardStable
open scoped Topology ContDiff

namespace HandleCalculus.Trisect

/-- The step is an affine image of the smooth transition. -/
theorem softSign_eq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    softSign ε u = 2 * smoothTransition ((u + ε) / (2 * ε)) - 1 := by
  rw [softSign, show (-u + ε) / (2 * ε) = 1 - (u + ε) / (2 * ε) by field_simp; ring,
    smoothTransition_one_sub]
  ring

/-- The step vanishes only at zero. -/
theorem softSign_eq_zero_iff {ε u : ℝ} (hε : 0 < ε) : softSign ε u = 0 ↔ u = 0 := by
  rw [softSign_eq hε]
  have h : (u + ε) / (2 * ε) = 1 / 2 ↔ u = 0 := by
    rw [div_eq_iff (by positivity)]
    constructor <;> intro <;> linarith
  rw [← h, ← smoothTransition_eq_half_iff]
  constructor <;> intro <;> linarith

/-- The step increases at zero. -/
theorem deriv_softSign_zero_pos {ε : ℝ} (hε : 0 < ε) : 0 < deriv (softSign ε) 0 := by
  have hd : HasDerivAt (softSign ε) (2 / ε) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => (u + ε) / (2 * ε)) (1 / (2 * ε)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const ε).div_const _
    have h2 := (smoothTransition_hasDerivAt_half.comp_of_eq (0 : ℝ) h1 (by field_simp; ring))
    refine (((h2.const_mul 2).sub_const 1).congr_deriv (by field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [softSign_eq hε])
  rw [hd.deriv]
  positivity

variable {u v : ℝ → ℝ} {a b t : ℝ}

/-- The smooth maximum of two moving numbers moves at a convex combination of their rates, the
weight of a number which is smaller by twice the scale being zero. -/
theorem exists_hasDerivAt_softMax {ε : ℝ} (hε : 0 < ε) (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, (u t + 2 * ε ≤ v t → p = 0) ∧ (v t + 2 * ε ≤ u t → p = 1) ∧
      HasDerivAt (fun r => softMax ε (u r) (v r)) (p * a + (1 - p) * b) t := by
  set σ := softSign ε ((u t - v t) / 2)
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_softSign_le_one ε ((u t - v t) / 2))
  refine ⟨(1 + σ) / 2, ⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_, ?_⟩
  · rw [show σ = -1 from softSign_eq_neg_one hε (by linarith)]; norm_num
  · rw [show σ = 1 from softSign_eq_one hε (by linarith)]; norm_num
  · refine (((hasFDerivAt_softMax ε (u t, v t)).comp_hasDerivAt t (hu.prodMk hv))).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, σ]
    ring

/-- The rounded minimum of two moving numbers moves at a convex combination of their rates, the
weight of a number which is larger by a sixteenth of the radius being zero. -/
theorem exists_hasDerivAt_roundMin {η : ℝ} (hη : 0 < η) (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, (v t + η / 16 ≤ u t → p = 0) ∧
      HasDerivAt (fun r => roundMin η (u r) (v r)) (p * a + (1 - p) * b) t := by
  set d := deriv ramp ((u t - v t) / η)
  obtain ⟨h1, h2⟩ := isRamp_ramp.deriv_mem ((u t - v t) / η)
  refine ⟨1 - d, ⟨sub_nonneg.2 h2, sub_le_self _ h1⟩, fun h => ?_, ?_⟩
  · rw [show d = 1 from isRamp_ramp.deriv_eq_one_of_eq_self (ramp_eq_self
      (by rw [le_div_iff₀ hη]; linarith))]
    exact sub_self 1
  · have dc : HasDerivAt (fun r => ramp ((u r - v r) / η)) (d * ((a - b) / η)) t :=
      HasDerivAt.comp_of_eq (h₂ := ramp) t (isRamp_ramp.hasDerivAt _)
        ((hu.fun_sub hv).div_const η) rfl
    refine (hu.fun_sub (dc.const_mul η)).congr_deriv ?_
    field_simp
    ring

/-- A convex combination of two numbers each of which is positive unless it has no weight is
positive. -/
theorem convexComb_pos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : p ≠ 0 → 0 < a)
    (hb : p ≠ 1 → 0 < b) : 0 < p * a + (1 - p) * b := by
  rcases eq_or_ne p 0 with rfl | h0
  · simpa using hb zero_ne_one
  rcases eq_or_ne p 1 with rfl | h1
  · simpa using ha h0
  have := mul_pos (lt_of_le_of_ne hp.1 (Ne.symm h0)) (ha h0)
  have := mul_pos (sub_pos.2 (lt_of_le_of_ne hp.2 h1)) (hb h1)
  linarith

end HandleCalculus.Trisect

end
