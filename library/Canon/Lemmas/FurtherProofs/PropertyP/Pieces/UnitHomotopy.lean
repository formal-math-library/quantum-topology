/-
Functions with values in the unit quaternions over planes are homotopic to constants.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Homotopies of unit functions

A smooth function of `(a, b)` with values in the unit quaternions, where `a` runs through a space of
dimension at most two, is homotopic to a constant, since for `b = 0` it misses a point of the
three-sphere.  The homotopy has every period of the function in the variable `a`, so that it is one
over a torus.

## Main definitions

* `FurtherProofs.PropertyP.unitSegment`: the segment from `1` to a quaternion, normalised.

## Main results

* `FurtherProofs.PropertyP.exists_unit_homotopy`
-/

open scoped ContDiff Quaternion
open Set Module AffineMap

noncomputable section

namespace FurtherProofs.PropertyP

/-- The segment from `1` to a quaternion, normalised. -/
def unitSegment (p : ℝ × ℍ[ℝ]) : ℍ[ℝ] := ‖lineMap 1 p.2 p.1‖⁻¹ • lineMap 1 p.2 p.1

theorem unitSegment_zero (w : ℍ[ℝ]) : unitSegment (0, w) = 1 := by simp [unitSegment]

theorem unitSegment_one {w : ℍ[ℝ]} (hw : ‖w‖ = 1) : unitSegment (1, w) = w := by
  simp [unitSegment, hw]

theorem norm_unitSegment {s : ℝ} {w : ℍ[ℝ]} (hp : lineMap 1 w s ≠ (0 : ℍ[ℝ])) :
    ‖unitSegment (s, w)‖ = 1 := by
  rw [unitSegment, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

theorem contDiffAt_unitSegment {s : ℝ} {w : ℍ[ℝ]} (hp : lineMap 1 w s ≠ (0 : ℍ[ℝ])) :
    ContDiffAt ℝ ∞ unitSegment (s, w) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => lineMap (1 : ℍ[ℝ]) p.2 p.1 := by
    simp only [lineMap_apply_module]
    fun_prop
  exact ((h1.contDiffAt (x := (s, w)).norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul h1.contDiffAt

/-- The segment from `1` to a unit quaternion which is not `-1` avoids zero. -/
theorem lineMap_one_ne_zero {w : ℍ[ℝ]} (hw : ‖w‖ = 1) (hw1 : w ≠ -1) (s : ℝ) :
    lineMap 1 w s ≠ 0 := fun h => by
  rw [lineMap_apply_module] at h
  have h1 : s • w = (s - 1) • (1 : ℍ[ℝ]) := by
    rw [← sub_eq_zero, ← h]
    module
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, hw, norm_one, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs] at h2
  rcases abs_eq_abs.1 h2 with h3 | h3
  · linarith
  · obtain rfl : s = 1 / 2 := by linarith
    refine hw1 (smul_right_injective _ (show (1 / 2 : ℝ) ≠ 0 by norm_num) ?_)
    simp only [h1]
    module

/-- Two smooth steps, one after the other. -/
theorem exists_steps : ∃ α β : ℝ → ℝ, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ α 0 = 0 ∧ α 1 = 1 ∧
    β 0 = 0 ∧ β 1 = 1 ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧ ∀ t, β t = 0 ∨ α t = 1 := by
  refine ⟨fun t => Real.smoothTransition (2 * t), fun t => Real.smoothTransition (2 * t - 1),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    Real.smoothTransition.zero_of_nonpos (by simp),
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by simp),
    Real.smoothTransition.one_of_one_le (by norm_num),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t => ?_⟩
  exact (le_total t (1 / 2)).imp (fun ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    fun ht => Real.smoothTransition.one_of_one_le (by linarith)

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A unit function on a space of dimension at most two misses a point. -/
theorem exists_unit_ne (hA : finrank ℝ A ≤ 2) {W : A → ℍ[ℝ]} (hW : ContDiff ℝ ∞ W) :
    ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ c ≠ -1 ∧ ∀ a, W a ≠ -c := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × A => p.1 • W p.2 := by
    have := hW.of_le (m := 1) (by simp)
    fun_prop
  have h2 : finrank ℝ (ℝ × A) < finrank ℝ ℍ[ℝ] := by
    rw [finrank_prod, finrank_self, Quaternion.finrank_eq_four]
    omega
  have h3 : IsOpen {q : ℍ[ℝ] | q.re < 0} := isOpen_lt Quaternion.continuous_re continuous_const
  obtain ⟨q, hq, hq'⟩ := (h1.dense_compl_range_of_finrank_lt_finrank h2).inter_open_nonempty _ h3
    ⟨-1, by simp⟩
  have h4 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by simp [h] at hq
  refine ⟨-(‖q‖⁻¹ • q), by rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4],
    fun h => ?_, fun a h => hq' ⟨(‖q‖, a), ?_⟩⟩
  · have h5 := congrArg (fun x : ℍ[ℝ] => x.re) (neg_injective h)
    have h6 : ‖q‖⁻¹ * q.re < 0 := mul_neg_of_pos_of_neg (by positivity) hq
    simp only [Quaternion.re_smul, Quaternion.re_one, smul_eq_mul] at h5
    linarith
  · simp only [h, neg_neg, smul_smul, mul_inv_cancel₀ h4, one_smul]

/-- **Unit functions over a torus.**  A smooth unit function of `(a, b)`, where `a` runs through a
space of dimension at most two, is homotopic to `1`, and the homotopy has all periods of the
function in the variable `a`. -/
theorem exists_unit_homotopy (hA : finrank ℝ A ≤ 2) {W : A × B → ℍ[ℝ]} (hW : ContDiff ℝ ∞ W)
    (hW1 : ∀ x, ‖W x‖ = 1) : ∃ H : ℝ × A × B → ℍ[ℝ], ContDiff ℝ ∞ H ∧ (∀ p, ‖H p‖ = 1) ∧
      (∀ x, H (0, x) = 1) ∧ (∀ x, H (1, x) = W x) ∧
      ∀ a a', (∀ b, W (a, b) = W (a', b)) → ∀ t b, H (t, a, b) = H (t, a', b) := by
  obtain ⟨c, hc, hc1, hc2⟩ := exists_unit_ne (W := fun a => W (a, 0)) hA (by fun_prop)
  obtain ⟨α, β, hα, hβ, hα0, hα1, -, hβ1, -, h⟩ := exists_steps
  have hcW (x) : ‖star c * W x‖ = 1 := by rw [norm_mul, norm_star, hc, hW1, one_mul]
  have hcc : c * star c = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hc]
    simp
  have h1 (t a b) : lineMap 1 (star c * W (a, β t • b)) (α t) ≠ (0 : ℍ[ℝ]) := by
    rcases h t with ht | ht
    · rw [ht, zero_smul]
      refine lineMap_one_ne_zero (hcW _) (fun h => hc2 a ?_) _
      rw [← one_mul (W (a, 0)), ← hcc, mul_assoc, h, mul_neg, mul_one]
    · rw [ht, lineMap_apply_one]
      exact norm_ne_zero_iff.1 ((hcW _).trans_ne one_ne_zero)
  refine ⟨fun p => unitSegment (α p.1, c) * unitSegment (α p.1, star c * W (p.2.1, β p.1 • p.2.2)),
    contDiff_iff_contDiffAt.2 fun p => ?_, fun p => ?_, fun x => ?_, fun x => ?_,
    fun a a' h t b => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × A × B => (α p.1, c) := by fun_prop
    have h3 : ContDiff ℝ ∞ fun p : ℝ × A × B => (α p.1, star c * W (p.2.1, β p.1 • p.2.2)) := by
      fun_prop
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × A × B => unitSegment (α p.1, c)) p :=
      ContDiffAt.comp (g := unitSegment) p
        (contDiffAt_unitSegment (lineMap_one_ne_zero hc hc1 (α p.1))) h2.contDiffAt
    have h5 : ContDiffAt ℝ ∞
        (fun p : ℝ × A × B => unitSegment (α p.1, star c * W (p.2.1, β p.1 • p.2.2))) p :=
      ContDiffAt.comp (g := unitSegment) p (contDiffAt_unitSegment (h1 p.1 p.2.1 p.2.2))
        h3.contDiffAt
    exact h4.mul h5
  · rw [norm_mul, norm_unitSegment (lineMap_one_ne_zero hc hc1 _), norm_unitSegment (h1 _ _ _),
      one_mul]
  · simp only [hα0, unitSegment_zero, mul_one]
  · simp only [hα1, hβ1, one_smul, unitSegment_one hc, unitSegment_one (hcW _), ← mul_assoc, hcc,
      one_mul]
  · simp only [h]

end FurtherProofs.PropertyP
