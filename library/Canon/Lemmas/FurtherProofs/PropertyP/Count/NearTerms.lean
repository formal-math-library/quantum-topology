/-
Perturbations whose terms are near each other.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Perturbations near each other

## Main definition

* `FurtherProofs.PropertyP.Perturbation.IsNearTo P' P ε`: for all connections, the terms of `P'`
  and `P` differ by at most `ε`.

## Main result

* `FurtherProofs.PropertyP.Perturbation.exists_isNearTo_zero`: a bound for perturbations with
  bounded support.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation

variable {X : TwistedSpace} {P P' P'' : Perturbation (I := 𝓡 4) X.frame pairTwist} {ε ε' : ℝ}

/-- For all connections, the terms of the perturbations `P'` and `P` differ by at most `ε`, also in
the norms of `L²` and `L^(12/5)`. -/
def IsNearTo (P' P : Perturbation (I := 𝓡 4) X.frame pairTwist) (ε : ℝ) : Prop :=
  ∀ A, IsConnection (𝓡 4) pairTwist A → ∀ i, (∀ x, ‖P'.toFun A i x - P.toFun A i x‖ ≤ ε) ∧
    ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
      eLpNorm (fun x => P'.toFun A i x - P.toFun A i x) p (frameVolume X.frame) ≤ ENNReal.ofReal ε

theorem IsNearTo.mono (h : P'.IsNearTo P ε) (hε : ε ≤ ε') : P'.IsNearTo P ε' := fun A hA i =>
  ⟨fun x => ((h A hA i).1 x).trans hε, fun p hp =>
    ((h A hA i).2 p hp).trans (ENNReal.ofReal_le_ofReal hε)⟩

theorem IsNearTo.trans (h : P''.IsNearTo P' ε) (h' : P'.IsNearTo P ε') (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    P''.IsNearTo P (ε + ε') := fun A hA i => by
  have h1 : ∀ x, P''.toFun A i x - P.toFun A i x =
      (P''.toFun A i x - P'.toFun A i x) + (P'.toFun A i x - P.toFun A i x) := fun x => by abel
  refine ⟨fun x => ?_, fun p hp => ?_⟩
  · rw [h1]
    exact (norm_add_le _ _).trans (add_le_add ((h A hA i).1 x) ((h' A hA i).1 x))
  · have h2 : ∀ Q Q' : Perturbation (I := 𝓡 4) X.frame pairTwist, AEStronglyMeasurable
        (fun x => Q.toFun A i x - Q'.toFun A i x) (frameVolume X.frame) := fun Q Q' =>
      ((Q.contMDiff i hA).continuous.sub (Q'.contMDiff i hA).continuous).aestronglyMeasurable
    have h3 : 1 ≤ p := by
      rcases hp with rfl | rfl
      · exact one_le_two
      · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
        norm_num
    simp only [h1]
    rw [ENNReal.ofReal_add hε hε']
    exact (eLpNorm_add_le (h2 _ _) (h2 _ _) h3).trans
      (add_le_add ((h A hA i).2 p hp) ((h' A hA i).2 p hp))

/-- Multiples of bounded perturbations. -/
theorem IsNearTo.smul (h : P.IsNearTo 0 ε) (c : ℝ) : (c • P).IsNearTo 0 (|c| * ε) :=
  fun A hA i => by
    have h1 := h A hA i
    simp only [zero_toFun, Pi.zero_apply, sub_zero] at h1 ⊢
    refine ⟨fun x => ?_, fun p hp => ?_⟩
    · rw [smul_toFun, Pi.smul_apply, Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (h1.1 x) (abs_nonneg c)
    · refine (eLpNorm_const_smul c (P.toFun A i) p _).trans_le ?_
      rw [ENNReal.ofReal_mul (abs_nonneg c), ← Real.norm_eq_abs, ofReal_norm]
      exact mul_le_mul_right (h1.2 p hp) _

theorem IsNearTo.add (h : P'.IsNearTo 0 ε) : (P' + P).IsNearTo P ε := fun A hA i => by
  have h1 : ∀ x, (P' + P).toFun A i x - P.toFun A i x = P'.toFun A i x -
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist).toFun A i x := fun x => by
    simp [add_toFun, zero_toFun]
  simpa only [h1] using h A hA i

/-- Perturbations with bounded support are bounded. -/
theorem exists_isNearTo_zero {r : ℝ} (hr : ∀ x ∈ P.support, X.time x ≤ r) :
    ∃ B, P.IsNearTo 0 B := by
  have := isLocallyFiniteMeasure_frameVolume X.isLocalFrameOn
  have hK := (X.isEndSystem.isCompact_le r).measure_lt_top (μ := frameVolume X.frame)
  set b : ℝ≥0∞ → ℝ≥0∞ := fun p =>
    (frameVolume X.frame {x | X.time x ≤ r}) ^ p.toReal⁻¹ * ENNReal.ofReal P.bound
  have hb : ∀ {A : Fin 4 → X → ℍ[ℝ]}, IsConnection (𝓡 4) pairTwist A → ∀ i x,
      ‖P.toFun A i x‖ ≤ P.bound := fun {A} hA i x => by
    have h1 : ‖P.toFun A i x‖ₑ ≤ P.bound := (Finset.single_le_sum (f := fun i => ‖P.toFun A i x‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans (P.formSize_le x hA)
    exact_mod_cast h1
  refine ⟨max P.bound (max (b 2).toReal (b (12 / 5)).toReal), fun A hA i => ⟨fun x => ?_,
    fun p hp => ?_⟩⟩
  · rw [zero_toFun, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact (hb hA i x).trans (le_max_left _ _)
  · have h1 : (fun x => P.toFun A i x -
        (0 : Perturbation (I := 𝓡 4) X.frame pairTwist).toFun A i x) = P.toFun A i :=
      funext fun x => by rw [zero_toFun, Pi.zero_apply, Pi.zero_apply, sub_zero]
    have h2 : (P.toFun A i).support ⊆ {x | X.time x ≤ r} := fun x hx => by_contra fun h =>
      hx (P.eq_zero i fun h' => h (hr x h'))
    have h3 : b p ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.ne) ENNReal.ofReal_ne_top
    rw [h1, ← eLpNorm_restrict_eq_of_support_subset h2]
    refine (eLpNorm_le_of_ae_bound (.of_forall (hb hA i))).trans ?_
    rw [Measure.restrict_apply_univ]
    refine (ENNReal.ofReal_toReal h3).ge.trans (ENNReal.ofReal_le_ofReal (le_max_of_le_right ?_))
    rcases hp with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]

end FurtherProofs.PropertyP.Perturbation
