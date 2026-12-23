/-
Flows of smooth fields with compact support, and solutions of linear equations in one variable.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Sweep
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Flows of fields with compact support

A smooth field with compact support on a finite-dimensional space has a flow of diffeomorphisms,
and solutions of a linear equation in one real variable keep their sign.

## Main results

* `FurtherProofs.SmallFacts.exists_fieldFlow`
* `FurtherProofs.SmallFacts.sign_eq_of_hasDerivAt_mul`
-/

open Set Function
open scoped Manifold ContDiff

namespace FurtherProofs.SmallFacts

/-- A smooth field with compact support has a flow of diffeomorphisms. It rests off the support
and contains every integral curve over an interval from zero. -/
theorem exists_fieldFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    ∃ g : ℝ → (E ≃ₘ[ℝ] E), ContDiff ℝ ∞ (fun p : ℝ × E => g p.1 p.2) ∧ (∀ x, g 0 x = x) ∧
      (∀ s t x, g (s + t) x = g s (g t x)) ∧
      (∀ x t, HasDerivAt (fun u => g u x) (V (g t x)) t) ∧
      (∀ t, ∀ x ∉ tsupport V, g t x = x) ∧
      ∀ (c : ℝ → E) (T : ℝ), 0 ≤ T → (∀ s ∈ Icc 0 T, HasDerivAt c (V (c s)) s) →
        g T (c 0) = c T := by
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨C, hC⟩ := hV.continuous.bounded_above_of_compact_support hc
  obtain ⟨Φ, hΦ, h0, hadd, hd⟩ :=
    Canon.exists_smoothFlow hK (fun x => (hC x).trans C.le_coe_toNNReal) hV
  have key (c : ℝ → E) (T : ℝ) (hT : 0 ≤ T) (h : ∀ s ∈ Icc 0 T, HasDerivAt c (V (c s)) s) :
      Φ T (c 0) = c T :=
    ODE_solution_unique (v := fun _ => V) (fun _ => hK)
      (fun s _ => (hd _ s).continuousAt.continuousWithinAt) (fun s _ => (hd _ s).hasDerivWithinAt)
      (fun s hs => (h s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (h0 _) (right_mem_Icc.2 hT)
  have hinv (t : ℝ) (x : E) : Φ (-t) (Φ t x) = x := by rw [← hadd, neg_add_cancel, h0]
  have hsm (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ t) :=
    (hΦ.comp (contDiff_prodMk_right t)).contMDiff
  have hrest {x : E} (hx : x ∉ tsupport V) {t : ℝ} (ht : 0 ≤ t) : Φ t x = x :=
    key (fun _ => x) t ht fun s _ =>
      (hasDerivAt_const s x).congr_deriv (image_eq_zero_of_notMem_tsupport hx).symm
  refine ⟨fun t => ⟨⟨Φ t, Φ (-t), hinv t, fun x => ?_⟩, hsm t, hsm (-t)⟩, hΦ, h0, hadd, hd,
    fun t x hx => ?_, key⟩
  · simpa using hinv (-t) x
  · rcases le_total 0 t with ht | ht
    · exact hrest hx ht
    · have h := hinv (-t) x
      rwa [neg_neg, hrest hx (neg_nonneg.2 ht)] at h

/-- A solution of a linear equation keeps its sign. -/
theorem sign_eq_of_hasDerivAt_mul {u a : ℝ → ℝ} (ha : Continuous a)
    (hu : ∀ s, HasDerivAt u (a s * u s) s) (t : ℝ) :
    (0 < u t ↔ 0 < u 0) ∧ (u t = 0 ↔ u 0 = 0) := by
  let w (s : ℝ) : ℝ := Real.exp (∫ r in s..0, a r)
  have hw (s : ℝ) : HasDerivAt (fun s => u s * w s) 0 s :=
    ((hu s).mul (intervalIntegral.integral_hasDerivAt_left (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt).exp).congr_deriv (by ring)
  have h : u t * w t = u 0 := by
    refine (is_const_of_deriv_eq_zero (fun s => (hw s).differentiableAt) (fun s => (hw s).deriv)
      t 0).trans ?_
    simp [w]
  rw [← h]
  exact ⟨(mul_pos_iff_of_pos_right (Real.exp_pos _)).symm,
    (mul_eq_zero_iff_right (Real.exp_pos _).ne').symm⟩

end FurtherProofs.SmallFacts
