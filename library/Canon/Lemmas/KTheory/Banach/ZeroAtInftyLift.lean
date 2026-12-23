/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.UrysohnsLemma

/-!
# Lifting functions that vanish at infinity along surjections of Banach spaces

A continuous linear surjection of Banach spaces induces a surjection of the spaces of continuous
functions vanishing at infinity on a locally compact, paracompact space: by the open mapping
theorem a function can be lifted approximately with a bound, by local choices and a partition of
unity, and the corrections form a convergent series.

## Main results

* `ZeroAtInftyContinuousMap.exists_forall_apply_eq_of_surjective`: the lift.
-/

open scoped ZeroAtInfty
open Filter Set

namespace ZeroAtInftyContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The norm of a function vanishing at infinity bounds its values. -/
theorem norm_apply_le_norm {E : Type*} [NormedAddCommGroup E] (f : C₀(X, E)) (x : X) :
    ‖f x‖ ≤ ‖f‖ := by
  simpa [norm_toBCF_eq_norm] using f.toBCF.norm_coe_le_norm x

/-- A bound of the values bounds the norm of a function vanishing at infinity. -/
theorem norm_le_of_forall {E : Type*} [NormedAddCommGroup E] {f : C₀(X, E)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

variable [LocallyCompactSpace X] [T2Space X] [ParacompactSpace X]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A surjection of Banach spaces lifts functions that vanish at infinity. -/
theorem exists_forall_apply_eq_of_surjective (p : E →L[ℂ] F) (hp : Function.Surjective p)
    (g : C₀(X, F)) : ∃ f : C₀(X, E), ∀ x, p (f x) = g x := by
  obtain ⟨C, hC, hlift⟩ := p.exists_preimage_norm_le hp
  have step : ∀ (h : C₀(X, F)) (δ : ℝ), 0 < δ → ‖h‖ ≤ δ →
      ∃ f : C₀(X, E), ‖f‖ ≤ C * (2 * δ) ∧ ∀ x, ‖h x - p (f x)‖ ≤ δ / 2 := by
    intro h δ hδ hh
    let T : X → Set E := fun x =>
      {a | ‖h x - p a‖ ≤ δ / 4} ∩ Metric.closedBall 0 (C * (2 * δ))
    have hT : ∀ x, Convex ℝ (T x) := fun x => by
      refine Convex.inter ?_ (convex_closedBall _ _)
      have : {a | ‖h x - p a‖ ≤ δ / 4} =
          (p.restrictScalars ℝ).toLinearMap ⁻¹' Metric.closedBall (h x) (δ / 4) := by
        ext a
        simp [dist_eq_norm, norm_sub_rev]
      rw [this]
      exact (convex_closedBall _ _).linear_preimage _
    obtain ⟨f₀, hf₀⟩ := exists_continuous_forall_mem_convex_of_local_const hT fun x => by
      obtain ⟨a, ha, hna⟩ := hlift (h x)
      refine ⟨a, ?_⟩
      have hev : ∀ᶠ y in nhds x, ‖h y - h x‖ < δ / 4 := by
        have : Tendsto (fun y => ‖h y - h x‖) (nhds x) (nhds 0) :=
          (((map_continuous h).sub continuous_const).norm).tendsto' _ _ (by simp)
        exact this.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev] with y hy
      refine ⟨by simpa [ha] using hy.le, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine hna.trans ?_
      have := (h.norm_apply_le_norm x).trans hh
      nlinarith
    have hK : ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ‖h x‖ < δ / 4 := by
      have hev : ∀ᶠ x in cocompact X, ‖h x‖ < δ / 4 :=
        (tendsto_zero_iff_norm_tendsto_zero.1 (zero_at_infty h)).eventually
          (gt_mem_nhds (by linarith))
      obtain ⟨K, hK, hKe⟩ := mem_cocompact.1 hev
      exact ⟨K, hK, fun x hx => hKe hx⟩
    obtain ⟨K, hK, hKe⟩ := hK
    obtain ⟨φ, hφ₁, -, hφc, hφ⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    have hcs : HasCompactSupport fun x => ((φ x : ℝ) : ℂ) • f₀ x := by
      refine HasCompactSupport.smul_right ?_
      exact hφc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    refine ⟨⟨⟨fun x => ((φ x : ℝ) : ℂ) • f₀ x,
      (Complex.continuous_ofReal.comp φ.continuous).smul f₀.continuous⟩,
      hcs.is_zero_at_infty⟩, norm_le_of_forall (by positivity) fun x => ?_, fun x => ?_⟩
    · show ‖((φ x : ℝ) : ℂ) • f₀ x‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ x).1]
      have h₁ := (hf₀ x).2
      rw [Metric.mem_closedBall, dist_zero_right] at h₁
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ x).2).trans h₁
    · show ‖h x - p (((φ x : ℝ) : ℂ) • f₀ x)‖ ≤ δ / 2
      rw [map_smul]
      by_cases hx : x ∈ K
      · rw [hφ₁ hx]
        simp only [Pi.one_apply, Complex.ofReal_one, one_smul]
        exact (hf₀ x).1.trans (by linarith)
      · have h₁ : h x - ((φ x : ℝ) : ℂ) • p (f₀ x) =
            ((1 - φ x : ℝ) : ℂ) • h x + ((φ x : ℝ) : ℂ) • (h x - p (f₀ x)) := by
          simp [sub_smul, smul_sub]
        rw [h₁]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hφ x).2), abs_of_nonneg (hφ x).1]
        have h₂ : ‖h x - p (f₀ x)‖ ≤ δ / 4 := (hf₀ x).1
        have h₃ := (hKe x hx).le
        have h₄ := norm_nonneg (h x)
        nlinarith [(hφ x).1, (hφ x).2]
  choose next hnext₁ hnext₂ using step
  let δ : ℕ → ℝ := fun n => (‖g‖ + 1) / 2 ^ n
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let pm : C₀(X, E) → C₀(X, F) := fun f =>
    ⟨⟨fun x => p (f x), p.continuous.comp (map_continuous f)⟩,
      (p.continuous.tendsto' 0 0 (map_zero p)).comp (zero_at_infty f)⟩
  let rest : (n : ℕ) → {h : C₀(X, F) // ‖h‖ ≤ δ n} := fun n => Nat.rec
    ⟨g, by simp [δ]⟩ (fun k h => ⟨h.1 - pm (next h.1 (δ k) (hδ k) h.2),
      norm_le_of_forall (hδ (k + 1)).le fun x => by
        have he : δ (k + 1) = δ k / 2 := by simp [δ, pow_succ, div_div]
        rw [he]
        exact hnext₂ h.1 (δ k) (hδ k) h.2 x⟩) n
  let u : ℕ → C₀(X, E) := fun n => next (rest n).1 (δ n) (hδ n) (rest n).2
  have hsum : Summable u := by
    refine Summable.of_norm_bounded (g := fun n => C * 2 * (‖g‖ + 1) * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_two).mul_left _) fun n => ?_
    refine (hnext₁ _ _ _ _).trans (le_of_eq ?_)
    simp only [δ, one_div, inv_pow]
    ring
  refine ⟨∑' n, u n, fun x => ?_⟩
  have htel : ∀ n, p ((∑ i ∈ Finset.range n, u i) x) = g x - (rest n).1 x := by
    intro n
    induction n with
    | zero => simp [rest]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      show p ((∑ i ∈ Finset.range n, u i) x + u n x) = g x - ((rest n).1 x - p (u n x))
      rw [map_add, ih]
      abel
  have hev : Continuous fun f : C₀(X, E) => f x :=
    (continuous_eval_const x : Continuous fun f : BoundedContinuousFunction X E => f x).comp
      isometry_toBCF.continuous
  have hlim₁ : Tendsto (fun n => p ((∑ i ∈ Finset.range n, u i) x)) atTop
      (nhds (p ((∑' n, u n) x))) :=
    ((p.continuous.comp hev).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have hlim₂ : Tendsto (fun n => g x - (rest n).1 x) atTop (nhds (g x)) := by
    have h0 : Tendsto (fun n => (rest n).1 x) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ((rest n).1.norm_apply_le_norm x).trans (rest n).2) ?_
      simpa [δ, div_eq_mul_inv, one_div, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (‖g‖ + 1)
    simpa using tendsto_const_nhds.sub h0
  simp only [htel] at hlim₁
  exact tendsto_nhds_unique hlim₁ hlim₂

end ZeroAtInftyContinuousMap
