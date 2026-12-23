/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.Reidemeister.Smooth.StaticSmall

/-!
# General position of plane paths with fixed ends

Finitely many smooth plane curves are moved by a change that is small in `C¹` on the unit interval
and vanishes to second order at its ends: they become immersed and cross themselves and each other
transversally at inner parameters.  A straight end that points into a planar surface stays inside.

## Main results

* `GoldmanTuraev.exists_small_generic_paths`
* `GoldmanTuraev.PlanarSurface.IsInward`
-/

open Filter Metric Set Topology MeasureTheory
open scoped ContDiff
open Diagram (planeDet)
open Reidemeister.Smooth (pertField staticPert)

noncomputable section

namespace GoldmanTuraev

/-- **General position with fixed ends.** -/
theorem exists_small_generic_paths {ι : Type*} [Finite ι] {σ : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ∀ i, ContDiff ℝ ∞ (σ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ι → ℝ → EuclideanSpace ℝ (Fin 2), (∀ i, ContDiff ℝ ∞ (c i)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖c i t - σ i t‖ ≤ ε * (t * (1 - t))) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (c i) t - deriv (σ i) t‖ ≤ ε * (t * (1 - t))) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, deriv (c i) t ≠ 0) ∧
      ∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (i = j → s ≠ t) → c i s = c j t →
        planeDet (deriv (c i) s) (deriv (c j) t) ≠ 0 := by
  obtain ⟨S, D, hS, hD⟩ : ∃ S D : ℕ, 42 < S ∧ 23 ≤ D := ⟨43, 23, by norm_num, le_rfl⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  -- disjoint lines of space
  let G : ι → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => !₂[t, f i, 0]
  have hG : ∀ i, ContDiff ℝ ∞ (G i) := fun i => contDiff_euclidean.2 fun k => by
    fin_cases k <;> simp [G] <;> fun_prop
  have hGd : ∀ i t, deriv (G i) t ≠ 0 := fun i t h0 => by
    have h1 : HasDerivAt (fun u => G i u 0) (deriv (G i) t 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (((hG i).differentiable (by simp)).differentiableAt.hasDerivAt)
    rw [h0] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  have hGne : ∀ {i j s t}, (i = j → s ≠ t) → G i s ≠ G j t := fun {i j s t} h e => by
    have e0 : s = t := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e1 : (f i : ℝ) = f j := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    exact h (hf (Nat.cast_injective e1)) e0
  let θ : ℝ → ℝ := fun t => (t * (1 - t)) ^ 2
  have hθ : ContDiff ℝ ∞ θ := by fun_prop
  have hθd : ∀ t, HasDerivAt θ (2 * (t * (1 - t)) * (1 - 2 * t)) t := fun t => by
    have h := (((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)).fun_pow 2)
    exact h.congr_deriv (by ring)
  obtain ⟨Q, hQeq, hQ⟩ : ∃ Q : ι → (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ →
      EuclideanSpace ℝ (Fin 2),
      (∀ i b t, Q i (b, t) = pertField S D b (G i t)) ∧ ∀ i, ContDiff ℝ ∞ (Q i) :=
    ⟨_, fun _ _ _ => rfl, fun i => (Reidemeister.Smooth.contDiff_pertField S D).comp
      ((contDiff_fst (𝕜 := ℝ)).prodMk ((hG i).comp (contDiff_snd (𝕜 := ℝ))))⟩
  have hQd : ∀ i b t, HasDerivAt (fun u => Q i (b, u)) (fderiv ℝ (Q i) (b, t) (0, 1)) t :=
    fun i b t => (((hQ i).differentiable (by simp)) (b, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t b).prodMk (hasDerivAt_id t))
  have hQ0 : ∀ i t, Q i (0, t) = 0 := fun i t =>
    (hQeq i 0 t).trans (Reidemeister.Smooth.pertField_zero _ _ _)
  have hd0 : ∀ i t, fderiv ℝ (Q i) (0, t) (0, 1) = 0 := fun i t =>
    (hQd i 0 t).unique ((hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq
      (Eventually.of_forall (hQ0 i)))
  -- small coefficients give a small change
  have hsm : ∀ {h : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ →
      EuclideanSpace ℝ (Fin 2)}, Continuous h → (∀ t, h (0, t) = 0) →
      ∀ᶠ b in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
        ∀ t ∈ Icc (0 : ℝ) 1, ‖h (b, t)‖ < ε / 4 := fun {h} hc h0 =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hc.norm.tendsto' _ 0 (by rw [h0, norm_zero])).eventually_lt_const (by positivity)
  have hsmall : ∀ᶠ b in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ i,
      (∀ t ∈ Icc (0 : ℝ) 1, ‖Q i (b, t)‖ < ε / 4) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (Q i) (b, t) (0, 1)‖ < ε / 4 := by
    refine eventually_all.2 fun i => ?_
    have h1 := hsm (h := Q i) (hQ i).continuous (hQ0 i)
    have h2 := hsm (h := fun z => fderiv ℝ (Q i) z (0, 1))
      (((hQ i).continuous_fderiv (by simp)).clm_apply continuous_const) (hd0 i)
    exact h1.and h2
  obtain ⟨b, hb, hreg1, hreg2, -⟩ :=
    Reidemeister.Smooth.exists_and_of_eventually_of_ae Measure.addHaar _ hsmall
      (Reidemeister.Smooth.ae_regular_staticPert (θ := fun _ => θ) (G := G) (σ := σ) hS hD
        (fun _ => hθ) hG hσ Measure.addHaar)
  have hval : ∀ i, staticPert S D (fun _ => θ) G σ b i = fun t => σ i t + θ t • Q i (b, t) :=
    fun i => funext fun t => by simp [staticPert, hQeq]
  simp only [hval] at hreg1 hreg2
  have hθne : ∀ t ∈ Ioo (0 : ℝ) 1, θ t ≠ 0 := fun t ht =>
    pow_ne_zero 2 (mul_pos ht.1 (sub_pos.2 ht.2)).ne'
  refine ⟨fun i t => σ i t + θ t • Q i (b, t),
    fun i => (hσ i).add (hθ.smul ((hQ i).comp (contDiff_const.prodMk contDiff_id))),
    fun i t ht => ?_, fun i t ht => ?_, fun i t ht => hreg1 i t (hθne t ht) (hGd i t),
    fun i j s hs t ht h e => hreg2 i j s t (hθne s hs) (hθne t ht) (hGd i s) (hGd j t) (hGne h) e⟩
  · have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have h1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2 := mul_le_mul_of_nonneg_left ((hb i).1 t ht).le (sq_nonneg (t * (1 - t)))
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have h1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have hd : HasDerivAt (fun u => σ i u + θ u • Q i (b, u)) (deriv (σ i) t +
        (θ t • fderiv ℝ (Q i) (b, t) (0, 1) + (2 * (t * (1 - t)) * (1 - 2 * t)) • Q i (b, t))) t :=
      ((hσ i).differentiable (by simp)).differentiableAt.hasDerivAt.fun_add
        ((hθd t).fun_smul (hQd i b t))
    rw [hd.deriv, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (t * (1 - t)))]
    have h2 : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h3 := mul_le_mul_of_nonneg_left ((hb i).2 t ht).le (sq_nonneg (t * (1 - t)))
    have h4 : 2 * (t * (1 - t)) * |1 - 2 * t| * ‖Q i (b, t)‖ ≤ 2 * (t * (1 - t)) * (ε / 4) :=
      mul_le_mul (mul_le_of_le_one_right (by positivity) h2) ((hb i).1 t ht).le (norm_nonneg _)
        (by positivity)
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

end GoldmanTuraev

end
