/-
Connection forms with bounded covariant derivatives of the curvature.
-/
import Canon.Lemmas.Gauge.RadialGauge.Bounds
import Canon.Lemmas.FurtherProofs.PropertyP.Local.RadialGauge
import Mathlib.Data.Set.Finite.List

/-!
# Connection forms with bounded derivatives

A connection form on a ball has bounded derivatives of all orders after a change of gauge, if the
covariant derivatives of all orders of its curvature are bounded.

## Main definition

* `FurtherProofs.InstantonKnot.iteratedCovDeriv`: iterated covariant derivatives.

## Main result

* `FurtherProofs.InstantonKnot.exists_gaugeForm_bounded`: the change of gauge.
-/

open Set Metric Filter Topology Module
open Gauge.RadialGauge
open FurtherProofs.PropertyP.Local (formCurvature gaugeForm gaugeForm_apply)
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariant derivatives of the function `f` along the vectors of a list, for the connection
with the potential `A`. -/
def iteratedCovDeriv (A : E → E →L[ℝ] ℍ[ℝ]) (f : E → ℍ[ℝ]) : List E → E → ℍ[ℝ]
  | [] => f
  | v :: l => fun x => fderiv ℝ (iteratedCovDeriv A f l) x v + ⁅A x v, iteratedCovDeriv A f l x⁆

variable {A : E → E →L[ℝ] ℍ[ℝ]} {f : E → ℍ[ℝ]} {U : Set E}

theorem contDiffOn_iteratedCovDeriv (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hf : ContDiffOn ℝ ∞ f U) (l : List E) : ContDiffOn ℝ ∞ (iteratedCovDeriv A f l) U := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    have h1 : ContDiffOn ℝ ∞ (fun x => A x v) U := hA.clm_apply contDiffOn_const
    exact ((ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).add
      ((h1.mul ih).sub (ih.mul h1))

theorem contDiffOn_formCurvature (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (v w : E) :
    ContDiffOn ℝ ∞ (fun x => formCurvature A x v w) U := by
  have h1 (v : E) : ContDiffOn ℝ ∞ (fun x => A x v) U := hA.clm_apply contDiffOn_const
  have h2 (v w : E) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ A x v w) U :=
    ((hA.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact ((h2 v w).sub (h2 w v)).add (((h1 v).mul (h1 w)).sub ((h1 w).mul (h1 v)))

variable [FiniteDimensional ℝ E] {c : E} {R : ℝ}

/-- **Forms with bounded derivatives.** -/
theorem exists_gaugeForm_bounded (hA : ContDiffOn ℝ ∞ A (ball c R))
    (h0 : ∀ x ∈ ball c R, ∀ v, (A x v).re = 0)
    (hF : ∀ v w l, ∃ C, ∀ x ∈ ball c R,
      ‖iteratedCovDeriv A (fun y => formCurvature A y v w) l x‖ ≤ C) :
    ∃ u : E → ℍ[ℝ], ContDiffOn ℝ ∞ u (ball c R) ∧ (∀ x ∈ ball c R, ‖u x‖ = 1) ∧
      ∀ k, ∃ C, ∀ x ∈ ball c R, ‖iteratedFDeriv ℝ k (gaugeForm u A) x‖ ≤ C := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  let b := finBasis ℝ E
  let κ := Fin (finrank ℝ E)
  choose C hC using hF
  -- the curvature and its covariant derivatives
  let T (i : κ × κ × List κ) : E → ℍ[ℝ] :=
    iteratedCovDeriv A (fun y => formCurvature A y (b i.1) (b i.2.1)) (i.2.2.map b)
  have hM (m : ℕ) : ∃ K, ∀ i : κ × κ × List κ, i.2.2.length = m → ∀ x ∈ ball c R, ‖T i x‖ ≤ K := by
    have h1 : ((fun i : κ × κ × List κ => C (b i.1) (b i.2.1) (i.2.2.map b)) ''
        univ ×ˢ univ ×ˢ {l : List κ | l.length = m}).Finite :=
      (finite_univ.prod (finite_univ.prod (List.finite_length_eq κ m))).image _
    obtain ⟨K, hK⟩ := h1.bddAbove
    exact ⟨K, fun i hi x hx => (hC _ _ _ x hx).trans
      (hK (mem_image_of_mem _ ⟨mem_univ _, mem_univ _, hi⟩))⟩
  choose M hM using hM
  have hc {x : E} (hx : x ∈ ball (0 : E) R) : c + x ∈ ball c R := by
    simpa [mem_ball_iff_norm] using hx
  have hs : ContDiffOn ℝ ∞ (fun x => c + x) (ball 0 R) := contDiffOn_const.add contDiffOn_id
  have hA' (v : E) : ContDiffOn ℝ ∞ (fun x => A x v) (ball c R) := hA.clm_apply contDiffOn_const
  have hT (i) : ContDiffOn ℝ ∞ (T i) (ball c R) :=
    contDiffOn_iteratedCovDeriv isOpen_ball hA (contDiffOn_formCurvature isOpen_ball hA _ _) _
  obtain ⟨B, hB⟩ := exists_gauge_bounded (𝔸 := ℍ[ℝ]) b M R (κ × κ × List κ)
  have h1 (i : κ × κ × List κ) (e : κ) {x : E} (hx : x ∈ ball (0 : E) R) :
      fderiv ℝ (fun x => T i (c + x)) x (b e) + (A (c + x) (b e) * T i (c + x) -
        T i (c + x) * A (c + x) (b e)) = T (i.1, i.2.1, e :: i.2.2) (c + x) := by
    rw [fderiv_comp_add_left]
    rfl
  have h2 (p e : κ) {x : E} (hx : x ∈ ball (0 : E) R) :
      fderiv ℝ (fun x => A (c + x) (b e)) x (b p) - fderiv ℝ (fun x => A (c + x) (b p)) x (b e) +
        (A (c + x) (b p) * A (c + x) (b e) - A (c + x) (b e) * A (c + x) (b p)) =
          T (p, e, []) (c + x) := by
    have h3 (v w : E) : fderiv ℝ (fun x => A (c + x) v) x w = fderiv ℝ A (c + x) w v := by
      rw [fderiv_comp_add_left c (f := fun x => A x v)]
      have h4 := ((hA.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (hc hx))).hasFDerivAt.clm_apply (hasFDerivAt_const v (c + x))
      rw [h4.fderiv]
      simp
    rw [h3, h3]
    rfl
  obtain ⟨u, hu, hu1, hu2⟩ := hB R (fun e x => A (c + x) (b e)) (fun i x => T i (c + x))
    (fun i => i.2.2.length) (fun i e => (i.1, i.2.1, e :: i.2.2)) (fun p e => (p, e, [])) le_rfl
    (fun e => (hA' _).comp hs fun x => hc) (fun i => (hT i).comp hs fun x => hc)
    (fun e x hx => Quaternion.star_eq_neg.2 (h0 _ (hc hx) _)) (fun i e => rfl) (fun p e => rfl)
    (fun i e x => h1 i e) (fun p e x => h2 p e) (fun i x hx => hM _ i rfl _ (hc hx))
  have hd : ContDiffOn ℝ ∞ (fun x => x - c) (ball c R) := contDiffOn_id.sub contDiffOn_const
  have hd' {x : E} (hx : x ∈ ball c R) : x - c ∈ ball (0 : E) R := by
    rwa [mem_ball_zero_iff, ← mem_ball_iff_norm]
  have hn {x : E} (hx : x ∈ ball c R) : ‖u (x - c)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (hu1 _ (hd' hx))
  set a : κ → E → ℍ[ℝ] := fun e => transformed u (fun x => A (c + x) (b e)) (b e) with ha
  let L (e : κ) := ContinuousLinearMap.smulRightL ℝ E ℍ[ℝ] (coordL b e)
  have hg {x : E} (hx : x ∈ ball c R) : gaugeForm (fun x => u (x - c)) A x =
      ∑ e, L e (a e (x - c)) := by
    have h3 (v : E) : gaugeForm (fun x => u (x - c)) A x v =
        star (u (x - c)) * A x v * u (x - c) + star (u (x - c)) * fderiv ℝ u (x - c) v := by
      rw [gaugeForm_apply, fderiv_comp_sub, ← eq_inv_of_mul_eq_one_left
        (Unitary.mem_iff.1 (hu1 _ (hd' hx))).1]
    refine ContinuousLinearMap.coe_injective (b.ext fun e => ?_)
    simp [L, h3, ha, transformed, coordL, Finsupp.single_apply, Finset.sum_add_distrib]
  refine ⟨fun x => u (x - c), hu.comp hd fun x => hd', fun x => hn, fun k =>
    ⟨∑ e, ‖L e‖ * B k, fun x hx => ?_⟩⟩
  have h4 (e : κ) : ContDiffAt ℝ ∞ (fun y => a e (y - c)) x :=
    ContDiffAt.comp x (g := a e) ((hu2 _ (hd' hx)).2.2 e).1
      (hd.contDiffAt (isOpen_ball.mem_nhds hx))
  have h5 : gaugeForm (fun x => u (x - c)) A =ᶠ[𝓝 x] ∑ e, L e ∘ fun y => a e (y - c) :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
      rw [hg hy, Finset.sum_apply]
      rfl
  rw [(h5.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_sum_apply fun e _ =>
    ((L e).contDiff.contDiffAt.comp x (h4 e)).of_le (by exact_mod_cast le_top)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine ((L e).norm_iteratedFDeriv_comp_left (h4 e) (N := ∞) (by exact_mod_cast le_top)).trans
    (mul_le_mul_of_nonneg_left ?_ (L e).opNorm_nonneg)
  rw [iteratedFDeriv_comp_sub]
  exact ((hu2 _ (hd' hx)).2.2 e).2 k

end FurtherProofs.InstantonKnot
