/-
The adjoints of operators over a line which are given by bounded operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Basic

/-!
# Adjoint Green operators

The adjoint of a Green operator is a Green operator: it belongs to the formal adjoint of the
operator over the line.

## Main definition

* `FurtherProofs.InstantonKnot.adjointTerm b`: the adjoints of the terms `b`.

## Main results

* `FurtherProofs.InstantonKnot.adjoint_mem_approximable`: adjoints of limits of operators of
  finite rank.
* `FurtherProofs.InstantonKnot.IsGreen.adjoint`: **the adjoint of a Green operator.**
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace InnerProduct
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The adjoint of a limit of operators of finite rank is such a limit. -/
theorem adjoint_mem_approximable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} (hA : A ∈ approximable X Y) : adjoint A ∈ approximable Y X := by
  refine map_mem_closure (f := fun A : X →L[ℝ] Y => adjoint A) (by fun_prop) hA fun B hB => ?_
  have := mem_finiteRank_iff.1 hB
  have h1 : B.range.starProjection ∘L B = B := ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.2 ⟨x, rfl⟩
  have h2 := congrArg adjoint h1
  rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection _).adjoint_eq] at h2
  refine (congrArg (· ∈ finiteRank Y X) h2).mp (comp_mem_finiteRank _ (mem_finiteRank_iff.2 ?_))
  rwa [Submodule.range_starProjection]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- The adjoints of the terms `b`. -/
def adjointTerm (b : ℝ →ᵇ H →L[ℝ] H) : ℝ →ᵇ H →L[ℝ] H :=
  b.comp _ (adjoint (𝕜 := ℝ) (E := H) (F := H)).lipschitz

theorem adjointTerm_const (β : H →L[ℝ] H) : adjointTerm (.const ℝ β) = .const ℝ (adjoint β) :=
  BoundedContinuousFunction.ext fun _ => rfl

theorem adjoint_fibreMul (b : ℝ →ᵇ H →L[ℝ] H) :
    adjoint (fibreMul volume 2 b) = fibreMul volume 2 (adjointTerm b) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul (adjointTerm b) f, coeFn_fibreMul b g] with t h1 h2
  rw [h1, h2]
  exact ContinuousLinearMap.adjoint_inner_left (b t) (g t) (f t)

private theorem adjoint_cutPath {θ θ' : ℝ →ᵇ ℝ} {c c' : ℝ} (h : ∀ t, θ' (t + c) = θ t)
    (hc : c' = -c) : adjoint (cutPath (H := H) θ c) = cutPath θ' c' := by
  subst hc
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [real_inner_comm, ← inner_cutPath h, real_inner_comm]

omit [CompleteSpace H] in
/-- A Green operator is compact on paths in bounded intervals. -/
private theorem IsGreen.comp_cutPath_mem_approximable (hR : IsGreen R) {θ : ℝ →ᵇ ℝ}
    (hθ : HasCompactSupport θ) :
    R ∘L cutPath θ 0 ∈ approximable (SquarePaths H) (SquarePaths H) := by
  obtain ⟨C, hC⟩ := hR.exists_norm_sub_le
  obtain ⟨r, -, hr⟩ := hθ.exists_pos_le_norm
  refine (Submodule.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have h0 := neckSlope_nonneg
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, |C| * (2 * δ * neckSlope) * ‖cutPath (H := H) θ 0‖ < ε := by
    refine ⟨ε / (2 * |C| * neckSlope * ‖cutPath (H := H) θ 0‖ + 1), by positivity, ?_⟩
    refine (lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2
      (lt_add_one (2 * |C| * neckSlope * ‖cutPath (H := H) θ 0‖)))))
    ring
  let χ : ℝ →ᵇ ℝ := neckPath δ (-(δ * r) - 1 / 2) * neckPath (-δ) (-(δ * r) - 1 / 2)
  have h2 (t : ℝ) : χ t = neckLeft (δ * (t - r) - 1 / 2) * neckLeft (δ * (-t - r) - 1 / 2) := by
    refine congrArg₂ (· * ·) (congrArg neckLeft ?_) (congrArg neckLeft ?_) <;> ring
  have h3 (t : ℝ) (ht : |t| ≤ r) : χ t = 1 := by
    have h4 := abs_le.1 ht
    rw [h2, neckLeft_eq_one (by nlinarith), neckLeft_eq_one (by nlinarith), one_mul]
  have h4 : HasCompactSupport χ :=
    .intro (isCompact_Icc (a := -(r + 1 / δ)) (b := r + 1 / δ)) fun t ht => by
      have h5 : r + 1 / δ < |t| := not_le.1 fun h5 => ht (abs_le.1 h5)
      have h6 : 1 ≤ δ * (|t| - r) := by
        rw [← div_le_iff₀' hδ]
        linarith
      rw [h2]
      rcases abs_choice t with h7 | h7 <;> rw [h7] at h6
      · rw [neckLeft_eq_zero (by linarith), zero_mul]
      · rw [neckLeft_eq_zero (t := δ * (-t - r) - 1 / 2) (by linarith), mul_zero]
  have h5 (t : ℝ) : |deriv χ t| ≤ 2 * δ * neckSlope := by
    have h6 := ((contDiff_neckPath δ (-(δ * r) - 1 / 2)).differentiable (by simp) t).hasDerivAt.mul
      ((contDiff_neckPath (-δ) (-(δ * r) - 1 / 2)).differentiable (by simp) t).hasDerivAt
    have h7 := mul_le_mul (abs_deriv_neckPath_le δ (-(δ * r) - 1 / 2) t)
      (abs_neckPath_le (-δ) (-(δ * r) - 1 / 2) t) (abs_nonneg _) (by positivity)
    have h8 := mul_le_mul (abs_neckPath_le δ (-(δ * r) - 1 / 2) t)
      (abs_deriv_neckPath_le (-δ) (-(δ * r) - 1 / 2) t) (abs_nonneg _) zero_le_one
    rw [abs_neg, abs_of_pos hδ] at *
    refine (congrArg abs h6.deriv).trans_le ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    linarith
  refine ⟨cutPath χ 0 ∘L R ∘L cutPath θ 0,
    mem_approximable_comp (hR.mem_approximable h4) (cutPath θ 0), ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_).trans_lt h1
  have h6 : cutPath χ 0 (cutPath θ 0 f) = cutPath θ 0 f := by
    refine cutPath_cutPath (fun t => ?_) (add_zero 0) f
    rw [add_zero]
    rcases le_total r |t| with h7 | h7
    · rw [hr t h7, mul_zero]
    · rw [h3 t h7, one_mul]
  have h7 := hC χ 0 _ ((contDiff_neckPath _ _).mul (contDiff_neckPath _ _)) (fun t => ?_) h5
    (cutPath θ 0 f)
  · rw [h6] at h7
    refine h7.trans ((mul_le_mul ?_ ((cutPath θ 0).le_opNorm f) (norm_nonneg _)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  · exact (abs_mul _ _).trans_le (mul_le_one₀ (abs_neckPath_le _ _ t) (abs_nonneg _)
      (abs_neckPath_le _ _ t))

/-- **The adjoint of a Green operator** is a Green operator. -/
theorem IsGreen.adjoint (h : IsGreen R) : IsGreen (ContinuousLinearMap.adjoint R) where
  exists_norm_sub_le := by
    obtain ⟨C, hC⟩ := h.exists_norm_sub_le
    refine ⟨max C 0, fun θ c s hθ h1 hs f => ?_⟩
    let θ' : ℝ →ᵇ ℝ := θ.compContinuous ⟨(· + -c), by fun_prop⟩
    have h2 (t : ℝ) : θ' (t + c) = θ t := congrArg θ (add_neg_cancel_right t c)
    have h3 (t : ℝ) : θ (t + -c) = θ' t := rfl
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
    have h4 : ‖cutPath θ' (-c) ∘L R - R ∘L cutPath θ' (-c)‖ ≤ max C 0 * s := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      refine (norm_sub_rev _ _).trans_le ((hC θ' (-c) s (hθ.comp (f := fun t : ℝ => t + -c)
        (by fun_prop)) (fun t => h1 _) (fun t => ?_) g).trans ?_)
      · exact (congrArg abs (deriv_comp_add_const θ (-c) t)).trans_le (hs _)
      · gcongr
        exact le_max_left C 0
    have h5 := congrArg (fun A => A f) (map_sub ContinuousLinearMap.adjoint
      (cutPath θ' (-c) ∘L R) (R ∘L cutPath θ' (-c)))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_cutPath (θ' := θ) (c' := c) (fun t => h3 t) (neg_neg c).symm] at h5
    refine (congrArg norm h5).ge.trans ?_
    refine (ContinuousLinearMap.le_opNorm _ f).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg f)
  mem_approximable {θ} hθ := by
    have h1 := adjoint_mem_approximable (h.comp_cutPath_mem_approximable hθ)
    rwa [ContinuousLinearMap.adjoint_comp, adjoint_cutPath (θ' := θ) (c' := 0)
      (fun t => by rw [add_zero]) neg_zero.symm] at h1

end FurtherProofs.InstantonKnot
