/-
Green operators with large terms which move slowly.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Continuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticInverse

/-!
# Large terms which move slowly

Let static operators with terms `w t` have almost the inverse `G'`, and let the terms move slowly.
Then the operator with these terms over the line is invertible, and its inverse is almost the Green
operator of `G'`, however large the terms are.

## Main definition

* `FurtherProofs.InstantonKnot.IsSlowTerm`: the terms `w`, with the derivatives `w'`.

## Main results

* `FurtherProofs.InstantonKnot.isTimeDeriv_timeGreen`: the values of Green operators have
  derivatives in the time.
* `FurtherProofs.InstantonKnot.IsSlowTerm.norm_sub_timeGreen_le`: the inverse.
* `FurtherProofs.InstantonKnot.isInvertible_of_isSlowTerm`: the operators are invertible.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G G' : H →L[ℝ] H}

section Static

variable [CompleteSpace H] (hG : G.toLinearMap.IsSymmetric)

include hG

/-- The values of Green operators have **derivatives in the time**. -/
theorem isTimeDeriv_timeGreen (x : SquarePaths H) :
    IsTimeDeriv (timeGreen G x) (x - staticInverse G x) := by
  refine induction_staticMap hG (P := fun x => IsTimeDeriv (timeGreen G x) (x - staticInverse G x))
    (isClosed_timeGraph.preimage (f := fun x => (timeGreen G x, x - staticInverse G x))
      (by fun_prop)) (fun x x' h => ?_) x
  rw [timeGreen_apply hG, h.staticInverse_eq hG, add_sub_cancel_left]
  exact h.compLpL G

/-- The derivative in the time is orthogonal to the values of the static operator. -/
theorem inner_sub_staticInverse (x : SquarePaths H) :
    ⟪x - staticInverse G x, staticInverse G x⟫ = 0 := by
  refine induction_staticMap hG (P := fun x => ⟪x - staticInverse G x, staticInverse G x⟫ = 0)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' h => ?_) x
  rw [h.staticInverse_eq hG, add_sub_cancel_left]
  have h1 := h.inner_add (h.compLpL G)
  rw [← inner_compLpL hG x x', real_inner_comm] at h1
  rw [inner_compLpL hG]
  linarith

end Static

/-- The terms `w` are symmetric and move slowly, with the derivatives `w'`, and the static operators
with these terms have inverses within `ε` of `G'`. -/
structure IsSlowTerm (G G' : H →L[ℝ] H) (C ε : ℝ) (w w' : ℝ →ᵇ H →L[ℝ] H) : Prop where
  hasDerivAt (t : ℝ) : HasDerivAt w (w' t) t
  isSymmetric (t : ℝ) : (w t).toLinearMap.IsSymmetric
  abs_inner_le (t : ℝ) (y : H) :
    2 * |⟪G y, w' t (G y)⟫| ≤ ‖y + w t (G y)‖ ^ 2 + (C * ‖G y‖) ^ 2
  norm_sub_le (t : ℝ) (y : H) : ‖G y - G' (y + w t (G y))‖ ≤ ε * ‖y + w t (G y)‖

variable {C ε : ℝ} {w w' : ℝ →ᵇ H →L[ℝ] H}

/-- Symmetric terms are symmetric. -/
private theorem inner_fibreMul (hw : ∀ t, (w t).toLinearMap.IsSymmetric) (x y : SquarePaths H) :
    ⟪fibreMul volume 2 w x, y⟫ = ⟪x, fibreMul volume 2 w y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul w x, coeFn_fibreMul w y] with t h1 h2
  rw [h1, h2]
  exact hw t _ _

private theorem norm_sq_eq (x : SquarePaths H) : ‖x‖ ^ 2 = ∫ t, ‖x t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem integrable_norm_sq (x : SquarePaths H) : Integrable fun t => ‖x t‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) x x

variable [CompleteSpace H]

/-- **The energy** of the equation with slow terms, in both directions of the time. -/
theorem IsSlowTerm.norm_sq_add_le (h : IsSlowTerm G G' C ε w w') (hG : G.toLinearMap.IsSymmetric)
    {u u' y : SquarePaths H} (hu : IsTimeDeriv u u') (hy : G.compLpL 2 volume y = u) {σ : ℝ}
    (hσ : σ * σ = 1) : 2 * ‖u'‖ ^ 2 + ‖y + fibreMul volume 2 w u‖ ^ 2 ≤
      2 * ‖σ • u' + (y + fibreMul volume 2 w u)‖ ^ 2 + (C * ‖u‖) ^ 2 := by
  have h2 := hu.inner_add (hu.fibreMul h.hasDerivAt)
  rw [inner_add_right, ← inner_fibreMul h.isSymmetric, real_inner_comm] at h2
  have h4 : 2 * |⟪u, fibreMul volume 2 w' u⟫| ≤
      ‖y + fibreMul volume 2 w u‖ ^ 2 + (C * ‖u‖) ^ 2 := by
    have h5 : ∀ᵐ t, 2 * |⟪u t, fibreMul volume 2 w' u t⟫| ≤
        ‖(y + fibreMul volume 2 w u : SquarePaths H) t‖ ^ 2 + C ^ 2 * ‖u t‖ ^ 2 := by
      filter_upwards [coeFn_fibreMul w' u, coeFn_fibreMul w u,
        Lp.coeFn_add y (fibreMul volume 2 w u),
        (hy ▸ G.coeFn_compLpL (p := 2) y : u =ᵐ[volume] _)] with t h5 h6 h7 h8
      rw [h5, h7, Pi.add_apply, h6, h8, ← mul_pow]
      exact h.abs_inner_le t (y t)
    rw [L2.inner_def, norm_sq_eq, mul_pow, norm_sq_eq u, ← integral_const_mul (C ^ 2),
      ← integral_add (integrable_norm_sq _) ((integrable_norm_sq _).const_mul _)]
    refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) zero_le_two).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae ((L2.integrable_inner _ _).abs.const_mul _)
      ((integrable_norm_sq _).add ((integrable_norm_sq _).const_mul _)) h5
  have h5 : ⟪u', y⟫ = 0 := by
    have h6 := isTimeDeriv_timeGreen hG (u' + y)
    rw [hu.timeGreen_eq hG hy] at h6
    have h7 := inner_sub_staticInverse hG (u' + y)
    have h8 : staticInverse G (u' + y) = y := by
      have h9 := HasDerivAt.unique hu h6
      rwa [eq_sub_iff_add_eq, add_right_inj] at h9
    rwa [h8, add_sub_cancel_right] at h7
  have h6 := neg_abs_le ⟪u, fibreMul volume 2 w' u⟫
  have h7 := le_abs_self ⟪u, fibreMul volume 2 w' u⟫
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · rw [one_smul, norm_add_sq_real u', inner_add_right, h5]
    nlinarith
  · rw [neg_one_smul, norm_add_sq_real (-u'), norm_neg, inner_neg_left, inner_add_right, h5]
    nlinarith

/-- Solutions are near the values of `G'`, in both directions of the time. -/
theorem IsSlowTerm.norm_sub_compLpL_le (h : IsSlowTerm G G' C ε w w')
    (hG : G.toLinearMap.IsSymmetric) (hC : 0 ≤ C) (hε : 0 ≤ ε) {u u' y : SquarePaths H}
    (hu : IsTimeDeriv u u') (hy : G.compLpL 2 volume y = u) {σ : ℝ} (hσ : σ * σ = 1) :
    ‖u - G'.compLpL 2 volume (y + fibreMul volume 2 w u)‖ ≤
      ε * (2 * ‖σ • u' + (y + fibreMul volume 2 w u)‖ + C * ‖u‖) := by
  have h1 := h.norm_sq_add_le hG hu hy hσ
  set z := y + fibreMul volume 2 w u with hz
  have h5 : ‖u - G'.compLpL 2 volume z‖ ≤ ε * ‖z‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub u (G'.compLpL 2 volume z), G'.coeFn_compLpL (p := 2) z,
      coeFn_fibreMul w u, Lp.coeFn_add y (fibreMul volume 2 w u),
      (hy ▸ G.coeFn_compLpL (p := 2) y : u =ᵐ[volume] _)] with t h5 h6 h7 h8 h9
    rw [h5, Pi.sub_apply, h6, h8, Pi.add_apply, h7, h9]
    exact h.norm_sub_le t (y t)
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ hε)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h6 : 0 ≤ ‖σ • u' + z‖ * (C * ‖u‖) := by positivity
  nlinarith [sq_nonneg ‖u'‖, sq_nonneg ‖σ • u' + z‖]

private theorem IsSlowTerm.norm_sub_le_add (h : IsSlowTerm G G' C ε w w')
    (hG : G.toLinearMap.IsSymmetric) (hG' : G'.toLinearMap.IsSymmetric) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (x : SquarePaths H) : ‖timeGreen G x - timeGreen G' (greenOperator (timeGreen G) w x)‖ ≤
      ε * (2 * ‖greenOperator (timeGreen G) w x‖ + C * ‖timeGreen G x‖) := by
  have h0 := isTimeDeriv_timeGreen hG x
  have h1 := h.norm_sub_compLpL_le hG hC hε h0 (timeGreen_apply hG x).symm (one_mul 1)
  have h2 := h0.staticInverse_eq hG'
  set u := timeGreen G x with hu
  set y := staticInverse G x with hy
  set z := y + fibreMul volume 2 w u with hz
  have h3 : greenOperator (timeGreen G) w x = (x - y) + z := by
    rw [hz, ← add_assoc, sub_add_cancel]
    rfl
  rw [one_smul, ← h3] at h1
  have h4 : u - timeGreen G' (greenOperator (timeGreen G) w x) =
      staticInverse G' (u - G'.compLpL 2 volume z) := by
    rw [timeGreen, ContinuousLinearMap.comp_apply, h3, map_add]
    nth_rw 1 [← h2]
    rw [← map_sub, add_comm (G'.compLpL 2 volume (x - y)), add_sub_add_right_eq_sub]
  rw [h4]
  exact (norm_staticInverse_apply_le hG' _).trans h1

/-- Slow terms do not make solutions large. -/
theorem IsSlowTerm.norm_timeGreen_le (h : IsSlowTerm G G' C ε w w')
    (hG : G.toLinearMap.IsSymmetric) (hG' : G'.toLinearMap.IsSymmetric) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hεC : 2 * (ε * C) ≤ 1) (x : SquarePaths H) :
    ‖timeGreen G x‖ ≤ (2 * ‖G'‖ + 4 * ε) * ‖greenOperator (timeGreen G) w x‖ := by
  have h1 := h.norm_sub_le_add hG hG' hC hε x
  set f := greenOperator (timeGreen G) w x
  have h2 := norm_timeGreen_apply_le hG' f
  have h3 := norm_le_norm_add_norm_sub' (timeGreen G x) (timeGreen G' f)
  have h4 := mul_le_mul_of_nonneg_right hεC (norm_nonneg (timeGreen G x))
  nlinarith

/-- **The inverse** with slow terms is almost the Green operator of `G'`. -/
theorem IsSlowTerm.norm_sub_timeGreen_le (h : IsSlowTerm G G' C ε w w')
    (hG : G.toLinearMap.IsSymmetric) (hG' : G'.toLinearMap.IsSymmetric) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hεC : 2 * (ε * C) ≤ 1) (x : SquarePaths H) :
    ‖timeGreen G x - timeGreen G' (greenOperator (timeGreen G) w x)‖ ≤
      ε * (4 + 2 * C * ‖G'‖) * ‖greenOperator (timeGreen G) w x‖ := by
  have h1 := h.norm_sub_le_add hG hG' hC hε x
  have h2 := h.norm_timeGreen_le hG hG' hC hε hεC x
  set f := greenOperator (timeGreen G) w x
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  have h4 := mul_le_mul_of_nonneg_right hεC (norm_nonneg f)
  nlinarith

/-- **Operators with slow terms are invertible.** -/
theorem isInvertible_of_isSlowTerm (hG : G.toLinearMap.IsSymmetric)
    (hG' : G'.toLinearMap.IsSymmetric) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hεC : 2 * (ε * C) ≤ 1)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsSlowTerm G G' C ε (τ • w) (τ • w')) :
    (greenOperator (timeGreen G) w).IsInvertible := by
  have h1 := MonopoleFloer.isInvertible_add_smul (S := .id ℝ (SquarePaths H))
    (P := fibreMul volume 2 w ∘L timeGreen G) (T := ⊤) (C := ‖w‖ * (2 * ‖G'‖ + 4 * ε)) (z := 1)
    ⟨.refl ℝ _, rfl⟩ (fun x => subset_closure ⟨_, trivial, rfl⟩) (fun τ hτ x _ => ?_) (by simp)
  · rwa [one_smul] at h1
  · have h2 := (h τ hτ).norm_timeGreen_le hG hG' hC hε hεC x
    have h3 : greenOperator (timeGreen G) (τ • w) =
        .id ℝ (SquarePaths H) + τ • (fibreMul volume 2 w ∘L timeGreen G) := by
      rw [greenOperator, map_smul, ContinuousLinearMap.smul_comp]
    rw [h3] at h2
    rw [mul_assoc]
    exact (norm_fibreMul_le w.norm_coe_le_norm _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg w))

end FurtherProofs.InstantonKnot
