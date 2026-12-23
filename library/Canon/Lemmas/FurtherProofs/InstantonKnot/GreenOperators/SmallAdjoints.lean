/-
Vectors that are small for an operator.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Adjoints of small maps

Lemmas only.  A bounded map between Hilbert spaces that is small on the smooth vectors need not have
a small adjoint.  Its adjoint is small at a vector if the products with the values of the map are
bounded by a weaker norm, up to a small rest.  The weaker norm is here given by a bounded operator,
such as a Green operator, and the smooth vectors are the values of its adjoint.

## Main result

* `FurtherProofs.InstantonKnot.norm_le_of_abs_inner_le`: the estimate.
-/

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- **Adjoints of small maps.** The vector `e`, a value of the adjoint, is small if `R e` is small,
and if its products with the vectors `f + B f` are bounded by `R f`, up to a small multiple of `f`.
Here `B` is any operator that is bounded by one half. -/
theorem norm_le_of_abs_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {R B : H →L[ℝ] H} {e : H} {K η ε : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hB : ∀ f, ‖B f‖ ≤ ‖f‖ / 2) (h : ∀ f, |⟪e, f + B f⟫| ≤ K * ‖R f‖ + η * ‖f‖) (hR : ‖R e‖ ≤ ε) :
    ‖e‖ ≤ 3 * (η + √(K * ε)) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hR
  -- it suffices to treat a positive number `η`
  suffices h1 : ∀ η > 0, (∀ f, |⟪e, f + B f⟫| ≤ K * ‖R f‖ + η * ‖f‖) →
      ‖e‖ ≤ 3 * (η + √(K * ε)) by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    linarith [h1 (η + δ / 3) (by positivity) fun f => (h f).trans
      (by linarith [mul_nonneg hδ.le (norm_nonneg f)])]
  clear h hη η
  intro η hη h
  -- the vector that represents `w ↦ ⟪e, w + B w⟫` in the inner product of the right side
  let F : H →L[ℝ] H →L[ℝ] ℝ :=
    K ^ 2 • (innerSL ℝ).bilinearComp R R + η ^ 2 • innerSL ℝ
  have hF (v w : H) : F v w = K ^ 2 * ⟪R v, R w⟫ + η ^ 2 * ⟪v, w⟫ := rfl
  have hc : IsCoercive F := ⟨η ^ 2, by positivity, fun v => by
    rw [hF, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg (sq_nonneg K) (sq_nonneg ‖R v‖)]⟩
  obtain ⟨x, hx⟩ : ∃ x, ∀ w, ⟪e, w + B w⟫ = K ^ 2 * ⟪R x, R w⟫ + η ^ 2 * ⟪x, w⟫ :=
    ⟨hc.continuousLinearEquivOfBilin.symm (e + adjoint B e), fun w => by
      rw [← hF, ← hc.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
        inner_add_right, inner_add_left, adjoint_inner_left B]⟩
  have h1 := hx x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 := (le_abs_self _).trans (h x)
  have h3 := (real_inner_le_norm (R x) (R e)).trans
    (mul_le_mul_of_nonneg_left hR (norm_nonneg (R x)))
  have h4 := hx e
  rw [inner_add_right, real_inner_self_eq_norm_sq] at h4
  have hBe : -(‖e‖ * (‖e‖ / 2)) ≤ ⟪e, B e⟫ := (neg_le_neg
    (mul_le_mul_of_nonneg_left (hB e) (norm_nonneg e))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm e (B e)))
  set a := K * ‖R x‖
  set b := η * ‖x‖
  have ha1 : a ≤ 5 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have hb1 : b ≤ 5 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  set P := K * ε
  have hP : 0 ≤ P := by positivity
  have h5 : ‖e‖ ^ 2 / 2 ≤ P * a + η * b * ‖e‖ := by
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
    have h7 := mul_le_mul_of_nonneg_left (real_inner_le_norm x e) (sq_nonneg η)
    calc _ ≤ K ^ 2 * (‖R x‖ * ε) + η ^ 2 * (‖x‖ * ‖e‖) := by linarith
      _ = _ := by ring
  by_contra! h6
  have h7 := Real.sq_sqrt hP
  have h8 := Real.sqrt_nonneg P
  have h9 := mul_le_mul_of_nonneg_left ha1 hP
  have h10 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hη.le (norm_nonneg e))
  nlinarith

end FurtherProofs.InstantonKnot
