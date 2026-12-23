/-
The inverse function theorem for maps whose derivatives split in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The inverse function theorem on long necks

On manifolds with longer and longer necks let nonlinear maps be given whose derivatives split in the
limit, into an invertible operator on the pieces.  If the maps are close to their derivatives on
small balls, uniformly, then they are invertible on a ball of a fixed radius.

## Main results

* `FurtherProofs.InstantonKnot.IsSplitting.of_sub`: operators which are close to operators that
  split.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_inverse`: the inverse function theorem.
-/

open Filter Topology Metric Set

namespace FurtherProofs.InstantonKnot

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {P : ∀ i, Pieces (E i) (F i) E' F'} {T T' : ∀ i, E i →L[ℝ] F i} {S : E' →L[ℝ] F'}

/-- **Operators which are close to operators that split** in the limit split as well. -/
theorem IsSplitting.of_sub (hT : IsSplitting l P T S) (hP : IsExhausting l P)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ x, ‖T' i x - T i x‖ ≤ ε * ‖x‖) : IsSplitting l P T' S := by
  intro ε hε
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 0
  have hc0 : 0 < c := one_pos.trans_le hc1
  filter_upwards [hc, hT (ε / 2) (by positivity), h (ε / (2 * c)) (by positivity)] with i hi h1 h2
  have h3 : c * (ε / (2 * c)) = ε / 2 := by field_simp
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have h4 : S ((P i).cut u) - (P i).cutF (T' i u) =
        (S ((P i).cut u) - (P i).cutF (T i u)) - (P i).cutF (T' i u - T i u) := by
      rw [map_sub]
      abel
    have h5 := (hi.norm_cutF (T' i u - T i u)).trans (mul_le_mul_of_nonneg_left (h2 u) hc0.le)
    rw [← mul_assoc, h3] at h5
    rw [h4]
    exact (norm_sub_le _ _).trans (by linarith [h1.comm_cut u])
  · have h4 : T' i ((P i).glue v) - (P i).glueF (S v) =
        (T i ((P i).glue v) - (P i).glueF (S v)) + (T' i ((P i).glue v) - T i ((P i).glue v)) := by
      abel
    have h5 := (h2 ((P i).glue v)).trans (mul_le_mul_of_nonneg_left (hi.norm_glue v)
      (by positivity))
    rw [← mul_assoc, mul_comm _ c, h3] at h5
    rw [h4]
    exact (norm_add_le _ _).trans (by linarith [h1.comm_glue v])

/-- **The inverse function theorem on long necks.**  The maps are invertible on a ball whose radius
does not depend on the length of the neck, with a common Lipschitz constant of the inverses. -/
theorem IsExhausting.exists_inverse [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (hP : IsExhausting l P) (hT : IsSplitting l P T S) (hS : S.IsInvertible) {f : ∀ i, E i → F i}
    (hf : ∀ ε > 0, ∃ η > 0, ∀ᶠ i in l, ∀ x ∈ closedBall (0 : E i) η, ∀ y ∈ closedBall (0 : E i) η,
      ‖f i x - f i y - T i (x - y)‖ ≤ ε * ‖x - y‖) :
    ∃ c > 0, ∃ ρ > 0, ∀ᶠ i in l,
      (∀ x ∈ closedBall (0 : E i) ρ, ∀ y ∈ closedBall (0 : E i) ρ,
        ‖x - y‖ ≤ c * ‖f i x - f i y‖) ∧
      ∀ η ∈ Icc 0 ρ, closedBall (f i 0) (η / c) ⊆ f i '' closedBall 0 η := by
  obtain ⟨c, hc1, hSc, hc⟩ := hP.exists_one_le ‖S.inverse‖
  have hc0 : 0 < c := one_pos.trans_le hc1
  set b : ℝ := 2 * c ^ 3
  have hb : 0 < b := by positivity
  obtain ⟨ρ, hρ, h⟩ := hf (1 / (2 * b)) (by positivity)
  refine ⟨2 * b, by positivity, ρ, hρ, ?_⟩
  filter_upwards [hc, hT (1 / (2 * c ^ 2)) (by positivity), h] with i hi h1 h2
  obtain ⟨D, hD, hDb⟩ := h1.exists_equiv hi hS hc1
    (fun w => ContinuousLinearMap.le_of_opNorm_le _ hSc w) (by positivity)
    (mul_one_div_cancel (by positivity)).le
  refine ⟨fun x hx y hy => ?_, fun η hη => ?_⟩
  · have h3 := hDb (D (x - y))
    rw [D.symm_apply_apply, ← ContinuousLinearEquiv.coe_coe, hD] at h3
    have h4 : ‖T i (x - y)‖ ≤ ‖f i x - f i y‖ + 1 / (2 * b) * ‖x - y‖ :=
      (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right (h2 x hx y hy) _)
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 hb.le)
    rw [mul_add, ← mul_assoc b, show b * (1 / (2 * b)) = 1 / 2 by field_simp] at h5
    linarith
  · have h3 : ApproximatesLinearOn (f i) (T i) (closedBall 0 ρ)
        (.mk (1 / (2 * b)) (by positivity)) := fun x hx y hy => h2 x hx y hy
    have h4 := h3.surjOn_closedBall_of_nonlinearRightInverse
      ⟨D.symm, NNReal.mk b hb.le, hDb, fun y => by rw [← hD]; exact D.apply_symm_apply y⟩ hη.1
      (closedBall_subset_closedBall hη.2)
    have h5 : (b⁻¹ - 1 / (2 * b)) * η = η / (2 * b) := by
      field_simp
      ring
    rw [← h5]
    exact h4

end FurtherProofs.InstantonKnot
