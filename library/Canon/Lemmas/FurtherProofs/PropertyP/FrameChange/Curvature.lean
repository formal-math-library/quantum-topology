/-
The curvature of a connection on a closed three-manifold in two frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Bounds for the curvature in another frame

## Main results

* `FurtherProofs.PropertyP.exists_norm_curvature_matForm_le`,
  `FurtherProofs.PropertyP.curvature_matForm_eq_zero`: the curvature.
* `FurtherProofs.PropertyP.exists_norm_covExtDeriv_matForm_le`,
  `FurtherProofs.PropertyP.covExtDeriv_matForm_eq_zero`: the covariant exterior derivative.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm starCurvature starCovCurl)

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

/-- The components of a two-form in dimension three. -/
private theorem norm_le_of_antisymm {F : Fin 3 → Fin 3 → ℍ[ℝ]} {c : ℝ} (hF : ∀ i k, F i k = -F k i)
    (hc : ∀ i, ‖F (i + 1) (i + 2)‖ ≤ c) (i k : Fin 3) : ‖F i k‖ ≤ c := by
  have h0 : ∀ i, ‖F i i‖ ≤ c := fun i => by
    have h1 : (2 : ℝ) • F i i = 0 := by
      rw [two_smul, ← sub_neg_eq_add, ← hF, sub_self]
    rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero, norm_zero]
    exact (norm_nonneg _).trans (hc 0)
  have h1 : ∀ i, ‖F (i + 2) (i + 1)‖ ≤ c := fun i => by
    rw [hF, norm_neg]
    exact hc i
  fin_cases i <;> fin_cases k
  exacts [h0 0, hc 2, h1 1, h1 2, h0 1, hc 0, hc 1, h1 0, h0 2]

private theorem extDeriv_swap (f : OrientedFrame o) (a : Form N) (i k : Fin 3) (y : N) :
    extDeriv f.isFrame a i k y = -extDeriv f.isFrame a k i y := by
  simp only [extDeriv, fun m => structureFunction_swap f i k m y, neg_smul, Finset.sum_neg_distrib]
  abel

variable [CompactSpace N]

private theorem exists_norm_le (f f' : OrientedFrame o) : ∃ C, 0 ≤ C ∧
    ∀ F F' : Fin 3 → Fin 3 → N → ℍ[ℝ], (∀ i k y, F' i k y = -F' k i y) →
      (fun i => F' (i + 1) (i + 2)) = matForm (cofactorField f f') (fun i => F (i + 1) (i + 2)) →
      ∀ δ, (∀ i k y, ‖F i k y‖ ≤ δ) → ∀ i k y, ‖F' i k y‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_sq_matForm_le (T := cofactorField f f') fun a b =>
    (contMDiff_cofactorField f f' a b).continuous
  refine ⟨√(C * 3), Real.sqrt_nonneg _, fun F F' hF' hFF δ hδ i k y => ?_⟩
  refine norm_le_of_antisymm (F := fun i k => F' i k y) (fun i k => hF' i k y) (fun i => ?_) i k
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 y)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.single_le_sum (f := fun i : Fin 3 => ‖F' (i + 1) (i + 2) y‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
  have h1 := h (fun i => F (i + 1) (i + 2)) y
  rw [← hFF] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hδ _ _ y) 2).trans_eq ?_
  simp

/-- **The curvature in another frame.** -/
theorem exists_norm_curvature_matForm_le (f f' : OrientedFrame o) : ∃ C, 0 ≤ C ∧
    ∀ A : Form N, InstantonFloer.Closed.IsConnection A → ∀ δ,
      (∀ i k y, ‖curvature f.isFrame A i k y‖ ≤ δ) →
        ∀ i k y, ‖curvature f'.isFrame (matForm (f.transition f') A) i k y‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le f f'
  refine ⟨C, hC, fun A hA δ hδ => h _ _ (fun i k y => ?_) ?_ δ hδ⟩
  · rw [curvature, curvature, extDeriv_swap, Ring.lie_def, Ring.lie_def]
    abel
  · exact starCurvature_matForm_transition f f' hA

/-- Flat connections are flat in every frame. -/
theorem curvature_matForm_eq_zero (f f' : OrientedFrame o) {A : Form N}
    (hA : InstantonFloer.Closed.IsConnection A) (h : ∀ i k y, curvature f.isFrame A i k y = 0)
    (i k : Fin 3) (y : N) : curvature f'.isFrame (matForm (f.transition f') A) i k y = 0 := by
  obtain ⟨C, -, h'⟩ := exists_norm_curvature_matForm_le f f'
  exact norm_le_zero_iff.1 ((h' A hA 0 (fun i k y => by rw [h, norm_zero]) i k y).trans_eq
    (mul_zero C))

/-- **The covariant exterior derivative in another frame.** -/
theorem exists_norm_covExtDeriv_matForm_le (f f' : OrientedFrame o) : ∃ C, 0 ≤ C ∧
    ∀ A a : Form N, (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) → ∀ δ,
      (∀ i k y, ‖covExtDeriv f.isFrame A a i k y‖ ≤ δ) → ∀ i k y,
        ‖covExtDeriv f'.isFrame (matForm (f.transition f') A) (matForm (f.transition f') a) i k y‖ ≤
          C * δ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le f f'
  refine ⟨C, hC, fun A a ha δ hδ => h _ _ (fun i k y => ?_) ?_ δ hδ⟩
  · rw [covExtDeriv, covExtDeriv, extDeriv_swap]
    abel
  · exact starCovCurl_matForm_transition f f' A ha

/-- Closed forms are closed in every frame. -/
theorem covExtDeriv_matForm_eq_zero (f f' : OrientedFrame o) {A a : Form N}
    (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (h : ∀ i k y, covExtDeriv f.isFrame A a i k y = 0) (i k : Fin 3) (y : N) :
    covExtDeriv f'.isFrame (matForm (f.transition f') A) (matForm (f.transition f') a) i k y =
      0 := by
  obtain ⟨C, -, h'⟩ := exists_norm_covExtDeriv_matForm_le f f'
  exact norm_le_zero_iff.1 ((h' A a ha 0 (fun i k y => by rw [h, norm_zero]) i k y).trans_eq
    (mul_zero C))

end FurtherProofs.PropertyP
