/-
Couplings of two copies which nearly commute with a complex structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyCouplings

/-!
# Couplings and complex structures

The paths in two Hilbert spaces are coupled, in two copies, and there is a complex structure on the
paths in both copies. If it nearly commutes with both maps of each coupling, then it nearly commutes
with the couplings.

## Main result

* `FurtherProofs.InstantonKnot.norm_pathCoupling_add_le`
-/

open ContinuousLinearMap MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u v

variable {H₁ H₂ : Type u} {H₃ H₄ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄]
  [InnerProductSpace ℝ H₄] [CompleteSpace H₄] {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
  {n n' : SquarePaths H₃ →L[ℝ] SquarePaths H₄}

/-- The second maps of both couplings belong to the adjoint equations. -/
private theorem greenSum_pathCoupling_eq :
    greenSum (pathCoupling N N') (pathCoupling n n') =
      greenSum (pathCoupling N 0) (pathCoupling n 0) -
        adjoint (greenSum (pathCoupling N' 0) (pathCoupling n' 0)) := by
  refine ContinuousLinearMap.ext fun p => ext_inner_right ℝ fun q => ?_
  rw [sub_apply, inner_sub_left, adjoint_inner_left, inner_lpPairs, inner_lpPairs,
    inner_lpPairs p, lpPairs_pathCoupling, lpPairs_pathCoupling, lpPairs_pathCoupling]
  generalize lpPairs H₁ H₂ H₃ H₄ p = p
  generalize lpPairs H₁ H₂ H₃ H₄ q = q
  simp only [map_zero, zero_apply, neg_zero, inner_zero_left, inner_zero_right, inner_neg_left,
    adjoint_inner_left]
  ring

/-- Maps which nearly commute with a complex structure. -/
private theorem norm_add_le
    {J : PathOperator (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))} {ε : ℝ}
    {p : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))} {v : SquarePaths H₂}
    {v' : SquarePaths H₄}
    (h : J ((lpPairs H₁ H₂ H₃ H₄).symm ((0, N (lpPairs H₁ H₂ H₃ H₄ (J p)).1.1),
      0, n (lpPairs H₁ H₂ H₃ H₄ (J p)).2.1)) = (lpPairs H₁ H₂ H₃ H₄).symm ((0, v), 0, v'))
    (hv : ‖N (lpPairs H₁ H₂ H₃ H₄ p).1.1 + v‖ ≤ ε * ‖p‖)
    (hv' : ‖n (lpPairs H₁ H₂ H₃ H₄ p).2.1 + v'‖ ≤ ε * ‖p‖) :
    ‖greenSum (pathCoupling N 0) (pathCoupling n 0) p +
      J (greenSum (pathCoupling N 0) (pathCoupling n 0) (J p))‖ ≤ 2 * (ε * ‖p‖) := by
  have h1 (q : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
      greenSum (pathCoupling N 0) (pathCoupling n 0) q = (lpPairs H₁ H₂ H₃ H₄).symm
        ((0, N (lpPairs H₁ H₂ H₃ H₄ q).1.1), 0, n (lpPairs H₁ H₂ H₃ H₄ q).2.1) := by
    rw [ContinuousLinearEquiv.eq_symm_apply, lpPairs_pathCoupling]
    simp
  have h2 : 0 ≤ ε * ‖p‖ := (norm_nonneg _).trans hv
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h1 (J p), h, h1 p, ← map_add, norm_sq_lpPairs, ContinuousLinearEquiv.apply_symm_apply]
  change ‖(0 : SquarePaths H₁) + 0‖ ^ 2 + ‖N (lpPairs H₁ H₂ H₃ H₄ p).1.1 + v‖ ^ 2 +
    (‖(0 : SquarePaths H₃) + 0‖ ^ 2 + ‖n (lpPairs H₁ H₂ H₃ H₄ p).2.1 + v'‖ ^ 2) ≤ _
  rw [add_zero, add_zero, norm_zero, norm_zero]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hv' 2
  linarith [sq_nonneg (ε * ‖p‖)]

/-- **Couplings nearly commute with a complex structure** if this is so for their maps, on a dense
set. -/
theorem norm_pathCoupling_add_le
    {J : PathOperator (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))} (hJ : adjoint J = -J)
    {ε : ℝ} (hε : 0 ≤ ε)
    {𝒟 : Set (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))))} (h𝒟 : Dense 𝒟)
    (h : ∀ p ∈ 𝒟, ∀ M, M = (N, n) ∨ M = (N', n') → ∃ v v',
      J ((lpPairs H₁ H₂ H₃ H₄).symm ((0, M.1 (lpPairs H₁ H₂ H₃ H₄ (J p)).1.1),
        0, M.2 (lpPairs H₁ H₂ H₃ H₄ (J p)).2.1)) = (lpPairs H₁ H₂ H₃ H₄).symm ((0, v), 0, v') ∧
      ‖M.1 (lpPairs H₁ H₂ H₃ H₄ p).1.1 + v‖ ≤ ε * ‖p‖ ∧
      ‖M.2 (lpPairs H₁ H₂ H₃ H₄ p).2.1 + v'‖ ≤ ε * ‖p‖)
    (p : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ‖greenSum (pathCoupling N N') (pathCoupling n n') p +
      J (greenSum (pathCoupling N N') (pathCoupling n n') (J p))‖ ≤ 4 * ε * ‖p‖ := by
  have h0 (M) (hM : M = (N, n) ∨ M = (N', n')) :
      ‖greenSum (pathCoupling M.1 0) (pathCoupling M.2 0) +
        J ∘L greenSum (pathCoupling M.1 0) (pathCoupling M.2 0) ∘L J‖ ≤ 2 * ε :=
    opNorm_le_bound _ (by positivity) fun p => h𝒟.induction (P := fun p =>
      ‖(greenSum (pathCoupling M.1 0) (pathCoupling M.2 0) +
        J ∘L greenSum (pathCoupling M.1 0) (pathCoupling M.2 0) ∘L J) p‖ ≤ 2 * ε * ‖p‖)
      (fun p hp => by
        obtain ⟨v, v', h1, h2, h3⟩ := h p hp M hM
        exact (norm_add_le h1 h2 h3).trans_eq (mul_assoc _ _ _).symm)
      (isClosed_le (by fun_prop) (by fun_prop)) p
  have h1 := h0 _ (.inl rfl)
  have h2 := h0 _ (.inr rfl)
  rw [greenSum_pathCoupling_eq]
  dsimp only at h1 h2
  generalize greenSum (pathCoupling N 0) (pathCoupling n 0) = A at h1 ⊢
  generalize greenSum (pathCoupling N' 0) (pathCoupling n' 0) = A' at h2 ⊢
  have h3 : adjoint (A' + J ∘L A' ∘L J) = adjoint A' + J ∘L adjoint A' ∘L J := by
    rw [map_add, adjoint_comp, adjoint_comp, hJ]
    ext1 p
    simp
  have h4 : (A - adjoint A') p + J ((A - adjoint A') (J p)) =
      (A + J ∘L A ∘L J) p - adjoint (A' + J ∘L A' ∘L J) p := by
    rw [h3]
    simp only [sub_apply, add_apply, comp_apply, map_sub]
    abel
  rw [h4, show 4 * ε * ‖p‖ = 2 * ε * ‖p‖ + 2 * ε * ‖p‖ by ring]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_opNorm_le _ h1 p) (le_of_opNorm_le _ ?_ p))
  rwa [LinearIsometryEquiv.norm_map]

end FurtherProofs.InstantonKnot
