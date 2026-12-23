/-
Zeros of an equation near a regular one.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Zeros near a regular zero

Let the derivative of `S` stay near a linear map `L` with a right inverse `R`.  Then
`x ↦ x + R (S x - L x)` is a coordinate change that carries the zeros of `S` to the kernel of `L`,
so they are a graph over it.

## Main result

* `FurtherProofs.InstantonKnot.exists_graph_of_rightInverse`: the graph, over a ball of a radius
  that depends on bounds only.
-/

open Set Metric

namespace FurtherProofs.InstantonKnot

/-- **The zeros of an equation near a regular one are a graph over the kernel**, with a radius that
only depends on the bound of a right inverse and on the variation of the derivative. -/
theorem exists_graph_of_rightInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E → F} {L : E →L[ℝ] F}
    {R : F →L[ℝ] E} {c ρ : ℝ} {n : ℕ∞} (hn : 1 ≤ n) (hS : ContDiffOn ℝ n S (ball 0 ρ))
    (hS0 : S 0 = 0) (hLR : ∀ y, L (R y) = y) (hc : 0 < c) (hR : ∀ y, ‖R y‖ ≤ c * ‖y‖)
    (hder : ∀ x ∈ ball (0 : E) ρ, ∀ v, ‖fderiv ℝ S x v - L v‖ ≤ 1 / (2 * c) * ‖v‖) :
    ∃ g : L.ker → E, ContDiffOn ℝ n g (ball 0 (ρ / 2)) ∧
      (∀ κ ∈ ball (0 : L.ker) (ρ / 2), S (g κ) = 0 ∧ g κ - κ ∈ range R) ∧
      (∀ κ ∈ ball (0 : L.ker) (ρ / 2), ∀ κ' ∈ ball (0 : L.ker) (ρ / 2),
        ‖g κ - κ - (g κ' - κ')‖ ≤ ‖κ - κ'‖) ∧
      ∀ x, S x = 0 → ∀ κ ∈ ball (0 : L.ker) (ρ / 2), x - κ ∈ range R → ‖x - κ‖ < ρ / 2 →
        g κ = x := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  let Φ : E → E := fun x => x + R (S x - L x)
  have hΦ : ContDiffOn ℝ n Φ (ball 0 ρ) :=
    contDiffOn_id.add (R.contDiff.comp_contDiffOn (hS.sub L.contDiff.contDiffOn))
  let A : E → E →L[ℝ] E := fun x => R.comp (fderiv ℝ S x - L)
  have hA : ∀ x ∈ ball (0 : E) ρ, ‖A x‖ ≤ 1 / 2 := fun x hx => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => (hR _).trans ?_
    calc c * ‖fderiv ℝ S x v - L v‖ ≤ c * (1 / (2 * c) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hder x hx v) hc.le
      _ = 1 / 2 * ‖v‖ := by field_simp
  have hd : ∀ x ∈ ball (0 : E) ρ, HasFDerivAt (fun x => R (S x - L x)) (A x) x := fun x hx =>
    R.hasFDerivAt.comp x ((((hS.differentiableOn hn').differentiableAt
      (isOpen_ball.mem_nhds hx)).hasFDerivAt).sub L.hasFDerivAt)
  have hlip : ∀ x ∈ ball (0 : E) ρ, ∀ y ∈ ball (0 : E) ρ,
      ‖R (S x - L x) - R (S y - L y)‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy =>
    (convex_ball 0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz).hasFDerivWithinAt) hA hy hx
  have hap : ApproximatesLinearOn Φ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (ball 0 ρ)
      (1 / 2) := fun x hx y hy => by
    refine le_trans (le_of_eq (congrArg norm ?_)) (hlip x hx y hy)
    show x + R (S x - L x) - (y + R (S y - L y)) - (x - y) = _
    abel
  have hsub : Subsingleton E ∨ (1 / 2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    refine .inr ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hpos : 0 < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ :=
      nnnorm_pos.2 fun h => hv (DFunLike.congr_fun h v)
    refine lt_of_lt_of_le (by norm_num) (one_le_inv₀ hpos |>.2 ContinuousLinearMap.norm_id_le)
  let e := hap.toOpenPartialHomeomorph Φ (ball 0 ρ) hsub isOpen_ball
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hS0]
  -- every point of the small ball is a value
  have htarget : ball (0 : E) (ρ / 2) ⊆ e.target := fun y hy => by
    have hy' := mem_ball_zero_iff.1 hy
    have h := hap.surjOn_closedBall_of_nonlinearRightInverse
      (f'symm := ⟨id, 1, fun y => by simp, fun y => rfl⟩) (ε := 2 * ‖y‖) (b := 0) (by positivity)
      (closedBall_subset_ball (by linarith))
    obtain ⟨x, hx, rfl⟩ := h (a := y) (by
      rw [hΦ0, mem_closedBall_zero_iff]
      simp
      linarith)
    exact ⟨x, closedBall_subset_ball (by linarith) hx, rfl⟩
  have hker : ∀ κ : L.ker, κ ∈ ball (0 : L.ker) (ρ / 2) → (κ : E) ∈ ball (0 : E) (ρ / 2) :=
    fun κ h => mem_ball_zero_iff.2 (mem_ball_zero_iff.1 h)
  have hsymm : ∀ κ : L.ker, κ ∈ ball (0 : L.ker) (ρ / 2) → e.symm κ ∈ ball (0 : E) ρ ∧
      e.symm κ + R (S (e.symm κ) - L (e.symm κ)) = κ := fun κ h =>
    ⟨e.map_target (htarget (hker κ h)), e.right_inv (htarget (hker κ h))⟩
  refine ⟨fun κ => e.symm κ, fun κ hκ => ?_, fun κ hκ => ?_, fun κ hκ κ' hκ' => ?_,
    fun x hx κ hκ hxκ hlt => ?_⟩
  · obtain ⟨hx, -⟩ := hsymm κ hκ
    obtain ⟨u, hu⟩ : IsUnit (1 - -A (e.symm κ)) := isUnit_one_sub_of_norm_lt_one (by
      rw [norm_neg]
      exact (hA _ hx).trans_lt (by norm_num))
    have h1 : HasFDerivAt e (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) (e.symm κ) := by
      have h2 : (ContinuousLinearEquiv.unitsEquiv ℝ E u : E →L[ℝ] E) = .id ℝ E + A (e.symm κ) := by
        rw [← sub_neg_eq_add]
        exact hu
      rw [h2]
      exact (hasFDerivAt_id _).add (hd _ hx)
    exact ((e.contDiffAt_symm (htarget (hker κ hκ)) h1
      (hΦ.contDiffAt (isOpen_ball.mem_nhds hx))).comp κ
        L.ker.subtypeL.contDiff.contDiffAt).contDiffWithinAt
  · obtain ⟨-, h⟩ := hsymm κ hκ
    beta_reduce
    generalize e.symm (κ : E) = x at h ⊢
    have hκ0 : L (κ : E) = 0 := κ.2
    have h1 := congrArg L h
    rw [map_add, hLR, hκ0, add_sub_cancel] at h1
    refine ⟨h1, L x, ?_⟩
    rw [← h, h1, zero_sub, map_neg]
    abel
  · obtain ⟨hx, h⟩ := hsymm κ hκ
    obtain ⟨hx', h'⟩ := hsymm κ' hκ'
    beta_reduce
    generalize e.symm (κ : E) = x at hx h ⊢
    generalize e.symm (κ' : E) = x' at hx' h' ⊢
    have h1 := hlip _ hx _ hx'
    have h2 : x - κ - (x' - κ') = -(R (S x - L x) - R (S x' - L x')) := by
      rw [← h, ← h']
      abel
    have h3 := norm_add_le (x - κ - (x' - κ')) ((κ : E) - κ')
    rw [show x - κ - (x' - κ') + ((κ : E) - κ') = x - x' by abel] at h3
    rw [← norm_neg, ← h2] at h1
    show _ ≤ ‖(κ : E) - κ'‖
    linarith
  · have hxb : x ∈ ball (0 : E) ρ := by
      refine mem_ball_zero_iff.2 ?_
      have := norm_add_le (x - κ) (κ : E)
      rw [sub_add_cancel] at this
      have := mem_ball_zero_iff.1 (hker κ hκ)
      linarith
    obtain ⟨y, hy⟩ := hxκ
    have h1 : L x = y := by
      rw [← sub_add_cancel x (κ : E), map_add, ← hy, hLR, show L (κ : E) = 0 from κ.2, add_zero]
    have h2 : e x = κ := by
      show x + R (S x - L x) = κ
      rw [hx, zero_sub, map_neg, h1, hy]
      abel
    show e.symm (κ : E) = x
    rw [← h2]
    exact e.left_inv hxb

end FurtherProofs.InstantonKnot
