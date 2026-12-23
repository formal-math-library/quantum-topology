import Canon.Lemmas.Jacobi.VogelElement
import Canon.Lemmas.LieSuper.Ladder.Character
import Canon.Lemmas.LieSuper.Ladder.Tensor

/-!
# A ladder value from one functional

On a simple metrized Lie superalgebra over an algebraically closed field the ladder operators of
`ad z`, for even `z`, are multiples of `ad z`.  So one functional that does not vanish on a bracket
`[z, y]` is enough to find the ladder value.

## Main results

* `LieSuperalgebraB.IsMetrized.hasLadderValue_of_apply`
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {L : Type*} [AddCommGroup L]
  [Module K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **A ladder value from one functional.** Let `g` be a simple metrized Lie superalgebra of finite
dimension over an algebraically closed field of characteristic zero, and `φ` a functional that
does not vanish on the bracket `[z, y]` for an even `z`. If `φ (M_k (ad z) y) = c φ [z, y]` for the
ladder operator `M_k` with `k` rungs, then `c` is the ladder value for `k` rungs. -/
theorem IsMetrized.hasLadderValue_of_apply (h : g.IsMetrized B) (hs : g.IsSimple) {n : ℕ}
    (w : g.HomogeneousBasis (Fin n)) {k : ℕ} {c : K} {z y : L} (hz : z ∈ g.part 0)
    (φ : L →ₗ[K] K) (h0 : φ (g.bracket z y) ≠ 0)
    (hφ : φ (ladderOp g B w k (g.bracket z) y) = c * φ (g.bracket z y)) :
    g.HasLadderValue B k c := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  obtain ⟨c', hc'⟩ := exists_diagramTensor_val_eq_smul_tripod_of_isSimple h hs w (Jacobi.Lambda.X k)
  have h1 := ladderOp_bracket_eq_smul_of_diagramTensor h w (k := k) (c := c')
    (fun a => (diagramTensor_vogelX h w k a).symm.trans (congrFun hc' a)) hz y
  have h2 : c = c' := mul_right_cancel₀ h0 (by rw [← hφ, h1, map_smul, smul_eq_mul])
  exact ⟨n, w, z, y, hz, fun h3 => h0 (by rw [h3, map_zero]), h2 ▸ h1⟩

end LieSuperalgebraB
