import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentFrames
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# The projections onto the tangent spaces

The orthogonal projections onto the tangent spaces of a family of manifolds with walls are a
continuous family of matrices.

## Main definitions

* `HigherFusion.IsProjectionMatrix T p`: `p` is the orthogonal projection onto `T`.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_tangentMatrix`: the tangent spaces are the ranges of
  continuous families of matrices.
* `HigherFusion.WalledFamily.IsManifold.exists_projection`: the projections are continuous.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- `p` is the matrix of the orthogonal projection onto `T`. -/
def IsProjectionMatrix {N : ℕ} (T : Set (Fin N → ℝ)) (p : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  pᵀ = p ∧ (∀ v ∈ T, p *ᵥ v = v) ∧ ∀ u, p *ᵥ u ∈ T

/-- There is at most one orthogonal projection. -/
theorem IsProjectionMatrix.unique {N : ℕ} {T : Set (Fin N → ℝ)} {p q : Matrix (Fin N) (Fin N) ℝ}
    (hp : IsProjectionMatrix T p) (hq : IsProjectionMatrix T q) : p = q := by
  have key {p q : Matrix (Fin N) (Fin N) ℝ} (hp : IsProjectionMatrix T p)
      (hq : IsProjectionMatrix T q) : p * q = q := Matrix.toLin'.injective (LinearMap.ext fun u => by
    simpa using hp.2.1 _ (hq.2.2 u))
  calc p = (q * p)ᵀ := by rw [key hq hp, hp.1]
    _ = q := by rw [Matrix.transpose_mul, hp.1, hq.1, key hp hq]

/-- The orthogonal projection onto the range of an injective matrix. -/
theorem isProjectionMatrix_range {N n : ℕ} {K : Matrix (Fin N) (Fin n) ℝ}
    (hK : Function.Injective (K *ᵥ ·)) :
    (Kᵀ * K).det ≠ 0 ∧ IsProjectionMatrix (range (K *ᵥ ·)) (K * (Kᵀ * K)⁻¹ * Kᵀ) := by
  have hG : (Kᵀ * K).det ≠ 0 := by
    simpa using (Matrix.PosDef.conjTranspose_mul_self K hK).det_pos.ne'
  refine ⟨hG, ?_, ?_, fun u => ⟨((Kᵀ * K)⁻¹ * Kᵀ) *ᵥ u, ?_⟩⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · rintro _ ⟨x, rfl⟩
    change _ *ᵥ (K *ᵥ x) = K *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hG.isUnit]
  · simp [Matrix.mul_assoc]

namespace WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}

/-- Near every point the tangent spaces are the ranges of a continuous family of injective
matrices with two or three columns. -/
theorem IsManifold.exists_tangentMatrix (hW : W.IsManifold B) (hw : w ∈ W.space) :
    ∃ n, (n = 2 ∨ n = 3) ∧ ∃ K : Q.Points W.dim → Matrix (Fin W.dim) (Fin n) ℝ,
      ContinuousAt K w ∧ ∀ᶠ z in 𝓝[W.space] w, Function.Injective (K z *ᵥ ·) ∧
        range (K z *ᵥ ·) = tangentConeAt ℝ {y | (y, z.2) ∈ W.space} z.1 := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  let D : Q.Points W.dim → (Fin 3 → ℝ) →L[ℝ] (Fin W.dim → ℝ) := fun z =>
    (fderiv ℝ κ (φ (Q.toVec z), Q.vec z.2)).comp (.inl ℝ _ _)
  have hD : ContinuousAt D w :=
    (ContinuousAt.comp (f := fun w : Q.Points W.dim => (φ (Q.toVec w), Q.vec w.2))
      (h.contDiffAt_symm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
        h.continuousAt).clm_comp continuousAt_const
  have key (n : ℕ) (ι : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (hι : Function.Injective ι)
      (hr : range ι = {v | m.1 = {0} → v 2 = 0}) :
      ContinuousAt (fun z => LinearMap.toMatrix' ((D z).toLinearMap ∘ₗ ι)) w ∧
        ∀ᶠ z in 𝓝[W.space] w,
          Function.Injective (LinearMap.toMatrix' ((D z).toLinearMap ∘ₗ ι) *ᵥ ·) ∧
            range (LinearMap.toMatrix' ((D z).toLinearMap ∘ₗ ι) *ᵥ ·) =
              tangentConeAt ℝ {y | (y, z.2) ∈ W.space} z.1 := by
    refine ⟨continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_, ?_⟩
    · simp only [LinearMap.toMatrix'_apply]
      exact continuousAt_pi.1 (hD.clm_apply continuousAt_const) i
    · filter_upwards [h.tangent_eq] with z ⟨hi, ht⟩
      have h1 : (LinearMap.toMatrix' ((D z).toLinearMap ∘ₗ ι) *ᵥ ·) = D z ∘ ι :=
        funext fun v => LinearMap.toMatrix'_mulVec _ v
      rw [h1]
      exact ⟨Function.Injective.comp hi hι, by rw [range_comp, hr]; exact ht.symm⟩
  by_cases hm : m.1 = {0}
  · refine ⟨2, .inl rfl, _, key 2 (.pi ![.proj 0, .proj 1, 0]) (fun x y h => ?_)
      (Set.ext fun v => ⟨?_, fun h => ⟨![v 0, v 1], ?_⟩⟩)⟩
    · ext i
      fin_cases i
      exacts [congrFun h 0, congrFun h 1]
    · rintro ⟨x, rfl⟩ -
      rfl
    · ext i
      fin_cases i
      exacts [rfl, rfl, (h hm).symm]
  · exact ⟨3, .inr rfl, _, key 3 .id Function.injective_id
      ((range_id).trans (eq_univ_of_forall fun v h => absurd h hm).symm)⟩

/-- **The orthogonal projections onto the tangent spaces are continuous.** -/
theorem IsManifold.exists_projection (hW : W.IsManifold B) :
    ∃ p : Q.Points W.dim → Matrix (Fin W.dim) (Fin W.dim) ℝ, ContinuousOn p W.space ∧
      ∀ w ∈ W.space,
        IsProjectionMatrix (tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1) (p w) := by
  have hex (w : Q.Points W.dim) : ∃ p : Matrix (Fin W.dim) (Fin W.dim) ℝ, w ∈ W.space →
      IsProjectionMatrix (tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1) p := by
    by_cases hw : w ∈ W.space
    · obtain ⟨n, -, K, -, h⟩ := hW.exists_tangentMatrix hw
      obtain ⟨hi, hr⟩ := h.self_of_nhdsWithin hw
      exact ⟨_, fun _ => hr ▸ (isProjectionMatrix_range hi).2⟩
    · exact ⟨0, (absurd · hw)⟩
  choose p hp using hex
  refine ⟨p, fun w hw => ?_, hp⟩
  obtain ⟨n, -, K, hK, h⟩ := hW.exists_tangentMatrix hw
  have hm {a b c : ℕ} : Continuous fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
  have ht : ContinuousAt (fun z => (K z)ᵀ) w := Continuous.matrix_transpose continuous_id
    |>.continuousAt.comp hK
  have hG : ContinuousAt (fun z => ((K z)ᵀ * K z)⁻¹) w := by
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
      (hm.continuousAt.comp (ht.prodMk hK))
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isProjectionMatrix_range (h.self_of_nhdsWithin hw).1).1
  refine ((hm.continuousAt.comp ((hm.continuousAt.comp (hK.prodMk hG)).prodMk
    ht)).continuousWithinAt (s := W.space)).congr_of_eventuallyEq_of_mem ?_ hw
  filter_upwards [h, eventually_mem_nhdsWithin] with z ⟨hi, hr⟩ hz
  exact (hp z hz).unique (hr ▸ (isProjectionMatrix_range hi).2)

end WalledFamily

end HigherFusion

end
