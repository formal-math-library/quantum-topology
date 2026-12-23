/-
Every diagram with a non-empty surface has a bend of its lower side.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel
import Canon.Bridge.Proofs.Sutured.Moves.CommonBends
import Canon.Bridge.Proofs.Sutured.Moves.RealiseChain

/-!
# Bends exist

About a point of the surface the lower side of a diagram is a half space in some chart.  The model
coordinates, scaled down into this chart, make it the side of the model without critical points,
and the side of the model birth there is a bend.

## Main results

* `FarFloer.Sutured.exists_isBend_of_isLocallyFlat`: a locally flat side has a bend.
* `FarFloer.Sutured.exists_isBend_lowerSide`: so has the lower side of a diagram.
-/

open Set Metric Filter Function Canon Canon.BirthModel
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow Bridge.Stable
open Bridge.HeegaardStable (modelCoord contDiff_modelCoord contDiff_modelCoord_symm modelCoord_apply)

noncomputable section

namespace FarFloer.Sutured

/-- A locally flat set with a frontier point has a bend. -/
theorem exists_isBend_of_isLocallyFlat {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {U : Set P}
    (hU : IsLocallyFlat U) {x : P} (hx : x ∈ frontier U) : ∃ V, IsBend U V := by
  classical
  obtain ⟨e, he, hxe, hex, hside⟩ := hU x hx
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (hex ▸ e.map_source hxe))
  -- the model coordinates with the flat side first
  set L : Space ≃L[ℝ] Space :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv
      with hL
  set A : Space ≃ₜ Space := modelCoord.trans L.toHomeomorph
  have hA : ContDiff ℝ ∞ A := L.contDiff.comp contDiff_modelCoord
  have hAs : ContDiff ℝ ∞ A.symm := contDiff_modelCoord_symm.comp L.symm.contDiff
  have hA0 : ∀ p, A p 0 = Bridge.HeegaardStable.scale * flat 1 (-1) p := fun p => by
    rw [← (modelCoord_apply p).2.2]
    simp [A, hL, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]
  obtain ⟨R, hR⟩ :=
    (((isCompact_closedBall (0 : Space) 128).image A.continuous).isBounded).subset_closedBall 0
  set l : ℝ := r / (|R| + 1)
  have hl : 0 < l := by positivity
  set Θ : Space ≃ₜ Space := A.trans (Homeomorph.smulOfNeZero l hl.ne')
  set χ := e.transHomeomorph Θ.symm
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he _
      (hAs.comp (contDiff_const_smul (l⁻¹))) (hA.const_smul l)
  refine ⟨{y | (y ∈ χ.source ∧ height 1 (-1) 0 (χ y) < 0) ∨ (y ∉ χ.source ∧ y ∈ U)}, χ, hχ,
    fun p hp => hball ?_, fun y hy => ⟨?_, by simp [hy]⟩, fun y hy => by simp [hy]⟩
  · have hAp : ‖A p‖ ≤ |R| + 1 :=
      (mem_closedBall_zero_iff.1 (hR (mem_image_of_mem A hp))).trans
        (le_trans (le_abs_self R) (le_add_of_nonneg_right zero_le_one))
    rw [mem_closedBall_zero_iff]
    show ‖l • A p‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left hAp hl.le).trans (div_mul_cancel₀ _ (by positivity)).le
  · have h0 : e y 0 = l * (Bridge.HeegaardStable.scale * flat 1 (-1) (χ y)) := by
      rw [← hA0, show χ y = Θ.symm (e y) from rfl, ← smul_eq_mul, ← PiLp.smul_apply,
        show l • A (Θ.symm (e y)) = Θ (Θ.symm (e y)) from rfl, Θ.apply_symm_apply]
    rw [hside y hy, h0]
    constructor <;> intro h <;> nlinarith [mul_pos hl Bridge.HeegaardStable.scale_pos]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

/-- **The lower side of a diagram with a non-empty surface has a bend.** -/
theorem exists_isBend_lowerSide (hι : IsInteriorModel (n := 3) ι) (D : BalancedDiagram γ)
    [Nonempty D.Surface] : ∃ V, IsBend (lowerSide ι D.height) V := by
  obtain ⟨v₀, hB⟩ := D.isGradientLike.exists_isBoundaryPair D.tori_eq_empty hι
  obtain ⟨f₀, -, hU⟩ := D.isGradientLike.exists_isRelSplittingSet hB EventuallyEq.rfl
  obtain ⟨x, hx, -⟩ := (range_inclusion_eq_image_frontier hι D).subset
    (mem_range_self (Classical.arbitrary D.Surface))
  exact exists_isBend_of_isLocallyFlat hU.isLocallyFlat hx

end FarFloer.Sutured

end
