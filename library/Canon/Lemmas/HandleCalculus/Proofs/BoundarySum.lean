/-
The models of the pieces of a trisection are boundary connected sums.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Model
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Standard
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Models.HandleCalculus.OneHandlebodyProduct

/-!
# The models of 1-handlebodies are boundary connected sums

`Trisection.model k` is one domain of `ℝ⁴`.  This file shows that it is the boundary connected sum
of `k` copies of `S¹ × D³`.

## Main result

* `Trisection.model_boundarySum`.
-/

open Set Metric HandleCalculus
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Trisection

/-- **The model is the boundary connected sum of copies of `S¹ × D³`.**  For `k = 0` it is the unit
ball, and for `k = 1` it is diffeomorphic to `S¹ × D³`, in the smooth structure for which the
inclusion into `ℝ⁴` is an embedding.  The model of `k + l` is the boundary connected sum of those
of `k` and of `l`: some copy of `model k` in `ℝ⁴` is the unit ball below height zero, some copy of
`model l` is the unit ball above height zero, and when these half balls are taken away the rests,
glued along the disc of height zero, are a copy of `model (k + l)`. -/
theorem model_boundarySum :
    model 0 = closedBall 0 1 ∧
    (∃ (_ : ChartedSpace (EuclideanHalfSpace 4) (model 1)) (_ : IsManifold (𝓡∂ 4) ∞ (model 1)),
      Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞
          (Subtype.val : model 1 → EuclideanSpace ℝ (Fin 4)) ∧
        Nonempty (model 1 ≃ₘ⟮𝓡∂ 4, (𝓡 1).prod (𝓡∂ 3)⟯ Circle × Manifold.ClosedBall 3)) ∧
    ∀ k l, ∃ Φ Φ' Ψ : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      (∀ y, y 3 ≤ 0 → (y ∈ Φ '' model k ↔ ‖y‖ ≤ 1)) ∧
      (∀ y, 0 ≤ y 3 → (y ∈ Φ' '' model l ↔ ‖y‖ ≤ 1)) ∧
      Ψ '' model (k + l) = {y ∈ Φ '' model k | 0 ≤ y 3} ∪ {y ∈ Φ' '' model l | y 3 ≤ 0} := by
  refine ⟨TorusDiagram.model_zero, ⟨OneHandlebody.chartedSpace 1, OneHandlebody.isManifold 1,
    OneHandlebody.isSmoothEmbedding_val 1, ?_⟩, fun k l => ?_⟩
  · let _ := OneHandlebody.chartedSpace 1
    have := OneHandlebody.isManifold 1
    exact OneHandlebody.nonempty_diffeomorph_circle_prod_ball
      ⟨_, OneHandlebody.isSmoothEmbedding_val 1, Subtype.range_coe⟩
  · obtain ⟨R, R₀, hR, hR₀, Ψ, hΨ⟩ := exists_capSum_model k l
    obtain ⟨Φ, hΦ⟩ := hR.exists_diffeomorph
    obtain ⟨Φ₀, hΦ₀⟩ := hR₀.exists_diffeomorph
    set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
    have he : ‖e‖ = 1 := by simp [e]
    have hey : ∀ y, ⟪e, y⟫ = y 3 := fun y => by simp [e, EuclideanSpace.inner_single_left]
    let ρ := equatorReflection e
    have hρ : ∀ y, ρ (ρ y) = y := fun y => by simp [ρ, equatorReflection]
    have hmem : ∀ y, y ∈ Φ₀.trans ρ.toContinuousLinearEquiv.toDiffeomorph '' model l ↔
        ρ y ∈ R₀ := fun y => by
      rw [← hΦ₀]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hρ _).symm⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, (congrArg ρ h).trans (hρ y)⟩
    refine ⟨Φ, Φ₀.trans ρ.toContinuousLinearEquiv.toDiffeomorph, Ψ, fun y hy => ?_, fun y hy => ?_,
      ?_⟩
    · rw [hΦ]
      exact hR.isCapDomain.mem_iff y (by rw [hey]; linarith)
    · rw [hmem, hR₀.isCapDomain.mem_iff (ρ y) (by
        rw [inner_equatorReflection he, hey]
        linarith), LinearIsometryEquiv.norm_map]
    · rw [hΨ, hΦ]
      ext y
      simp only [capSum, mem_union, mem_ofPred_eq, hmem, hey]
      rfl

end Trisection
