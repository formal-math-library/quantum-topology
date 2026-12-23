/-
The model one-handlebody pushed slightly inside itself.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.HandleCalculus.Flow.Increase
import Canon.Lemmas.HandleCalculus.Model.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Pushing the model inside itself

The gradient of the height moves each level close to zero onto the boundary of the model, so the
sublevel sets of the height at small negative values are images of the model under
diffeomorphisms defined near it.

## Main results

* `HandleCalculus.Model.exists_shrink`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Model

variable {k : ℕ}

/-- Near the boundary, inside the model, the height has no critical point. -/
theorem exists_regular_band (k : ℕ) :
    ∃ η₀ > 0, ∀ q, -η₀ ≤ height k q → height k q ≤ 0 → fderiv ℝ (height k) q ≠ 0 := by
  set Z := Trisection.model k ∩ {q | fderiv ℝ (height k) q = 0}
  have hZ : IsCompact Z := (isCompact_model k).inter_right
    (isClosed_eq ((contDiff_height k).continuous_fderiv (by simp)) continuous_const)
  obtain ⟨a, ha, hle⟩ := hZ.exists_forall_le' (f := fun q => -height k q) (a := 0)
    (continuous_height k).neg.continuousOn fun q hq => neg_pos.2
      ((mem_model_iff.1 hq.1).lt_of_ne fun h => fderiv_height_ne_zero h hq.2)
  exact ⟨a / 2, half_pos ha, fun q h1 h2 h0 => by
    linarith [hle q ⟨mem_model_iff.2 h2, h0⟩]⟩

/-- **The model pushed inside.**  For small `η` a diffeomorphism defined near the model carries
it onto the sublevel set of the height at `-η`. -/
theorem exists_shrink (k : ℕ) : ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
    ∃ G : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) ∞,
      Trisection.model k ⊆ G.source ∧ G '' Trisection.model k = {q | height k q ≤ -η} := by
  obtain ⟨η₀, hη₀, hreg⟩ := exists_regular_band k
  refine ⟨η₀, hη₀, fun η hη hle => ?_⟩
  have hpos : 0 < Real.sqrt (1 + 5 ^ k) + 1 := by positivity
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) :=
    ⟨Real.sqrt (1 + 5 ^ k) + 1, Real.sqrt (1 + 5 ^ k) + 2, hpos, by linarith⟩
  let grad : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm (fderiv ℝ (height k) q)
  let v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q => b q • grad q
  have hgrad : ∀ q, fderiv ℝ (height k) q (grad q) = ‖grad q‖ ^ 2 := fun q => by
    rw [← real_inner_self_eq_norm_sq, InnerProductSpace.toDual_symm_apply]
  have hv : ContDiff ℝ ∞ v := b.contDiff.smul
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm.toLinearIsometry
      |>.toContinuousLinearMap.contDiff.comp ((contDiff_height k).fderiv_right le_rfl))
  obtain ⟨Θ, hΘ, h0, hder, hadd, -⟩ := SmoothFlow.exists_contDiff_flow hv b.hasCompactSupport.smul_right
  have hrate : ∀ q, -η ≤ height k q → height k q ≤ 0 →
      ∃ d > 0, HasDerivAt (fun t => height k (Θ t q)) d 0 := fun q h1 h2 => by
    refine ⟨‖grad q‖ ^ 2, ?_, ?_⟩
    · refine pow_pos (norm_pos_iff.2 fun h => hreg q (by linarith) h2 ?_) 2
      simpa [grad] using h
    · have hb : b q = 1 := b.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (by simp [b])
          (model_subset_closedBall k (mem_model_iff.2 h2)))
      have h := ((contDiff_height k).differentiable (by simp) (Θ 0 q)).hasFDerivAt.comp_hasDerivAt
        0 (hder 0 q)
      rw [h0] at h
      simpa [v, hb, hgrad, Function.comp_def] using h
  have hdom : ∀ a : ℝ, 0 ≤ a → a ≤ η → IsOutwardDomain (𝓡 4) Θ {q | height k q ≤ -a} :=
    fun a ha ha' => by
    refine ⟨isClosed_le (continuous_height k) continuous_const, fun x hx => ?_⟩
    have e : height k x = -a := frontier_le_subset_eq (continuous_height k) continuous_const hx
    obtain ⟨d, hd, hder'⟩ := hrate x (by linarith) (by linarith)
    refine ⟨fun q => height k q + a,
      ((contDiff_height k).contMDiff.add contMDiff_const).contMDiffAt, by show height k x + a = 0; linarith,
      Eventually.of_forall fun y => ⟨((continuous_height k).add continuous_const).continuousAt,
        by rw [mem_ofPred_eq]; constructor <;> intro h <;> linarith⟩, d, hd, hder'.add_const a⟩
  have hflow : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 4) => Θ p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 hΘ
  have hE : {q | height k q ≤ -0} = Trisection.model k := by rw [model_eq, neg_zero]
  have hlt : {q | height k q < -η} ⊆ interior {q | height k q ≤ -η} :=
    interior_maximal (fun q (hq : height k q < -η) => hq.le)
      (isOpen_lt (continuous_height k) continuous_const)
  obtain ⟨G, hGs, hG⟩ := (hdom η hη.le le_rfl).exists_partialDiffeomorph_of_increase
    (E := Trisection.model k) hflow h0 hadd (hE ▸ hdom 0 le_rfl hη.le)
    (by
      intro q hq
      rw [interior_model]
      exact lt_of_le_of_lt hq (neg_lt_zero.2 hη))
    ((isCompact_model k).diff isOpen_interior) (continuous_height k).continuousOn
    fun q hq => by
      obtain ⟨d, hd, hd'⟩ := hrate q (not_lt.1 fun h => hq.2 (hlt h)) (mem_model_iff.1 hq.1)
      exact ⟨d, hd, hd'.hasDerivWithinAt⟩
  refine ⟨G.symm, ?_, ?_⟩
  · rw [← hG]
    rintro _ ⟨q, hq, rfl⟩
    exact G.map_source (hGs hq)
  · rw [← hG, image_image]
    refine (image_congr fun q hq => ?_).trans (image_id _)
    exact G.left_inv (hGs hq)

end HandleCalculus.Model
