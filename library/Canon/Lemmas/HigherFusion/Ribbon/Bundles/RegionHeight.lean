import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionShape
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The last coordinate of a region

Two independent linear functions are completed to coordinates of `ℝ³` by a third one which, near a
given point, determines a region that is a bounded manifold.

## Main results

* `HigherFusion.Region.IsBoundedManifold.exists_height`
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace} {D : Region P} {x : P.Space}

/-- Two independent functions are completed to coordinates by a third one that determines the region
near a point. -/
theorem IsBoundedManifold.exists_height (hD : D.IsBoundedManifold) (hx : x ∈ D.space)
    {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ w : Fin 3 → ℝ, ∃ v, (F *ᵥ v) 0 = w 0 ∧ (F *ᵥ v) 1 = w 1)
    (hc : x ∈ D.wall → ∀ w : Fin 3 → ℝ, ∃ v, v 2 = 0 ∧ (F *ᵥ v) 0 = w 0 ∧ (F *ᵥ v) 1 = w 1) :
    ∃ (n : Fin 3 → ℝ) (m : Set ℝ), m ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ)) ∧
      (F.updateRow 2 n).det ≠ 0 ∧ (x ∈ D.wall → n = Pi.single 2 1) ∧
        ∀ᶠ y in 𝓝 x.1, (y, x.2) ∈ D.space ↔ n ⬝ᵥ (y - x.1) ∈ m := by
  by_cases h : x ∈ D.wall
  · obtain ⟨m, hm, hDm⟩ := hD.exists_shape ⟨hx, h⟩
    refine ⟨Pi.single 2 1, m, ?_, ?_, fun _ => rfl, hDm.mono fun y hy => ?_⟩
    · simp only [wallModels, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm ⊢
      rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    · obtain ⟨v, hv, hv0, hv1⟩ := hc h ![1, 0, 0]
      obtain ⟨u, hu, hu0, hu1⟩ := hc h ![0, 1, 0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv, hu, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero] at hv0 hv1 hu0 hu1
      intro h0
      simp only [Matrix.det_fin_three, Matrix.updateRow_apply] at h0
      simp at h0
      have : (F 0 0 * F 1 1 - F 0 1 * F 1 0) * (v 0 * u 1 - v 1 * u 0) = 1 := by
        linear_combination hv0 * (F 1 0 * u 0 + F 1 1 * u 1) + hu1 -
          hu0 * (F 1 0 * v 0 + F 1 1 * v 1)
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    · rw [single_one_dotProduct]
      exact hy.1
  · refine ⟨F 0 ⨯₃ F 1, univ, by simp, fun h0 => ?_, fun h' => absurd h' h,
      (hD.eventually_mem_space hx h).mono fun y hy => iff_of_true hy.1 (mem_univ _)⟩
    obtain ⟨v, hv0, hv1⟩ := hF ![1, 0, 0]
    obtain ⟨u, hu0, hu1⟩ := hF ![0, 1, 0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv0 hv1 hu0 hu1
    simp only [Matrix.det_fin_three, Matrix.updateRow_apply, cross_apply] at h0
    simp at h0
    have h1 : (F 0 1 * F 1 2 - F 0 2 * F 1 1) ^ 2 + (F 0 2 * F 1 0 - F 0 0 * F 1 2) ^ 2 +
        (F 0 0 * F 1 1 - F 0 1 * F 1 0) ^ 2 = 0 := by linear_combination h0
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity), add_eq_zero_iff_of_nonneg
      (by positivity) (by positivity), sq_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff] at h1
    obtain ⟨⟨h2, h3⟩, h4⟩ := h1
    refine zero_ne_one (α := ℝ) ?_
    linear_combination (v 2 * u 1 - v 1 * u 2) * h2 + (v 0 * u 2 - v 2 * u 0) * h3 +
      (v 1 * u 0 - v 0 * u 1) * h4 + hv0 * (F 1 0 * u 0 + F 1 1 * u 1 + F 1 2 * u 2) + hu1 -
        hu0 * (F 1 0 * v 0 + F 1 1 * v 1 + F 1 2 * v 2)

end HigherFusion.Region

end
