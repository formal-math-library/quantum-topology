/-
The index of the polygons of the proofs and the official Maslov index.
-/
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Index
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.PolygonMap

/-!
# The index of polygons on the tori of families of curves

The index formula for polygons in the proofs adds to the turns of the edges any given angles at the
vertices.  The official Maslov index is the case in which these angles come from the corner angles
of the tori.

## Main result

* `Published2.Links.PolygonMap.hasPolygonIndex_iff`
-/

open HeegaardFloer HeegaardFloer.CurveFamily
open Metric Set FloerAnalysis FloerAnalysis.Polygon
open scoped Real

namespace Published2.Links.PolygonMap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The official Maslov index is the index of the proofs for the corner angles.**  For a polygon
with the vertices `x i` at increasing angles `t i` and the edges on the tori of the curves `c i`,
the official index is the one of the proofs if the angle at the end of the edge `i` is `-2 Θ i`,
with the corner angle `Θ i` from the curves `c (i + 1)` to the curves `c i`, for `i < m`, and at the
end of the last edge `m` it is `2 Θ m`, with the corner angle `Θ m` from the curves `c m` to the
curves `c 0`. -/
theorem hasPolygonIndex_iff (q : (Fin d → S) → X) {m : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i ≤ m, t i < t (i + 1)) (hm : t (m + 1) = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S}
    (hc : ∀ i ≤ m, IsCurveFamily (c i)) (x : ℕ → X) (u : C(closedBall (0 : ℂ) 1, X)) (μ : ℤ) :
    Published2.HasPolygonIndex q (vertices ht hm) (fun j k => range (c (m - j) k))
        (fun i => x (m - i)) (x 0) u μ ↔
      ∃ Θ : ℕ → ℝ,
        (∀ i < m, IsCornerAngle q (fun k => range (c (i + 1) k)) (fun k => range (c i k))
          (x (i + 1)) (Θ i)) ∧
        IsCornerAngle q (fun k => range (c m k)) (fun k => range (c 0 k)) (x 0) (Θ m) ∧
        FloerAnalysis.Polygon.HasPolygonIndex q (m + 1) t c
          (fun i => if i < m then -(2 * Θ i) else 2 * Θ m) u μ := by
  rw [WhitneyPolygon.hasPolygonIndex_iff_hasEdgeTurn (c := fun j => c (m - j))
    fun j => hc _ (Nat.sub_le _ _)]
  simp only [vertices_angle, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last,
    Nat.sub_zero, Nat.sub_self]
  constructor
  · rintro ⟨Ψ, δ, Θ, Θy, hΨ, hδ, hΘ, hy, hμ⟩
    refine ⟨fun i => if h : i < m then Θ ⟨m - 1 - i, by omega⟩ else Θy, fun i hi => ?_, ?_, Ψ,
      fun i => δ ⟨m - i, by omega⟩, hΨ, fun i hi => ?_, ?_⟩
    · have h := hΘ ⟨m - 1 - i, by omega⟩
      simp only [show m - (m - 1 - i) = i + 1 by omega, show m - (m - 1 - i + 1) = i by omega] at h
      simpa only [dif_pos hi] using h
    · simpa using hy
    · have h := hδ ⟨m - i, by omega⟩
      simp only [show m - (m - i) = i by omega, show m + 1 - (m - i + 1) = i by omega,
        show m + 1 - (m - i) = i + 1 by omega] at h
      exact h
    · have h₁ : ∑ i ∈ Finset.range (m + 1), δ ⟨m - i, by omega⟩ = ∑ j, δ j := by
        rw [Finset.sum_range, ← Equiv.sum_comp Fin.revPerm δ]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg δ (Fin.ext (Nat.add_sub_add_right m 1 i).symm)
      have h₂ : ∑ i ∈ Finset.range m, (if h : i < m then Θ ⟨m - 1 - i, by omega⟩ else Θy) =
          ∑ i, Θ i := by
        rw [Finset.sum_range, ← Equiv.sum_comp Fin.revPerm Θ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos i.2]
        exact congrArg Θ (Fin.ext (by simp [Fin.val_rev]; omega))
      rw [hμ, h₁, Finset.sum_range_succ (fun i => if i < m then _ else _), if_neg (lt_irrefl m),
        Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi), Finset.sum_neg_distrib,
        ← Finset.mul_sum, h₂]
      simp only [lt_irrefl, dite_false]
      ring
  · rintro ⟨Θ, hΘ, hy, Ψ, δ, hΨ, hδ, hμ⟩
    refine ⟨Ψ, fun j => δ (m - j), fun i => Θ (m - (i + 1)), Θ m, hΨ, fun j => ?_, fun i => ?_, hy,
      ?_⟩
    · have h := hδ (m - j) (by omega)
      rw [Nat.add_sub_add_right m 1 j, show m + 1 - (j : ℕ) = m - j + 1 by omega]
      exact h
    · have h := hΘ (m - (i + 1)) (by omega)
      rwa [show m - ((i : ℕ) + 1) + 1 = m - i by omega] at h
    · rw [hμ, Finset.sum_range_succ (fun i => (fun i => if i < m then _ else _) i)]
      simp only [lt_irrefl, if_false]
      rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi), Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_range_reflect, ← Finset.sum_range_reflect Θ,
        Finset.sum_range, Finset.sum_range]
      simp only [Nat.add_sub_cancel, Nat.sub_sub, add_comm 1]
      ring

end Published2.Links.PolygonMap
