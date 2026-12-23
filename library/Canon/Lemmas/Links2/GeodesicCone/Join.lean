/-
A simplex as the join of a vertex and the opposite face.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.Basic

/-!
# A simplex as the join of a vertex and the opposite face

The segments from a vertex of a simplex to the points of the opposite face fill the simplex. So a
continuous map on the simplex is the same as a continuous family of paths on these segments with a
common starting point.

## Main definitions

* `Published2.GeodesicCone.join (s, z)`: the point `(1 - s) v₀ + s z` of the segment from the vertex
  `v₀` to `z`.
-/

open Topology

namespace Published2.GeodesicCone

variable {n : ℕ}

/-- The map that sends `s` and a point `z` of the face of a simplex opposite the vertex `v₀` to the
point `(1 - s) v₀ + s z` of the simplex. -/
def join : C(unitInterval × stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) where
  toFun p := ⟨Fin.cons (1 - p.1 : ℝ) fun i => p.1 * p.2 i, by
    refine ⟨Fin.cases (sub_nonneg.2 p.1.2.2) fun i => mul_nonneg p.1.2.1 (p.2.2.1 i), ?_⟩
    rw [Fin.sum_univ_succ]
    simp [← Finset.mul_sum]⟩
  continuous_toFun := by
    refine .subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The segments from the vertex `v₀` fill the simplex. -/
theorem isQuotientMap_join : IsQuotientMap (join (n := n)) := by
  refine join.continuous.isClosedMap.isQuotientMap join.continuous fun t => ?_
  have ht : ∑ i : Fin (n + 1), t i.succ = 1 - t 0 := by
    rw [eq_sub_iff_add_eq', ← Fin.sum_univ_succ]
    exact t.2.2
  have hs : 0 ≤ 1 - t 0 := ht ▸ Finset.sum_nonneg fun i _ => t.2.1 i.succ
  suffices ∃ z : stdSimplex ℝ (Fin (n + 1)), ∀ i, (1 - t 0) * z i = t i.succ by
    obtain ⟨z, hz⟩ := this
    exact ⟨(⟨1 - t 0, hs, sub_le_self _ (t.2.1 0)⟩, z),
      stdSimplex.ext (funext (Fin.cases (sub_sub_cancel 1 (t 0)) hz))⟩
  obtain h | h := hs.eq_or_lt
  · refine ⟨stdSimplex.vertex 0, fun i => ?_⟩
    rw [← h, zero_mul, eq_comm]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => t.2.1 i.succ).1 (ht.trans h.symm) i
      (Finset.mem_univ i)
  · exact ⟨⟨fun i => (1 - t 0)⁻¹ * t i.succ, fun i => mul_nonneg (inv_nonneg.2 hs) (t.2.1 _), by
      rw [← Finset.mul_sum, ht, inv_mul_cancel₀ h.ne']⟩, fun i => mul_inv_cancel_left₀ h.ne' _⟩

/-- The paths from a point `p` to the points of a singular simplex, given by a contraction of the
space to `p`, agree at `p` and so fit together to a map of the simplex of one dimension more. -/
theorem factorsThrough_join {X : Type*} [TopologicalSpace X] {p : X}
    (γ : (ContinuousMap.const X p).Homotopy (.id X)) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    Function.FactorsThrough (γ.toContinuousMap.comp (.prodMap (.id _) σ)) join := by
  rintro ⟨s, z⟩ ⟨s', z'⟩ h
  obtain rfl : s = s' := Subtype.ext (sub_right_injective (DFunLike.congr_fun h 0))
  obtain rfl | hs := eq_or_ne s 0
  · exact (γ.apply_zero (σ z)).trans (γ.apply_zero (σ z')).symm
  · have : z = z' := stdSimplex.ext (funext fun i =>
      mul_left_cancel₀ (fun h => hs (Subtype.ext h)) (DFunLike.congr_fun h i.succ))
    rw [this]

end Published2.GeodesicCone
