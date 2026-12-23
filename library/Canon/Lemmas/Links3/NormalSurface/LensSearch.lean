/-
There is no almost normal sphere in a lens space.
-/
import Canon.Lemmas.NormalSurface.Gluing.WeightBound
import Canon.Lemmas.NormalSurfaces.Crushing.Fallback
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.Lemmas.NormalSurfaces.Tube.TwoVertices

/-!
# The search for an almost normal sphere in a lens space

A lens space with fundamental group of order five is triangulated by one tetrahedron.  The matching
equations have no solution with an octagon, and a sphere with a tube between discs of two types
would need two vertices.  So there is no almost normal sphere.

* `Published3.LensSearch.isEmpty_homeomorph_sphere`
-/

namespace Published3.LensSearch

open Metric NormalSurface TetrahedralGluing NormalSurfaces

/-- No almost normal surface has an octagon. -/
theorem not_isOctagonalAlmostNormalSurface (S : Set fallbackGluing.space) :
    ¬ fallbackGluing.IsOctagonalAlmostNormalSurface S := fun hS => by
  obtain ⟨x, -, hx, hc, ho⟩ := hS.exists_coordinates
  simp only [octagonCount, Fin.sum_univ_one] at ho
  have hq : ∀ k : Fin 10, 4 ≤ k.val → k.val < 7 → x (0, k) = 0 := fun k h4 h7 => by
    have h : ∀ l : Fin 10, 7 ≤ l.val → x (0, k) = 0 ∨ x (0, l) = 0 := fun l hl =>
      hc 0 k l h4 (h4.trans (h7.le.trans hl)) fun e => by omega
    have h7 := h 7 (by decide)
    have h8 := h 8 (by decide)
    have h9 := h 9 (by decide)
    omega
  have q4 := hq 4 (by decide) (by decide)
  have q5 := hq 5 (by decide) (by decide)
  have q6 := hq 6 (by decide) (by decide)
  have h := (fallbackGluing.solvesAll_matchingEquations_iff x).1 hx
  have e01 := h (0, 0) 1
  have e20 := h (0, 2) 0
  have e21 := h (0, 2) 1
  simp [arcSum, Fin.sum_univ_succ, arcNumber, fallbackGluing, fallbackFace, fallbackMap]
    at e01 e20 e21
  omega

/-- **There is no almost normal sphere in the lens space**, unless its tube joins parallel discs. -/
theorem isEmpty_homeomorph_sphere {S : Set fallbackGluing.space}
    (hS : fallbackGluing.IsAlmostNormalSurface S) (ht : ¬ fallbackGluing.HasParallelTube S) :
    IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine not_nonempty_iff.1 fun h => ?_
  obtain ⟨t₀, A, B, hA | hA, hB, hAB, hpart, hrest⟩ := hS
  · exact not_isOctagonalAlmostNormalSurface S ⟨t₀, A, B, hA, hB, hAB, hpart, hrest⟩
  · obtain ⟨t, a, b, -, hab⟩ := exists_vertex_ne_of_tubed_sphere hasNoReversedEdge_fallbackGluing hA
      (not_isParallelTubedPiece ht hB hAB hpart) hB hAB hpart hrest h
        forall_normalSphere_fallbackGluing
    obtain rfl : t = 0 := Subsingleton.elim t 0
    exact hab ((vertex_fallbackGluing a).trans (vertex_fallbackGluing b).symm)

end Published3.LensSearch
