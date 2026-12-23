import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Published2.SideLabelling.TriangleMatrix

/-!
# The matrix of one triangle

`Canon.TriangleGluing.faceSkew` counts the corners of one triangle between two edges with a sign.
It is the official matrix `Published2.SideLabelling.triangleMatrix` of the triangle with rows and
columns exchanged, for all triangles, self-folded or not.
-/

namespace Published2.Links.TriangleGluing

variable {E F : Type*} [DecidableEq E]

/-- The signed number of corners of a triangle between the edges `i` and `j` in the sense of the
proofs is the entry at `j` and `i` of the official matrix of the triangle. -/
theorem faceSkew_eq (side : F → Fin 3 → E) (f : F) (i j : E) :
    Canon.TriangleGluing.faceSkew (side f) i j = SideLabelling.triangleMatrix side f j i := by
  by_cases hf : Function.Injective (side f)
  · rw [SideLabelling.triangleMatrix, if_pos hf]
    simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
      Canon.TriangleGluing.faceSkew]
    exact Finset.sum_congr rfl fun k _ => by simp only [and_comm]
  · rw [SideLabelling.triangleMatrix, if_neg hf, Matrix.zero_apply]
    generalize side f = t at hf ⊢
    have h : t 0 = t 1 ∨ t 1 = t 2 ∨ t 2 = t 0 := by
      by_contra! h
      refine hf fun a b hab => ?_
      fin_cases a <;> fin_cases b <;> simp_all
    rw [Canon.TriangleGluing.faceSkew, Fin.sum_univ_three]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    rcases h with h | h | h <;> rw [h] <;> simp only [and_comm] <;> ring

end Published2.Links.TriangleGluing
