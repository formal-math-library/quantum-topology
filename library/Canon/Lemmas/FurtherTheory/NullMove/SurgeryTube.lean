import Canon.Lemmas.Clasper.FramedTubes
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The points of the result of a surgery

* `FurtherTheory.NullMove.mem_or_mem_of_isFramedSurgery`: every point of the result of a surgery
  is in the image of the complement of the cores or in a new solid torus.
* `FurtherTheory.NullMove.apply_tube_of_isFramedSurgery`: the point `(s, w)` of a punctured new
  solid torus is the image of a point of the punctured old one.
-/

open scoped Manifold ContDiff Topology
open Set Clasper

namespace FurtherTheory.NullMove

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ι : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N}

/-- Every point of the result of a surgery is in the image of the complement of the cores or in a
new solid torus. -/
theorem mem_or_mem_of_isFramedSurgery (h : IsFramedSurgery o κ oN f ν) (y : N) :
    (∃ p, p ∉ GraphClasper.tubeCores κ ∧ f p = y) ∨
      ∃ x, ∃ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q = y := by
  have hy : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
      ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [h.2.2.2.2.2.2.2.2.1]
    exact mem_univ y
  rcases hy with ⟨p, hp, hy⟩ | hy
  · exact Or.inl ⟨p, hp, hy⟩
  · obtain ⟨x, q, hq, hy⟩ := mem_iUnion.1 hy
    exact Or.inr ⟨x, q, hq, hy⟩

/-- The point `(s, w)` of a punctured new solid torus is the image of a point of the punctured old
one. -/
theorem apply_tube_of_isFramedSurgery (h : IsFramedSurgery o κ oN f ν) (x : ι) (s : ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ ∧
      κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∉
        GraphClasper.tubeCores κ ∧
      f (κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I))) = ν x (s, w) := by
  have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  refine ⟨hn, h.1.notMem_tubeCores x _ (by rwa [← norm_ne_zero_iff, hn, norm_ne_zero_iff])
    (hn.trans_lt hw1).le, ?_⟩
  have e := h.2.2.2.2.2.2.2.2.2 x w.arg (-s) ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩
  rwa [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e

end FurtherTheory.NullMove
