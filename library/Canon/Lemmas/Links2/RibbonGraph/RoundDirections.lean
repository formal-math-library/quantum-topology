/-
The two directions of the round circle of the 3-sphere.
-/
import Canon.Lemmas.Links2.RibbonGraph.Annuli
import Canon.Lemmas.RibbonGraph.RoundGraph

/-!
# The two directions of the round circle

## Main results

* `Published2.RibbonGraph.exists_mem_strands_roundGraph`: a point of the round circle of the
  3-sphere at which the circle and the circle run the other way have opposite tangent vectors.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold

universe v u

namespace Published2.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- At a point of the round circle of the 3-sphere, which lies on an annulus, the circle and the
circle run the other way have opposite tangent vectors. -/
theorem exists_mem_strands_roundGraph (X : C) (d : Bool) :
    ∃ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (τ n : TangentSpace (𝓡 3) x),
      x ∈ ⋃₀ annuli (roundGraph X d) ∧
      (⟨x, τ, n, X⟩ : Σ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ (roundGraph X d).strands ∧
      (⟨x, -τ, n, X⟩ : Σ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ (roundGraph X !d).strands := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨_, _, _, ⟨_, ⟨roundDrawing X d, rfl, (0 : Fin 1), rfl, rfl⟩,
      chart_strand_mem_edge (roundDrawing X d) (0 : Fin 1) h0⟩,
    (roundDrawing X d).mem_strands_graph_iff.2
      ⟨(0 : Fin 1), 0, h0, 1, one_pos, 1, one_pos, 0, rfl⟩,
    (roundDrawing X !d).mem_strands_graph_iff.2
      ⟨(0 : Fin 1), 0, h0, 1, one_pos, 1, one_pos, 0, ?_⟩⟩
  refine sigma_tangent_ext rfl (Prod.ext ?_ rfl)
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand 0)
  show -L ((1 * outward d) • deriv roundStrand 0) = L ((1 * outward !d) • deriv roundStrand 0)
  rw [← map_neg, ← neg_smul]
  cases d <;> simp [outward]

end Published2.RibbonGraph
