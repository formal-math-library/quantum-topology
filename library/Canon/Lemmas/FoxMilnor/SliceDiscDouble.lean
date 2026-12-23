/-
The double of a slice disc is an embedded 2-sphere in the 4-sphere.
-/
import Canon.Lemmas.FoxMilnor.DoubleSphere
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# The double of a slice disc

A slice disc `D` in the closed unit ball of `ℝ⁴` is the image of the closed unit disc under a
continuous injective map that sends exactly the unit circle to the unit sphere
(`FoxMilnor.exists_embedding_range_eq_of_isSliceDisc`).  Doubling that map shows that the double
of `D` in the unit sphere of `ℝ⁵` is the image of a topological embedding of the unit sphere of
`ℝ³` (`FoxMilnor.exists_isEmbedding_range_eq_double`).
-/

open Metric Set TopManifold

namespace FoxMilnor

/-- A slice disc in the closed unit ball of `ℝ⁴` is the image of the closed unit disc under a
continuous injective map that sends exactly the unit circle to the unit sphere. -/
theorem exists_embedding_range_eq_of_isSliceDisc
    {D K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSliceDisc D K) :
    ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous g ∧ Function.Injective g ∧ range g = D ∧
        ∀ p, ‖(g p : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hK := h.boundary_eq_inter_sphere
  obtain ⟨-, e, he⟩ := h
  refine ⟨fun p => (e p : D), continuous_subtype_val.comp e.continuous,
    Subtype.val_injective.comp e.injective, ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (e p).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  · have hmem : ((e p : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K := by
      rw [hK]
      exact ⟨(e p).2, hp⟩
    rw [← he] at hmem
    obtain ⟨q, hq, hqp⟩ := hmem
    rw [← e.injective (Subtype.ext hqp)]
    exact hq
  · have hmem : ((e p : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K := by
      rw [← he]
      exact ⟨p, hp, rfl⟩
    rw [hK] at hmem
    exact hmem.2

/-- The double of a slice disc in the closed unit ball of `ℝ⁴` is the image of a topological
embedding of the unit sphere of `ℝ³` in the unit sphere of `ℝ⁵`. -/
theorem exists_isEmbedding_range_eq_double
    {D K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSliceDisc D K) :
    ∃ σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      Topology.IsEmbedding σ ∧ range σ = double 4 D := by
  obtain ⟨g, hg, hi, rfl, hb⟩ := exists_embedding_range_eq_of_isSliceDisc h
  exact ⟨doubleMap g, isEmbedding_doubleMap g hg hi hb, range_doubleMap g fun p => (hb p).2⟩

end FoxMilnor
