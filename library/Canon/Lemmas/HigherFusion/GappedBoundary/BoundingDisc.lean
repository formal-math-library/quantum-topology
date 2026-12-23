/-
The bounding circle as the boundary of the framed disc.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarFamily

/-!
# The bounding circle bounds

The framed disc is a bordism from the empty manifold to the bounding circle.

## Main results

* `HigherFusion.discEnd_boundingDisc`: the ends of the disc.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

/-- The operator that selects the source, for `j = 0`, or the target, for `j = 1`, of the disc. -/
def discEndHom (j : Fin 2) : arrowLevel ⟶ discLevel
  | ⟨0, _⟩ => 𝟙 ⦋1⦌
  | ⟨1, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ j
  | ⟨2, _⟩ => 𝟙 ⦋0⦌

/-- **The bounding circle bounds.**  The framed disc is a 2-morphism from the empty 1-manifold to
the bounding circle. -/
theorem discEnd_boundingDisc :
    ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (discEndHom 0).op).app (op ⦋0⦌) boundingDisc).1.2 0 =
        ∅ ∧
      (((PBordFrGamma 3 3).obj (1 : ℕ)).map (discEndHom 1).op).app (op ⦋0⦌) boundingDisc =
        boundingCircle := by
  have key : ∀ j, (((PBordFrGamma 3 3).obj (1 : ℕ)).map (discEndHom j).op).app (op ⦋0⦌)
      boundingDisc = ((PlanarFamily.ofGraph isGraphBordism_disc).reindex
        fun i => (discEndHom j i).toOrderHom).toTuple := fun j => by
    rw [← PlanarFamily.toTuple_disc, ← PlanarFamily.toTuple_reindex]
    rfl
  have hI : (fun i => (discIntervals i).reindex (discEndHom 1 i).toOrderHom) = circleIntervals := by
    funext i
    fin_cases i <;> rfl
  rw [key, key, ← PlanarFamily.toTuple_circle]
  refine ⟨eq_empty_iff_forall_notMem.2 fun z hz => ?_, PlanarFamily.toTuple_eq hI fun β => ?_⟩
  · obtain ⟨x, u, ⟨⟨hx, hbox⟩, -⟩, -⟩ := (PlanarFamily.mem_graphInf _).1 hz
    have h1 : x.2.1 1 < -1 := (hbox 1).2
    have h2 : circleHeight (x.1 0, x.2.1 0) = x.2.1 1 := hx
    unfold circleHeight at h2
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.2.1 0 - 1 / 2)]
  · ext x
    change _ ∧ x.2 ∈ boxFamily (fun i => (discIntervals i).reindex (discEndHom 1 i).toOrderHom) ↔
      _ ∧ x.2 ∈ boxFamily circleIntervals
    rw [hI]
    rfl

end HigherFusion
