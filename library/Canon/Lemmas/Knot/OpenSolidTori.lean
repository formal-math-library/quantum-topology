/-
Disjoint open solid tori around the components of a link.
-/
import Canon.Lemmas.Knot.TubeProduct
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open solid tori of a tube

The images of the parametrizations of a tube are disjoint open sets, each an open embedding of
the product of the circle and the open disc that carries the core circle onto its component.

## Main results

* `Knot.Tube.exists_openSolidTori`: these open embeddings.
-/

open scoped Manifold
open Set Metric Topology Real

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A tube gives pairwise disjoint open solid tori whose core circles are the components, with
the angle as the parameter of the circle. -/
theorem exists_openSolidTori (T : Tube L) :
    ∃ e : Fin n → Circle × ball (0 : ℂ) 1 → M, (∀ i, IsOpenEmbedding (e i)) ∧
      (∀ i t, e i (Circle.exp t, ⟨0, mem_ball_self one_pos⟩) = L i t) ∧
      ∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j)) := by
  let c : Circle ≃ₜ AddCircle (2 * π) := AddCircle.homeomorphCircle'.symm
  let u : ball (0 : ℂ) 1 ≃ₜ ℂ := (Homeomorph.unitBall (E := ℂ)).symm
  refine ⟨fun i q => T.circleMap i (c q.1, u q.2), fun i =>
    (T.isOpenEmbedding_circleMap i).comp (c.prodCongr u).isOpenEmbedding, fun i t => ?_,
    fun i j hij => ?_⟩
  · have hc : c (Circle.exp t) = (t : AddCircle (2 * π)) :=
      (Homeomorph.symm_apply_eq _).2 (by simp [AddCircle.homeomorphCircle'_apply_mk])
    have hu : u ⟨0, mem_ball_self one_pos⟩ = 0 := by
      rw [show u = (Homeomorph.unitBall (E := ℂ)).symm from rfl, Homeomorph.symm_apply_eq]
      exact Subtype.ext (by simp)
    show T.circleMap i (c (Circle.exp t), u _) = L i t
    rw [hc, hu, circleMap_coe]
    exact T.core i t
  · have : ∀ k, range (fun q : Circle × ball (0 : ℂ) 1 => T.circleMap k (c q.1, u q.2)) ⊆
        range (T k) := fun k => by
      rw [← range_circleMap]
      exact range_comp_subset_range (fun q : Circle × ball (0 : ℂ) 1 => (c q.1, u q.2)) (T.circleMap k)
    refine Disjoint.mono (this i) (this j) (disjoint_left.2 ?_)
    rintro _ ⟨⟨s, w⟩, rfl⟩ ⟨⟨t, w'⟩, h⟩
    exact hij (T.injective h.symm).1

end Knot.Tube

end
