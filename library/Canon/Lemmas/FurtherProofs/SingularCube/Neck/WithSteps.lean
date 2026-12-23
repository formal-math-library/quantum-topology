/-
The orbifold of all changes of a cube with other graphs.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Turned

/-!
# Other graphs of a cube

The links of a cube lie in the surface of all their changes along the graphs of functions, which
have their steps in the shells of the balls.  The steps may be given.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.withSteps R hs`: the same orbifold, the
  graphs of which have the steps `s`.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.withSteps_graph_eq`
-/

open Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N} (R : X.Realization m)
  {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} (hs : X.AreSteps s)

/-- **The same orbifold** with the graphs which have the steps `s`. -/
def SaddleCube.Realization.withSteps : X.Realization m :=
  have h := X.isSaddleCube.exists_graphs_of_steps (m := m) hs.mem_Icc hs.eventually_eq_zero
    hs.eventually_eq_one
  { R with
    graph := h.choose
    mem_stillRegion := h.choose_spec.1
    eventually_graph_eq_outerLevel := h.choose_spec.2.1
    eventually_graph_eq_innerLevel := h.choose_spec.2.2.1
    graph_mem v i y hy := by
      rw [h.choose_spec.2.2.2.1 v i y hy]
      exact (convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc (hs.mem_Icc i y)
    graph_add_two_le := h.choose_spec.2.2.2.2 }

/-- Off the other balls the graphs have the steps `s k`. -/
theorem SaddleCube.Realization.withSteps_graph_eq (v : Fin N → Fin (m + 1)) {k : Fin N} {y : S3}
    (hy : ∀ l ≠ k, y ∉ X.ball l '' Metric.ball 0 (3 / 2)) :
    (R.withSteps hs).graph v y = outerLevel v + s k y * (innerLevel v k - outerLevel v) := by
  have h := X.isSaddleCube.exists_graphs_of_steps (m := m) hs.mem_Icc hs.eventually_eq_zero
    hs.eventually_eq_one
  by_cases hk : y ∈ X.ball k '' Metric.ball 0 (3 / 2)
  · exact h.choose_spec.2.2.2.1 v k y hk
  · rw [(hs.eventually_eq_zero k).self_of_nhdsSet y hk, zero_mul, add_zero]
    refine (h.choose_spec.2.1 v).self_of_nhdsSet y fun hy' => ?_
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy'
    obtain rfl | hlk := eq_or_ne l k
    exacts [hk hl, hy l hlk hl]

end FurtherProofs.SingularCube
