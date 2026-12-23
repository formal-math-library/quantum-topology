/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Pants
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Markings with trinions as pieces

A marking by graphs is a tripod form of a standard marking when each of its pieces is a sphere with
three punctures.

## Main result

* `FurtherNotions.LegoGraph.exists_isStandard_of_isOfType`: the standard marking.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherNotions.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {N : FurtherTheory.Marking X}

/-- **Maximal markings are tripod forms.**  A marking by graphs all of whose pieces are trinions is
a tripod form of a standard marking. -/
theorem exists_isStandard_of_isOfType
    (hN : ∀ P, IsCutComponent I N.curves P → IsOfType P 0 0 3) :
    ∃ M : Surface.Marking X, M.IsStandard ∧ IsTripodForm M N := by
  refine exists_isStandard_of_card fun x hx => ?_
  rcases N.exists_chart x hx with ⟨R, a, G, D, φ, hG, hφ, hxφ, he, -⟩ | ⟨h, -⟩
  · obtain ⟨ha, hd, v, hv, hv', -⟩ := id hG
    have hR := FurtherTheory.half_lt_of_vertex hv hv'
    have h := (hN _ hφ.2.2.1).type_unique (FurtherTheory.Marking.isOfType_image (by linarith)
      (fun z hz => (ha z hz).2) hd hφ)
    exact ⟨R, a, G, D, φ, hG, by omega, hφ, hxφ, he⟩
  · exact absurd ((hN _ ⟨x, hx, rfl⟩).type_unique h).2.2 (by norm_num)

end FurtherNotions.LegoGraph
