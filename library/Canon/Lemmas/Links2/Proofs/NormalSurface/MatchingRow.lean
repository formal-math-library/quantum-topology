/-
The coefficients of the matching equations: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.NormalSurface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.VertexBound
import Canon.Published2.NormalSurface.VertexSolution

/-!
# The coefficients of the matching equations

The matching equations for the normal coordinates of surfaces in a triangulated 3-manifold are
linear.  The proofs and the official notion give them the same coefficients.

## Main results

* `Published2.Links.NormalSurface.matchingRow_eq_matchingCoefficient`.
-/

open Finset

namespace Published2.Links.NormalSurface

variable {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)

/-- **The coefficients of the matching equations.**  For every triangulation, all tetrahedra `s` and
`t`, every corner `a` of a set `F` of vertices and every disc type, the coefficient in the matching
equation that the proofs use is the official one. -/
theorem matchingRow_eq_matchingCoefficient (s t : Finset (Fin T.numVertices))
    {F : Finset (Fin T.numVertices)} {a : Fin T.numVertices} (ha : a ∈ F) (d : T.NormalDiscType) :
    T.matchingRow s t F a d =
      NormalSurface.matchingCoefficient s t F a d.tetrahedron d.part := by
  classical
  have h : d.part ∩ F = F.erase a ↔ F \ d.part = {a} := by
    rw [← sdiff_singleton_eq_erase, inter_comm]
    constructor
    · intro h
      rw [← sdiff_inter_self_left, h, Finset.sdiff_sdiff_eq_self (singleton_subset_iff.2 ha)]
    · intro h
      rw [← h, sdiff_sdiff_right_self, inf_eq_inter]
  have hd : d.part ∈ NormalSurface.discTypes d.tetrahedron :=
    ((Set.ext_iff.1 (range_normalDiscType T) d.1).1 ⟨d, rfl⟩).2
  rw [NormalSurface.matchingCoefficient, NormalSurface.cornerArcs, sum_pi_single',
    Canon.Triangulation.matchingRow]
  simp only [mem_filter, hd, true_and, h]
  split_ifs <;> simp_all

end Published2.Links.NormalSurface
