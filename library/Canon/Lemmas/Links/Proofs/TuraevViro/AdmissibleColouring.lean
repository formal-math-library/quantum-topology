import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Bridge.Proofs.TuraevViro.StateSum

/-!
# Admissible colourings of a triangulation

A triangulation of a 3-manifold by glued tetrahedra is defined twice, as
`TuraevViro.GluedTetrahedra` and as `Canon.GluedTriangulation`. The second kind asks that the space
be a 3-manifold with boundary; on such a space every triangulation of the first kind gives one of
the second, with the same tetrahedra and edges, and every triangulation of the second kind arises
in this way.

Across this translation the colourings `TuraevViro.GluedTetrahedra.admissibleColourings` of the
edges at a level `r` are the colourings `Canon.GluedTriangulation.IsAdmissibleColoring`, for every
level `r ≥ 2`, so for all the levels `r ≥ 3` of the state sums. Below the level `2` they differ.

## Main results

* `Published.Links.AdmissibleColouring.exists_toOtherTriangulation_eq`: every triangulation of the
  second kind arises from one of the first.
* `Published.Links.AdmissibleColouring.isAdmissibleColoring_iff`: the admissible colourings agree.
* `Published.Links.AdmissibleColouring.forall_isAdmissibleColoring_iff`: the levels at which they
  do.
-/

namespace Published.Links.AdmissibleColouring

open TuraevViro

variable {M : Type*} [TopologicalSpace M]

set_option smartUnfolding false in
/-- Every triangulation `Canon.GluedTriangulation` of a space comes from a triangulation
`TuraevViro.GluedTetrahedra` of the space. -/
theorem exists_toOtherTriangulation_eq (S : Canon.GluedTriangulation M) :
    ∃ T : GluedTetrahedra M, T.toOtherTriangulation S.boundaryHomeomorph.2.1 = S := by
  obtain ⟨G, e, hM, he⟩ := S
  obtain ⟨T, rfl⟩ := GluedTetrahedra.exists_toOtherGluing_eq G e
  have key : T.otherSpaceHomeomorph.symm.trans (T.otherSpaceHomeomorph.trans e) = e := by
    ext x
    simp
  exact ⟨{ T with homeo := T.otherSpaceHomeomorph.trans e },
    congrArg (Canon.GluedTriangulation.mk T.toOtherGluing) (Subtype.ext key)⟩

variable (T : GluedTetrahedra M) (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)

/-- **Admissible colourings.** Let `T` be a triangulation `TuraevViro.GluedTetrahedra` of a
3-manifold with boundary. At every level `r ≥ 2` a colouring of the edges satisfies
`Canon.GluedTriangulation.IsAdmissibleColoring` exactly when it lies in
`TuraevViro.GluedTetrahedra.admissibleColourings`. -/
theorem isAdmissibleColoring_iff {r : ℕ} (hr : 2 ≤ r) (c : T.toOtherGluing.Edge → ℕ) :
    (T.toOtherTriangulation hM).IsAdmissibleColoring r c ↔
      c ∘ T.otherEdgeEquiv ∈ T.admissibleColourings r := by
  classical
  rw [T.mem_admissibleColourings_iff_other hM hr, Canon.GluedTriangulation.admissibleColorings,
    Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h => ⟨fun e => Finset.mem_Iic.2 (h.1 e), h⟩, And.right⟩

/-- On a nonempty manifold the two kinds of admissible colourings agree at the level `r` exactly
when `r ≥ 2`: below this level no colouring lies in
`TuraevViro.GluedTetrahedra.admissibleColourings`, while the colouring by zeros satisfies
`Canon.GluedTriangulation.IsAdmissibleColoring`. -/
theorem forall_isAdmissibleColoring_iff [Nonempty M] (r : ℕ) :
    (∀ c, (T.toOtherTriangulation hM).IsAdmissibleColoring r c ↔
      c ∘ T.otherEdgeEquiv ∈ T.admissibleColourings r) ↔ 2 ≤ r := by
  classical
  refine ⟨fun h => ?_, fun hr => isAdmissibleColoring_iff T hM hr⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨p, -⟩ := Quot.exists_rep (T.homeo.symm x)
  have h0 := (h fun _ => 0).1 ⟨fun _ => Nat.zero_le _, fun _ => by
    simp [Canon.IsAdmissibleSextuple, Canon.IsAdmissibleTriple]⟩
  rw [GluedTetrahedra.admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset] at h0
  have h1 := Finset.mem_range.1 (h0.1 (T.edge p.1 ⟨{0, 1}, rfl⟩))
  omega

end Published.Links.AdmissibleColouring
