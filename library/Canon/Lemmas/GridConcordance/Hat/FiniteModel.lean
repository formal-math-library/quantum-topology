/-
Finitely generated models of the hat complexes of grid diagrams of knots.
-/
import Canon.GridConcordance.HatComplex
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.EulerCharacteristic.AssociatedGraded
import Canon.Lemmas.GridConcordance.Hat.Graded

/-!
# Finitely generated models of `Ĉ(G)`

## Main results

* `GridConcordance.exists_hatModel`: `Ĉ(G)` of a knot is filtered homotopy equivalent to a
  finitely generated complex whose differential strictly lowers the level.
-/

open Grid
open scoped Manifold

namespace GridConcordance

variable {n : ℕ} {G : Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Finite models.**  For a grid diagram of a knot and any column, `Ĉ(G)` is filtered homotopy
equivalent to a finitely generated complex whose differential strictly lowers the level. -/
theorem exists_hatModel (hG : G.Presents K) (i : Fin n) :
    ∃ C : FilteredComplex,
      FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
        C.grading C.filtration C.d ∧
      ∀ x, ∀ y ∈ (C.d (Finsupp.single x 1)).support, C.level y < C.level x := by
  have hc := hG.comp_eq
  have h : GradedFiltered (hatGrading G i) (hatFiltration G i) (hatDifferential G i) :=
    gradedFiltered_hat G i hc
  refine h.exists_filteredComplex (exists_hatFiltration_eq_top G i hc)
    ((finite_setOf_nontrivial_hatPieceHomology i hG).subset fun p hp => ?_) fun e m =>
    ⟨hatFiltration G i m ⊓ hatGrading G i e, finiteDimensional_level_inf_hatGrading G i m e,
      le_sup_of_le_right inf_le_left⟩
  refine Submodule.Quotient.nontrivial_iff.2 fun htop => hp fun x hx => ?_
  obtain ⟨⟨hxF, hxP⟩, hdx⟩ := hx
  have hmem : (⟨x, ⟨hxP, hxF⟩, hdx⟩ : gradedPieceCycles (hatGrading G i)
      (hatFiltration G i)
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) p.1 p.2) ∈
      (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
  rw [← htop] at hmem
  obtain ⟨_, ⟨u, ⟨huP, huF⟩, rfl⟩, r, ⟨hrP, hrF⟩, hur⟩ := Submodule.mem_sup.1 hmem
  have hur' : hatDifferential G i u + r = x := hur
  rw [← hur', add_comm (hatDifferential G i u) r]
  exact Submodule.add_mem_sup ⟨hrF, hrP⟩ (Submodule.mem_map_of_mem ⟨huF, huP⟩)

end GridConcordance
