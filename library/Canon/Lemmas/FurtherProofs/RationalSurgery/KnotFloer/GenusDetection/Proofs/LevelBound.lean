/-
The levels of hat homology of a knot over the field with two elements are at most the genus.
-/
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift
import Canon.Lemmas.Grid.PrimeCoefficients
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.TileSurface.Proofs.Exists

/-!
# A bound on the levels

A level at which a hat complex of a knot has homology over the field with two elements is one of
integral grid homology, so it is at most the genus of the knot.

## Main results

* `FloerAnalysis.Grid.le_genus_of_mem_levelSupport`.
-/

open GridConcordance
open Metric (sphere)
open scoped Manifold DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis.Grid
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A level of hat homology over the field with two elements is at most the genus. -/
theorem le_genus_of_mem_levelSupport {C : GridConcordance.FilteredComplex}
    (hC : IsHatKnotComplex K C) {a : ℤ} (ha : a ∈ levelSupport C) : a ≤ (Knot.genus K : ℤ) := by
  classical
  obtain ⟨l, G, hG⟩ := hC.1
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨S⟩ := _root_.Grid.nonempty_signAssignment (m + 2)
  obtain ⟨e, he⟩ := (mem_levelSupport_iff_gridHomology hC hG 0 a).1 ha
  rw [← G.gridHomology_eq_of_two_eq_zero (by decide) S.sign] at he
  obtain ⟨e', he'⟩ := G.exists_nontrivial_gridHomology_of_zmod S {0} _ he
  exact G.le_genus_of_nontrivial K hG S 0 ((DirectSum.nontrivial_iff_exists _).2 ⟨e', he'⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
