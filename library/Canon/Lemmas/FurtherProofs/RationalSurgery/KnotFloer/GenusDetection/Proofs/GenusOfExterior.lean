/-
Detection of the genus from the exteriors of minimal Seifert surfaces.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.GenusZero
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.Unoriented

/-!
# Detection of the genus from the exteriors of minimal Seifert surfaces

If for every knot of space with a Seifert surface of least positive genus `g` some parametrisation
of its image in the sphere has hat homology over the field with two elements at a grading at least
`g`, then every knot has it at the genus: no grading above the genus has homology, the genus zero
is detected apart, and detection depends on the image only.

## Main results

* `FloerAnalysis.Grid.nontrivial_gridHomology_genus_of_exterior`
-/

open Metric (sphere)
open Grid (Diagram)
open scoped Manifold DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open FurtherProofs.RationalSurgery

variable (hexterior : ∀ (k : Canon.Knot) (F : Canon.SeifertSurface k.1) (g : ℕ), 0 < g →
    k.1.HasSeifertGenus g → F.HasGenus g →
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      L.carrier = k.1.sphereImage ∧ ∃ c : ℤ, (g : ℤ) ≤ c ∧
        ∀ (n : ℕ) (G : Diagram n), G.Presents L → ∀ i : Fin n,
          Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (c : ℚ)))

include hexterior

/-- **Detection of the genus over the field with two elements.** -/
theorem nontrivial_gridHomology_genus_of_exterior
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (n : ℕ) (G : Diagram n) (hG : G.Presents K) (i : Fin n) :
    Nontrivial (⨁ d : ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => ((Knot.genus K : ℤ) : ℚ)) := by
  classical
  rcases (Knot.genus K).eq_zero_or_pos with h0 | hpos
  · exact nontrivial_gridHomology_of_genus_eq_zero h0 G hG i
  obtain ⟨k, F, hk, hg, hF⟩ := exists_minimal_seifertSurface K
  obtain ⟨L, hL, c, hgc, hc⟩ := hexterior k.toPeriodOneKnot F _ hpos hg hF
  have hne := nontrivial_gridHomology_of_unorientedEquivalent
    (hk.unorientedEquivalent_of_carrier_eq hL) hc
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨S⟩ := _root_.Grid.nonempty_signAssignment (m + 2)
  obtain ⟨e, he⟩ := (DirectSum.nontrivial_iff_exists _).1 (hne _ G hG i)
  have he2 := he
  rw [← G.gridHomology_eq_of_two_eq_zero (by decide) S.sign] at he2
  obtain ⟨e', he'⟩ := G.exists_nontrivial_gridHomology_of_zmod S {i} _ he2
  have hle := G.le_genus_of_nontrivial K hG S i ((DirectSum.nontrivial_iff_exists _).2 ⟨e', he'⟩)
  rw [le_antisymm hgc hle]
  exact hne _ G hG i

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
