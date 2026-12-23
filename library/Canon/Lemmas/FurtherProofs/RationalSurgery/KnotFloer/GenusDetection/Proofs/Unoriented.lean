/-
Detection at an Alexander grading depends on the image of the knot only.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift
import Canon.Lemmas.GridConcordance.Symmetry.Reverse
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.TileSurface.Nonvanishing

/-!
# Detection for knots isotopic up to the direction

A hat complex of a knot is one of the reversed knot.  So if of two knots of the three-sphere that
are isotopic up to the direction one has, in every grid diagram, hat homology over the field with
two elements at an Alexander grading, so has the other.  A Seifert surface of least genus may thus
be taken on any parametrisation of the image.

## Main results

* `FloerAnalysis.Grid.nontrivial_gridHomology_of_unorientedEquivalent`
* `FloerAnalysis.Grid.exists_minimal_seifertSurface`
-/

open Metric (sphere)
open Grid (Diagram)
open scoped Manifold DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis.Grid

variable {K L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Non-trivial hat homology at a grading passes to a knot isotopic up to the direction. -/
theorem nontrivial_gridHomology_of_unorientedEquivalent
    (h : K.UnorientedEquivalent L) {s : ℤ}
    (H : ∀ (n : ℕ) (G : Diagram n), G.Presents L → ∀ i : Fin n,
      Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)))
    (n : ℕ) (G : Diagram n) (hG : G.Presents K) (i : Fin n) :
    Nontrivial (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)) := by
  classical
  rcases Knot.Link.unorientedEquivalent_iff.1 h with h₁ | h₁
  · exact H n G (hG.of_isotopic h₁) i
  obtain ⟨C, hC⟩ := exists_isHatKnotComplex hG
  have hG' := GridConcordance.presents_transpose hG
  obtain ⟨e, he⟩ := (DirectSum.nontrivial_iff_exists _).1 (H n _ (hG'.of_isotopic h₁) i)
  exact (DirectSum.nontrivial_iff_exists _).2
    ((mem_levelSupport_iff_gridHomology hC hG i s).1
      ((mem_levelSupport_iff_gridHomology hC.reverse hG' i s).2 ⟨e, he⟩))

variable (K) in
/-- A knot of space whose link in the sphere is isotopic to `K`, with a Seifert surface of least
genus, the genus of `K`. -/
theorem exists_minimal_seifertSurface :
    ∃ (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (F : Canon.SeifertSurface k.toPeriodOneKnot.1), K.IsotopicB k.toSphere ∧
        k.toPeriodOneKnot.1.HasSeifertGenus (Knot.genus K) ∧ F.HasGenus (Knot.genus K) := by
  obtain ⟨k, hk⟩ := Knot.Link.exists_isotopic_toSphere K
  have hg := (Knot.Link.hasSeifertGenus_iff_genus_of_isotopicB hk).2 rfl
  obtain ⟨F, hF⟩ := hg.1
  exact ⟨k, F, hk, hg, hF⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
