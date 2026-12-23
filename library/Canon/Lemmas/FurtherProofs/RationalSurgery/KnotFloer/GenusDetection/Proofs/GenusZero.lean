/-
Hat grid homology of a knot of genus zero at the Alexander grading zero.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.LevelBound

/-!
# Detection of the genus zero

The level support of a hat complex of a knot is not empty, is symmetric and lies below the genus,
so for a knot of genus zero it is `0`: every grid diagram of the knot has hat homology over the
field with two elements at the Alexander grading zero.

## Main results

* `FloerAnalysis.Grid.nontrivial_gridHomology_of_genus_eq_zero`.
-/

open Metric (sphere)
open Grid (Diagram)
open scoped Manifold DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis.Grid

/-- **Detection of the genus zero.** -/
theorem nontrivial_gridHomology_of_genus_eq_zero
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h0 : Knot.genus K = 0)
    {l : ℕ} (G : Diagram l) (hG : G.Presents K) (i : Fin l) :
    Nontrivial (⨁ d : ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => ((Knot.genus K : ℤ) : ℚ)) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨C, hC⟩ := exists_isHatKnotComplex hG
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero hC
  obtain ⟨a, ha⟩ := levelSupport_nonempty C hc hdc hnc
  have hle : ∀ b ∈ levelSupport C, b ≤ 0 := fun b hb => by
    simpa [h0] using le_genus_of_mem_levelSupport hC hb
  have ha0 : a = 0 := by
    have h1 := hle a ha
    have h2 := hle (-a) ((mem_levelSupport_neg_of_isHatKnotComplex hC a).1 ha)
    omega
  obtain ⟨e, he⟩ := (mem_levelSupport_iff_gridHomology hC hG i a).1 ha
  refine (DirectSum.nontrivial_iff_exists _).2 ⟨e, ?_⟩
  rw [h0, ← Int.natCast_zero] at *
  simpa [ha0] using he

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
