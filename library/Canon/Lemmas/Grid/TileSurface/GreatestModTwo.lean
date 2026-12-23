/-
Lemmas only: hat homology modulo two in grading the genus gives genus detection over the integers.
-/
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.PrimeCoefficients
import Canon.Lemmas.Grid.TileSurface.Exists

/-!
# Genus detection over the integers from genus detection modulo two

If hat grid homology modulo two of a diagram of a knot is not zero in Alexander grading the genus,
then the genus is the greatest grading of nonzero integral hat homology of that diagram.
-/

open scoped DirectSum Manifold

namespace Grid.Diagram

/-- **Genus detection over the integers from genus detection modulo two.** -/
theorem isGreatest_genus_of_nontrivial_gridHomology_zmod_two
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {m : ℕ} (G : Diagram m) (hG : G.Presents K) (S : SignAssignment m) (i : Fin m)
    (hne : Nontrivial (⨁ d : ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => ((Knot.genus K : ℤ) : ℚ))) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (t : ℚ))}
      (Knot.genus K : ℤ) := by
  classical
  refine ⟨?_, fun t ht => G.le_genus_of_nontrivial K hG S i ht⟩
  obtain ⟨d, hd⟩ := (DirectSum.nontrivial_iff_exists _).1 hne
  rw [← G.gridHomology_eq_of_two_eq_zero (by decide) S.sign] at hd
  obtain ⟨e, he⟩ := G.exists_nontrivial_gridHomology_of_zmod S {i} _ hd
  exact (DirectSum.nontrivial_iff_exists _).2 ⟨e, he⟩

end Grid.Diagram
