/-
Khovanov homology over two elements detects the unknot, granted rational genus detection.
-/
import Canon.Khovanov.BasepointAction
import Canon.Khovanov.Detection.Proofs.RankThree
import Canon.KnotFloer.KhovanovSpectralSequence.Proofs.RankInequality
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Khovanov.PlanarLeeGrading
import Canon.Lemmas.Khovanov.ReducedRank
import Canon.Lemmas.Knot.GenusZero
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Detection of the unknot by Khovanov homology modulo two

A knot whose Khovanov homology over the field with two elements has total dimension at most two
has reduced Khovanov homology over `ℚ` of dimension at most one.  By the rank inequality of
Dowlin its hat grid homology over `ℚ` has dimension at most one.  Granted that this homology is
not zero in the Alexander grading of the genus, for a knot and its mirror image, the gradings `g`
and `-g` carry classes, so the genus is zero and the knot is trivial.

## Main results

* `FloerLinks.Detection.genus_eq_zero_of_finrank_totalHomology_le_two`: the genus vanishes.
* `FloerLinks.Detection.isotopicB_unknot_of_finrank_totalHomology_le_two`: the knot is trivial.
-/

open scoped Manifold DirectSum
open Metric Diagram

namespace FloerLinks.Detection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : PD} {o : D.Orientation}
  (hgenus : ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
    (G : Grid.Diagram n), G.Presents K' → ∀ (S : Grid.SignAssignment n) (c : Fin n),
      Nontrivial (⨁ d : ℤ, G.gridHomology ℚ S.sign {c} d fun _ => ((Knot.genus K' : ℕ) : ℚ)))

include hgenus

/-- A knot whose Khovanov homology over two elements has dimension at most two has genus zero,
granted rational genus detection. -/
theorem genus_eq_zero_of_finrank_totalHomology_le_two (hD : D.IsDiagramOfSphere o K)
    (h : Module.finrank (ZMod 2) (KhovanovB.TotalHomology (ZMod 2) D) ≤ 2) :
    Knot.genus K = 0 := by
  obtain ⟨n, G, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  obtain ⟨a⟩ := KhovanovB.CubeDegree.nonempty_edge_of_numComponents_eq_one hD.numComponents_eq
  set c : Fin n := ⟨0, hn⟩
  have hfloer := ((KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov_proved K).2.2.2.2
    D o hD a _ (FurtherNotions.KnotFloer.isHatHomology_gridHomology hG S c)).2.2
  have hred := KhovanovB.finrank_directSum_reducedHomology_rat_le_half a o
  rw [KhovanovB.finrank_directSum_homology (ZMod 2) hD.isPlanar o] at hred
  replace hred := hred.trans h
  obtain ⟨t, r, ε, p, q, hp, hq, hp0, hq0, hpg, hqg, hsum, -, -, -, -⟩ :=
    KnotFloer.exists_classes_of_genus hgenus hD hG S c
  by_contra hne
  have hpq : p ≠ q := fun e => hne (by subst e; omega)
  have hle : r p + r q ≤ ∑ b ∈ t, r b := by
    rw [← Finset.sum_pair (f := r) hpq]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
  omega

/-- **Khovanov homology over two elements detects the unknot**, granted rational genus
detection: a knot with total dimension at most two is isotopic to the unknot. -/
theorem isotopicB_unknot_of_finrank_totalHomology_le_two (hD : D.IsDiagramOfSphere o K)
    (h : Module.finrank (ZMod 2) (KhovanovB.TotalHomology (ZMod 2) D) ≤ 2) :
    K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  exact hk.trans ((Knot.genus_eq_zero_iff_isotopic_unknot k).1 (by
    rw [← Knot.genus_toSphere, ← Knot.genus_eq_of_isotopic_sphere hk]
    exact genus_eq_zero_of_finrank_totalHomology_le_two hgenus hD h)).toSphere

end FloerLinks.Detection
