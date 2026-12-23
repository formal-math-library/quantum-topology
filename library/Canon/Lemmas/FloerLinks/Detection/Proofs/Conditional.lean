/-
Detection of the unlink by the Khovanov module, from layered presentations of links.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.Proofs.GenusGrading
import Canon.Lemmas.FloerLinks.Detection.Proofs.SplitOfLayered
import Canon.Lemmas.FloerLinks.Detection.Proofs.Unknot
import Canon.Lemmas.Knot.TrivialLink

/-!
# Detection of the unlink from layered presentations

Layered presentations of knots whose double grading is at least twice the genus give genus
detection over `ℚ`, hence the Khovanov homology over two elements detects the unknot.  With the
detection of split links this gives, granted also layered presentations of all links that are not
split, detection of the unlink.

## Main results

* `FloerLinks.Detection.rankTwoImpliesUnknot_of_layered`: dimension two forces the unknot.
* `FloerLinks.Detection.detects_trivialLink_of_layered`: detection of the unlink.
-/

open scoped Manifold
open Metric Diagram KhovanovB

namespace FloerLinks.Detection

variable (hlayer : ∀ {l : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l),
  2 ≤ l → ¬ IsSplit L → Nonempty (LayeredPresentation L))
  (hknot : ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    ∃ P : LayeredPresentation K, 2 * (Knot.genus K : ℤ) ≤ P.doubleGrading)

include hknot

/-- **Dimension two forces the unknot**, from layered presentations of knots. -/
theorem rankTwoImpliesUnknot_of_layered : Reduction.RankTwoImpliesUnknot :=
  fun _ _ _ hD h =>
    (isotopicB_unknot_of_finrank_totalHomology_le_two
      (genusDetection_of_two_mul_genus_le hknot) hD h.le).trans
      Knot.trivialLink_one_isotopic_unknot.symm.toSphere

include hlayer in
/-- **The module detects the unlink**, from layered presentations. -/
theorem detects_trivialLink_of_layered {m : ℕ} (hm : 1 ≤ m)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin m) (p : Fin m → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin m) (e' : D'.Component ≃ Fin m)
      (p : Fin m → D.Edge) (p' : Fin m → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) ∧
    (∃ (D' : PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin m) (p' : Fin m → D'.Edge),
      D'.IsNumberedDiagramOfSphere o' (Knot.trivialLink m).toSphere e' ∧
        IsBasepointFamily D' e' p') ∧
    ∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin m) (e' : D'.Component ≃ Fin m)
      (p : Fin m → D.Edge) (p' : Fin m → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e →
      D'.IsNumberedDiagramOfSphere o' (Knot.trivialLink m).toSphere e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      (letI := basepointModule (ZMod 2) D p
       letI := basepointModule (ZMod 2) D' p'
       Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin m)]
        TotalHomology (ZMod 2) D')) →
      L.IsotopicB (Knot.trivialLink m).toSphere :=
  ⟨exists_numberedDiagram_basepointFamily L,
    fun _ _ _ _ _ _ p p' hD hD' hp hp' =>
      nonempty_basepointModule_linearEquiv hD hD' p p' fun i => (hp i).trans (hp' i).symm,
    exists_numberedDiagram_basepointFamily (Knot.trivialLink m).toSphere,
    fun _ _ _ _ _ _ _ _ hD hD' hp hp' hΦ =>
      Reduction.detects_trivialLink_of_split_of_unknot (freeImpliesSplit_of_layered hlayer)
        (rankTwoImpliesUnknot_of_layered hknot) hm L hD hD' hp hp' hΦ⟩

end FloerLinks.Detection
