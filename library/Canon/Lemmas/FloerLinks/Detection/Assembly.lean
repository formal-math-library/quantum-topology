/-
The Khovanov module detects split links, granted that a free module forces splitting.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Khovanov.BasepointAction
import Canon.Knot.Sphere
import Canon.Knot.SplitLink
import Mathlib.Algebra.Field.ZMod
import Canon.Lemmas.FloerLinks.Basepoint.SplitFree

/-!
# Split links from free Khovanov modules

The existence of diagrams with marked points, the independence of the module and the direction
from split to free are proved; so the detection of split links by the Khovanov module follows from
the one direction from free to split.

## Main results

* `FloerLinks.Detection.isSplitLink_iff_of_split_of_free`: the theorem from that direction.
-/

open scoped Manifold
open Metric Diagram KhovanovB

namespace FloerLinks.Detection

/-- **The module detects split links**, granted that a module free over the algebra of two marked
points on different components forces the link to split. -/
theorem isSplitLink_iff_of_split_of_free {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hsplit : ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p → ∀ i j : Fin n, i ≠ j →
      (letI := basepointModule (ZMod 2) D ![p i, p j]
       Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) →
      ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e ∧ IsBasepointFamily D e p) ∧
    (∀ (D D' : PD) (o : D.Orientation) (o' : D'.Orientation)
      (e : D.Component ≃ Fin n) (e' : D'.Component ≃ Fin n)
      (p : Fin n → D.Edge) (p' : Fin n → D'.Edge),
      D.IsNumberedDiagramOfSphere o L e → D'.IsNumberedDiagramOfSphere o' L e' →
      IsBasepointFamily D e p → IsBasepointFamily D' e' p' →
      letI := basepointModule (ZMod 2) D p
      letI := basepointModule (ZMod 2) D' p'
      Nonempty (TotalHomology (ZMod 2) D ≃ₗ[BasepointAlgebra (ZMod 2) (Fin n)]
        TotalHomology (ZMod 2) D')) ∧
    ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n) (p : Fin n → D.Edge),
      D.IsNumberedDiagramOfSphere o L e → IsBasepointFamily D e p →
      ((∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
          L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) ↔
        ∃ i j : Fin n, i ≠ j ∧
          letI := basepointModule (ZMod 2) D ![p i, p j]
          Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D)) := by
  refine ⟨exists_numberedDiagram_basepointFamily L,
    fun D D' o o' e e' p p' hD hD' hp hp' => ?_, fun D o e p hD hp => ⟨?_, ?_⟩⟩
  · exact nonempty_basepointModule_linearEquiv hD hD' p p' fun i => (hp i).trans (hp' i).symm
  · rintro ⟨L₀, hiso, hs⟩
    exact Basepoint.exists_free_basepointModule_of_isSplitLink (ZMod 2) hiso hs hD hp
  · rintro ⟨i, j, hij, hfree⟩
    exact hsplit D o e p hD hp i j hij hfree

end FloerLinks.Detection
