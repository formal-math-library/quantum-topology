import Canon.Lemmas.Jacobi.Wheeling.Contract

/-!
# The relations of the glued diagram in a sum of glued diagrams

The sum of all ways of gluing an open diagram into a diagram, each leg at a prescribed site,
respects the antisymmetry and IHX relations of the open diagram. When all legs are glued at one
site, the sum is the diagrammatic differential operator.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S) (k : Type*) [CommRing k]
  (κ : S → SiteKind) (A : C.L → S)

/-- The sum of the glued diagrams changes sign when the cyclic order at a vertex of the glued
open diagram is reversed. -/
theorem glueSum_swapSlots_left (v : C.V) {i j : Fin 3} (hij : i ≠ j) :
    (C.swapSlots v i j).glueSum k κ A D = - C.glueSum k κ A D := by
  unfold glueSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_neg (and_congr Iff.rfl (glueAdmissible_swapSlots_left_iff C D φ v i j))
    fun h h' => of_glueInto_swapSlots_left C D φ k _ v hij h.2 h'.2

/-- The sum of the glued diagrams respects the IHX relation in the glued open diagram. -/
theorem glueSum_ihx_left (v w : C.V) (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    C.glueSum k κ A D = (C.ihxSwap v w 1 hC (by decide)).glueSum k κ A D
      + (C.ihxSwap v w 2 hC (by decide)).glueSum k κ A D := by
  unfold glueSum
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact dite_zero_add
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_left_iff C D φ v w 1 hC (by decide)))
    (and_congr Iff.rfl (glueAdmissible_ihxSwap_left_iff C D φ v w 2 hC (by decide)))
    fun h h1 h2 => of_glueInto_ihx_left C D φ k _ v w hC hvw h.2 h1.2 h2.2

/-- Gluing all legs at one site is the diagrammatic differential operator. -/
theorem glueSum_const (s : S) : C.glueSum k κ (fun _ => s) D = C.diffOp k κ s D := by
  unfold glueSum diffOp
  exact Finset.sum_congr rfl fun φ _ => by congr

end TangleDiagram

end Jacobi
