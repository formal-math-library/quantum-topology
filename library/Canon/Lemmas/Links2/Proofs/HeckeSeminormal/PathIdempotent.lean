/-
The idempotents of paths of Young diagrams in the proofs and the official path idempotents.
-/
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.Links2.HeckeSeminormal.PathElement
import Canon.Lemmas.VerlindeSL.AlcoveIdem
import Canon.Published.Young.StandardTableau
import Canon.Published2.HeckeSeminormal.StandardTableau

/-!
# Path idempotents in Hecke algebras

A standard tableau is a path of Young diagrams, and officially it has a path idempotent in the Hecke
algebra. The proofs use these idempotents for one tableau of each shape, at a generic parameter.
(For the paths inside an alcove, at a root of unity, see `Links2/Proofs/VerlindeSL/Words.lean`.)

## Main results

* `Published2.Links.HeckeSeminormal.addedContent_eq`: the content of a step is the content of the
  new cell;
* `Published2.Links.HeckeSeminormal.exists_shapeIdem_eq`: the idempotent of a shape is the path
  idempotent of a tableau of this shape;
* `Published2.Links.HeckeSeminormal.exists_mul_eq_shapeIdem`: up to equivalence it does not depend
  on the tableau.
-/

noncomputable section

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open Published2.HeckeSeminormal

namespace Published2.Links.HeckeSeminormal

variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

/-- **The content of a step in the alcove is the content of the new cell.** -/
theorem addedContent_eq {N l m : ℕ} {μ : KazhdanWenzl.Alc N l m} {ν : KazhdanWenzl.Alc N l (m + 1)}
    {c : ℕ × ℕ} (hc : c ∉ μ.1.1.cells) (h : ν.1.1.cells = insert c μ.1.1.cells) :
    VerlindeSL.addedContent N μ ν = Published.Young.content c := by
  rw [VerlindeSL.addedContent, h, Finset.sum_insert hc, add_sub_cancel_right]
  rfl

section Generic

variable (ht : Admissible t)

/-- **The idempotent of a shape is the path idempotent of a tableau of this shape.** -/
theorem exists_shapeIdem_eq {A : YoungDiagram} (hA : A.card = n) :
    ∃ U : StandardTableau n A, LMOV.Congruence.shapeIdem ht n A = pathIdempotent t U.1 := by
  obtain ⟨U, hU, h⟩ := LMOV.Congruence.exists_shapeIdem_eq ht hA
  exact ⟨⟨U, hU⟩, h.trans (pathIdempotent_eq_matUnit ht U).symm⟩

/-- The idempotent of a diagram that does not have as many cells as there are strands is zero. -/
theorem shapeIdem_eq_zero {A : YoungDiagram} (hA : A.card ≠ n) :
    LMOV.Congruence.shapeIdem ht n A = 0 :=
  dif_neg fun ⟨U, hU⟩ => hA (hU ▸ Std.card_shape U)

/-- The idempotent of a shape is equivalent to the path idempotent of every tableau of this shape,
so that the choice of the tableau does not matter. -/
theorem exists_mul_eq_shapeIdem {A : YoungDiagram} (V : StandardTableau n A) :
    ∃ x y, x * y = LMOV.Congruence.shapeIdem ht n A ∧ y * x = pathIdempotent t V.1 := by
  obtain ⟨U, hU, h⟩ := LMOV.Congruence.exists_shapeIdem_eq ht (V.2 ▸ Std.card_shape V.1)
  refine ⟨matUnit ht U V.1, matUnit ht V.1 U, ?_, ?_⟩
  · rw [matUnit_mul_matUnit ht (hU.trans V.2.symm) (V.2.trans hU.symm), if_pos rfl, h]
  · rw [matUnit_mul_matUnit ht (V.2.trans hU.symm) (hU.trans V.2.symm), if_pos rfl,
      pathIdempotent_eq_matUnit ht]

end Generic

end Published2.Links.HeckeSeminormal
