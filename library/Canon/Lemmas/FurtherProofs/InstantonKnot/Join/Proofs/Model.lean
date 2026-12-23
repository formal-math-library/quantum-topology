/-
The crossing of slices which belongs to an excision.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Cuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# Excisions of slices

## Main definition

* `FurtherProofs.InstantonKnot.Excision.IsModel E C e`: the crossing of slices `C` is that of the
  excision `E`.
-/

open Set
open FurtherProofs.InstantonKnot.Join (copy)

namespace FurtherProofs.InstantonKnot.Excision

variable {A P B : FloerSlice} (E : Excision A.marked P.marked B.marked)

/-- The crossing `C` of slices is that of the excision `E`. -/
structure IsModel
    (C : SliceCrossing (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B)
    (e : E.S ≃ₜ C.Surface) : Prop where
  collar_true (s : E.S) (x : ℝ) :
    C.collar (copy true (e s), x) = C.slice (.inl ()) (E.left (s, x))
  collar_false (s : E.S) (x : ℝ) :
    C.collar (copy false (e s), x) = C.slice (.inr ()) (E.right (s, x))
  collar'_true (s : E.S) (x : ℝ) : C.collar' (copy true (e s), x) = C.slice' () (E.fst (s, x))
  collar'_false (s : E.S) (x : ℝ) : C.collar' (copy false (e s), x) = C.slice' () (E.snd (s, x))
  glue_inl (y : A.Space) : C.glue (C.slice (.inl ()) y) = C.slice' () (E.glue (.inl y))
  glue_inr (y : P.Space) : C.glue (C.slice (.inr ()) y) = C.slice' () (E.glue (.inr y))
  exists_isProjection : ∃ θ, C.IsProjection θ ∧
    IsOddSurface C.product.marked.curve θ E.genus ∧ IsProduct E.S θ

end FurtherProofs.InstantonKnot.Excision
