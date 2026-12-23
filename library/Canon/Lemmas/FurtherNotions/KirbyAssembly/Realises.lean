/-
Relative 2-handlebodies that realise normal forms of Kirby tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws
import Canon.Lemmas.FurtherNotions.KirbyHandles.NormalForm
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard

/-!
# Realisation of normal forms

A normal form of Kirby tangles lists the numbers of strands of its standing 1-handles, and an
undotted tangle starts from their feet.  A relative 2-handlebody realises it when it is built from a
framed tangle that this undotted tangle draws.

## Main definitions

* `FurtherNotions.KirbyHandles.NormalForm.legNumber`: the number of strands of a standing handle.
* `FurtherNotions.KirbyHandles.NormalForm.Realises`: a relative 2-handlebody realises a normal form.
-/

open FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

variable {a b s t : ℕ}

/-- The number of strands on each foot of the standing handle `i`, counted from the left. -/
def legNumber (x : NormalForm a b) (i : ℕ) : ℕ :=
  x.states.reverse.getD i 0

/-- The relative 2-handlebody `W` **realises** the normal form `x`: it is built from a framed tangle
which the undotted tangle of `x` draws. -/
def Realises (x : NormalForm (2 * s) (2 * t)) (W : Handlebody s t) : Prop :=
  ∃ (c d : ℕ) (S : FramedTangleB c d), Undotted.Draws x.hom S ∧
    W.IsBuiltFrom x.states.length x.legNumber S

end FurtherNotions.KirbyHandles.NormalForm
