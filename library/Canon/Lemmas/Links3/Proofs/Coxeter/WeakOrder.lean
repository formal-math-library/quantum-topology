import Canon.Lemmas.Coxeter.Deligne.WeakOrder
import Canon.Published3.Coxeter.WeakOrder

/-!
# Prefixes in a Coxeter group

An element of a Coxeter group is a prefix of another one, `CoxeterMatrix.IsPrefix`, exactly if it
is at most the other one in the official weak order.
-/

namespace Published3.Links.WeakOrder

/-- The prefixes of an element are the elements below it in the weak order. -/
theorem isPrefix_iff_le {B : Type*} (M : CoxeterMatrix B) (v w : M.Group) :
    M.IsPrefix v w ↔ (Coxeter.weakOrder M.toCoxeterSystem).le v w :=
  Iff.rfl

end Published3.Links.WeakOrder
