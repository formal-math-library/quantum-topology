import Mathlib.Logic.Equiv.Sum

/-!
# The names that two sets of legs share

Two graphs have legs named by `J ⊕ L` and by `J ⊕ M`.  The map that exchanges the two copies of the
shared names `J` and fixes the other names is an involution, and its fixed points are `L ⊕ M`.

## Main definitions

* `Published2.JacobiDiagram.exchangeShared J L M`: the exchange of the two copies of `J`.
* `Published2.JacobiDiagram.unsharedEquiv J L M`: its fixed points are the other names.
-/

namespace Published2.JacobiDiagram

variable {J L M : Type*}

/-- The map of the legs of two graphs that exchanges the two legs of each shared name in `J` and
fixes the legs with other names. -/
def exchangeShared (J L M : Type*) : (J ⊕ L) ⊕ (J ⊕ M) → (J ⊕ L) ⊕ (J ⊕ M)
  | Sum.inl (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inl j) => Sum.inl (Sum.inl j)
  | Sum.inl (Sum.inr l) => Sum.inl (Sum.inr l)
  | Sum.inr (Sum.inr m) => Sum.inr (Sum.inr m)

/-- Exchanging the legs of each shared name twice changes nothing. -/
theorem exchangeShared_involutive (J L M : Type*) :
    Function.Involutive (exchangeShared J L M) := by
  rintro ((j | l) | (j | m)) <;> rfl

/-- The legs that the exchange of the shared names fixes are those with other names. -/
def unsharedEquiv (J L M : Type*) : {x // exchangeShared J L M x = x} ≃ L ⊕ M where
  toFun
    | ⟨Sum.inl (Sum.inr l), _⟩ => Sum.inl l
    | ⟨Sum.inr (Sum.inr m), _⟩ => Sum.inr m
    | ⟨Sum.inl (Sum.inl _), h⟩ => nomatch h
    | ⟨Sum.inr (Sum.inl _), h⟩ => nomatch h
  invFun
    | Sum.inl l => ⟨Sum.inl (Sum.inr l), rfl⟩
    | Sum.inr m => ⟨Sum.inr (Sum.inr m), rfl⟩
  left_inv
    | ⟨Sum.inl (Sum.inr _), _⟩ => rfl
    | ⟨Sum.inr (Sum.inr _), _⟩ => rfl
    | ⟨Sum.inl (Sum.inl _), h⟩ => nomatch h
    | ⟨Sum.inr (Sum.inl _), h⟩ => nomatch h
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

end Published2.JacobiDiagram
