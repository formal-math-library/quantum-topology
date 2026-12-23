/-
Gluing patterns as bijections of ends and places.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic

/-!
# Gluing patterns

A `Canon.GluingPattern` names the two ends of the handle `i` by the pairs `(i, false)` and
`(i, true)`; the official `Surface.GluingPattern` names them by the two copies of `i` in the sum
`Fin n ⊕ Fin n`.

## Main results

* `Published3.Links.GluingPattern.equiv`: the bijection between the two kinds of pattern.
* `Published3.Links.GluingPattern.place_equiv`: each end has the same place in both.
-/

namespace Published3.Links.GluingPattern

variable {n : ℕ}

/-- The bijection between the official gluing patterns and those whose ends are named by pairs. -/
def equiv (n : ℕ) : Surface.GluingPattern n ≃ Canon.GluingPattern n where
  toFun := FactorizationHomology.Bridge.ofPattern
  invFun P :=
    { toEquiv := ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).symm.trans P.place
      lt' := P.lt }
  left_inv P := Surface.GluingPattern.ext (Equiv.ext fun x => by cases x <;> rfl)
  right_inv P := by
    obtain ⟨p, h⟩ := P
    exact (Canon.GluingPattern.mk.injEq ..).mpr (Equiv.ext fun ⟨i, b⟩ => by cases b <;> rfl)

/-- **Agreement.**  The ends `i` and `i'` have the same places in both patterns. -/
theorem place_equiv (P : Surface.GluingPattern n) (i : Fin n) :
    (equiv n P).fst i = P.toEquiv (Sum.inl i) ∧ (equiv n P).snd i = P.toEquiv (Sum.inr i) :=
  ⟨rfl, rfl⟩

end Published3.Links.GluingPattern
