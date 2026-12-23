import Canon.Other.Proofs.Lemmas.FiniteGauge.DoublePrism
import Canon.Published2.Prism.Basic

/-!
# The double prism over an edge

An edge with three labellings of its ends is a prism over a triangle: the triangle of the labels of
the first end is the bottom, that of the second end the top.

## Main results

* `Published2.Links.Prism.doublePrism_eq`: the value of a function on the double prism of the proofs
  is that of the official prism operator.
-/

namespace Published2.Links.Prism

/-- The value of a function `F` of tuples on the double prism over an edge with the labellings `a`,
`b` and `c` is that of the prism operator of `F` on the prism with the bottom `a 0, b 0, c 0` and
the top `a 1, b 1, c 1`, for all functions and labellings. -/
theorem doublePrism_eq {G A : Type*} [AddCommGroup A] (F : (Fin 4 → G) → A) (a b c : Fin 2 → G) :
    Canon.FiniteGauge.doublePrism F a b c =
      Published2.Prism.operator F ![a 0, b 0, c 0] ![a 1, b 1, c 1] := by
  have h : ∀ (i : Fin 3) (t : Fin 4 → G), (∀ k, Published2.Prism.vertices ![a 0, b 0, c 0]
      ![a 1, b 1, c 1] i k = t k) → Published2.Prism.vertices ![a 0, b 0, c 0] ![a 1, b 1, c 1] i =
        t := fun _ _ h => funext h
  rw [Published2.Prism.operator, Fin.sum_univ_three,
    h 0 ![a 0, a 1, b 1, c 1] (fun k => by fin_cases k <;> rfl),
    h 1 ![a 0, b 0, b 1, c 1] (fun k => by fin_cases k <;> rfl),
    h 2 ![a 0, b 0, c 0, c 1] (fun k => by fin_cases k <;> rfl), Canon.FiniteGauge.doublePrism]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    neg_one_sq]
  abel

end Published2.Links.Prism
