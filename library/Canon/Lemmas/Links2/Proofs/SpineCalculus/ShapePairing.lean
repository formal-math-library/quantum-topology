import Canon.Lemmas.SpineCalculus.ShapePairing
import Canon.Published2.NeumannForm
import Canon.Published2.TurningNumber

/-!
# The pairing of rows and the corner weights of a loop

The proofs about the equations of an ideal triangulation use the pairing of two rows of integers
and the corner weights of a loop on the cusps.

* `Published2.Links.SpineCalculus.shapePairing_eq`: the pairing of two rows is minus the value of
  the symplectic form of Neumann and Zagier on the classes of the rows.
* `Published2.Links.SpineCalculus.loopWeight_eq`: the corner weights of a loop are its turning
  numbers.
-/

namespace Published2.Links.SpineCalculus

/-- The pairing `SpineCalculus.shapePairing` of the proofs is the negative of the symplectic form
`NeumannForm.form` of Neumann and Zagier: the two have opposite signs on all rows. -/
theorem shapePairing_eq {τ : Type*} [Fintype τ] (x y : τ → Fin 3 → ℤ) :
    _root_.SpineCalculus.shapePairing x y =
      -NeumannForm.form (fun t => Submodule.Quotient.mk (x t))
        (fun t => Submodule.Quotient.mk (y t)) := by
  rw [_root_.SpineCalculus.shapePairing, NeumannForm.form, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [NeumannForm.tetrahedronForm, Fin.sum_univ_three]
  ring

/-- The corner weights `SpineCalculus.loopWeight` of a loop on the cusps, which the proofs use, are
its turning numbers `TurningNumber.turningNumber`. -/
theorem loopWeight_eq {M : Type*} [TopologicalSpace M] {T : TuraevViro.GluedTetrahedra M}
    (L : T.CuspLoop) : _root_.SpineCalculus.loopWeight L = TurningNumber.turningNumber L :=
  rfl

end Published2.Links.SpineCalculus
