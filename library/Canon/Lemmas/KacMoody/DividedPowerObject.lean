/-
The grading shifts of the divided-power 1-morphisms, for use in proofs.
-/
import Canon.KacMoody.CompletedShift
import Canon.KacMoody.DividedPower.Letter
import Canon.Lemmas.Bicategory.ShiftedSumRetract

/-!
# Shifts of divided-power 1-morphisms

* `KacMoody.U.divPowObj`: the image of the idempotent `e_w` on the word of `w` with the grading
  shift `divShift C w + s`, in the completed category of shifted 1-morphisms of `U`. For `s = 0`
  it is the divided power `KacMoody.U.dividedPower` of `w`, and for any `s` the translate of that
  object by `s` (`KacMoody.U.translate_dividedPower`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- The divided-power 1-morphism of `w` from `lam` to `mu` translated by `s`, written on the
plain word: the image of `e_w` with the grading shift `divShift C w + s`. -/
noncomputable def divPowObj (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    Idempotents.Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (obj k α h Q c mu))) :=
  letI := grading k α h Q c C hα hQ0 hQ
  Shifted.idemObj (word k α h Q c w lam mu hw) (divShift C w + s)
    (divIdem k α h Q c w lam mu hw) (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)

variable {k α h Q c}

/-- The shift `∑ d_i a (1 - a) / 2` of a sequence of divided powers is `divShift`. -/
theorem sum_shift_eq_divShift (C : QuantumGroup.CartanDatum I) (w : List (ℤˣ × I × ℕ)) :
    (w.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum =
      divShift C w := by
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have h2 : ∀ a : ℕ, (a : ℤ) * (1 - (a : ℤ)) = 2 * -(a.choose 2 : ℤ) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      linarith
  rw [h2, Int.mul_ediv_cancel_left _ two_ne_zero, mul_neg]

/-- The shift by `s` (`U.completedShift`) of the divided power of `w` is `U.divPowObj` at `s`. -/
theorem translate_dividedPower (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) (s : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    (completedShift k α h Q c C hα hQ0 hQ lam mu s).obj
        (dividedPower k α h Q c C hα hQ0 hQ w lam mu hw) =
      divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s := by
  let _ := grading k α h Q c C hα hQ0 hQ
  suffices H : ∀ t : ℤ,
      (w.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum = t →
        (completedShift k α h Q c C hα hQ0 hQ lam mu s).obj
            (dividedPower k α h Q c C hα hQ0 hQ w lam mu hw) =
          Shifted.idemObj (word k α h Q c w lam mu hw) (t + s)
            (divIdem k α h Q c w lam mu hw) (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
            (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw) from
    H _ (sum_shift_eq_divShift C w)
  rintro t rfl
  rfl

/-- The divided power of `w` is `U.divPowObj` without further shift. -/
theorem dividedPower_eq_divPowObj (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    letI := grading k α h Q c C hα hQ0 hQ
    dividedPower k α h Q c C hα hQ0 hQ w lam mu hw =
      divPowObj k α h Q c C hα hQ0 hQ w lam mu hw 0 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  suffices H : ∀ t : ℤ,
      (w.map fun t => (C.d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum = t →
        dividedPower k α h Q c C hα hQ0 hQ w lam mu hw =
          Shifted.idemObj (word k α h Q c w lam mu hw) t
            (divIdem k α h Q c w lam mu hw) (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
            (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw) from
    H _ ((sum_shift_eq_divShift C w).trans (add_zero _).symm)
  rintro t rfl
  rfl

end KacMoody.U
