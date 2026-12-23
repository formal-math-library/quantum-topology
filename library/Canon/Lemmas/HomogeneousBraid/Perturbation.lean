/-
The parameters of the classical model of the inverted state sum.
-/
import Canon.Lemmas.HomogeneousBraid.Basic
import Canon.Lemmas.MelvinMorton.Rational
import Mathlib.RingTheory.LaurentSeries

/-!
# The parameters of the classical model

Every crossing of a word gets three parameters and every position one.

* `HomogeneousBraid.Var`: the parameters of a word.
* `HomogeneousBraid.exponent`: the exponents of the parameters in a state.
* `HomogeneousBraid.tUnit`: the variable `t` as a unit of the Laurent series.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open MelvinMorton

universe u

variable {ι : Type u}

/-- The variables of the perturbation: three at every crossing, one at every position. -/
abbrev Var (w : List (Crossing ι)) : Type u := (Fin w.length × Fin 3) ⊕ ι

/-- The exponents of the parameters in a state: the units moved, the label of the target below
and above at every crossing, and the labels at the bottom. -/
def exponent (inv : ι → Bool) (w : List (Crossing ι)) (r : Fin (w.length + 1) → ι → ℕ) :
    Var w → ℤ
  | Sum.inl (i, k) => ![units (w.get i) (label inv (r i.castSucc)) (label inv (r i.succ)),
      label inv (r i.castSucc) (tgt (w.get i)), label inv (r i.succ) (tgt (w.get i))] k
  | Sum.inr j => label inv (r 0) j

/-- The variable `t` as a unit of the Laurent series. -/
noncomputable def tUnit : (LaurentSeries ℚ)ˣ :=
  Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℚ)) (HahnSeries.single_ne_zero one_ne_zero)

end HomogeneousBraid
