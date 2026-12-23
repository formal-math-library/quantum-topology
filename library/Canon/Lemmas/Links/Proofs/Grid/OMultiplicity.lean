import Canon.Lemmas.Grid.CountOp
import Canon.Published3.Grid.Multiplicity

/-!
# Exponents and multiplicities at the `O`s

The multiplicity `Published3.Grid.oMultiplicity` of a two-chain at the `O` of a column is an
integer. The exponent `Grid.Diagram.chainExponent` of the variable of this column is a natural
number: it is the multiplicity when that is not negative, and zero otherwise.

## Main results

* `Published.Links.OMultiplicity.coe_chainExponent`: the exponent in terms of the multiplicity.
* `Published.Links.OMultiplicity.coe_chainExponent_chain`: for a rectangle the two are equal.
* `Published.Links.OMultiplicity.oMultiplicity_eq_sub`: the multiplicity in terms of exponents.
-/

namespace Published.Links.OMultiplicity

open Published3.Grid

variable {n : ℕ} (G : Grid.Diagram n)

/-- The exponent `Grid.Diagram.chainExponent` of a two-chain `p` at a column is the multiplicity
`Published3.Grid.oMultiplicity` of `p` at the `O` of this column if the multiplicity is not
negative, and zero otherwise. -/
theorem coe_chainExponent (p : Fin n × Fin n → ℤ) (i : Fin n) :
    (G.chainExponent p i : ℤ) = max (oMultiplicity G p i) 0 :=
  Int.ofNat_toNat _

/-- The exponents of a rectangle are its multiplicities at the `O`s. -/
theorem coe_chainExponent_chain (r : Grid.RectB n) (i : Fin n) :
    (G.chainExponent r.chain i : ℤ) = oMultiplicity G r.chain i :=
  G.coe_chainExponent_chain r i

/-- The multiplicities of any two-chain `p` at the `O`s are the differences between the exponents of
`p` and those of `-p`. -/
theorem oMultiplicity_eq_sub (p : Fin n × Fin n → ℤ) (i : Fin n) :
    oMultiplicity G p i = G.chainExponent p i - G.chainExponent (-p) i :=
  (Int.toNat_sub_toNat_neg _).symm

end Published.Links.OMultiplicity
