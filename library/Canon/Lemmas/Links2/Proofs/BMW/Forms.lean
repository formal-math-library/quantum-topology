/-
The isomorphism between the two forms of the Birman–Wenzl–Murakami algebra.
-/
import Canon.Lemmas.BMW.MinusPlus
import Canon.Published2.BMW.Forms

/-!
# The two forms of the Birman–Wenzl–Murakami algebra

The proofs compare the algebra of Goodman and Hauschild with that of Birman and Wenzl by an algebra
map and by an isomorphism, for a unit `j` with `j * j = -1`.  Both are the official isomorphism.

## Main results

* `Published2.Links.BMW.plusFormEquiv_eq_toBirmanWenzl`: the isomorphisms are equal.
* `Published2.Links.BMW.toPlus_eq_toBirmanWenzl`: the map is the official isomorphism.
-/

namespace Published2.Links.BMW

variable {R : Type*} [CommRing R] (a z : Rˣ) {j : Rˣ}

/-- The conditions on the unit `j` in the group of units and in the ring are the same. -/
theorem sq_eq_neg_one_iff : j ^ 2 = -1 ↔ (j : R) * j = -1 := by
  rw [← Units.val_inj, sq, Units.val_mul, Units.val_neg, Units.val_one]

variable (hj : (j : R) * j = -1) (n : ℕ)

/-- **The isomorphism between the two forms of the algebra is the official one.** -/
theorem plusFormEquiv_eq_toBirmanWenzl : BWMAlgebra.plusFormEquiv a z j hj n =
    Published2.BMW.toBirmanWenzl a z (sq_eq_neg_one_iff.2 hj) n :=
  AlgEquiv.ext fun _ => rfl

/-- **The map between the two forms of the algebra is the official isomorphism.** -/
theorem toPlus_eq_toBirmanWenzl : BWMAlgebra.toPlus a z j hj n =
    (Published2.BMW.toBirmanWenzl a z (sq_eq_neg_one_iff.2 hj) n).toAlgHom :=
  AlgHom.ext fun _ => rfl

end Published2.Links.BMW
