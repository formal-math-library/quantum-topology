/-
The Adams operations on functions on a monoid and on formal characters.
-/
import Canon.RootSystem.AdamsOperation
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

/-!
# Adams operations on functions and on formal characters

An Adams operation sends a function `χ` on a monoid to `g ↦ χ (g ^ m)`; the official Adams
operation is the endomorphism `e^ν ↦ e^(m ν)` of the group ring of the weight lattice.  When the
restriction of `χ` to a torus is given by a formal character, the two agree.

## Main results

* `Published2.Links.AdamsOperation.lift_adamsOperation`: the values of the official operation.
* `Published2.Links.AdamsOperation.adamsOperation_of_formalCharacter`: the two operations agree.
* `Published2.Links.AdamsOperation.adamsOperation_apply_eq`: the operation on functions in terms of
  the official one, for all monoids and all functions.
-/

namespace Published2.Links.AdamsOperation

variable {k : Type*} [CommRing k] {G : Type*} [Monoid G]

/-- The value of the official Adams operation of a formal character at a point `t` of the torus is
the value of the character at `t ^ m`. -/
theorem lift_adamsOperation {P : Type*} [AddCommMonoid P] (m : ℕ) (t : Multiplicative P →* k)
    (x : AddMonoidAlgebra ℤ P) :
    AddMonoidAlgebra.lift ℤ k P t (AddMonoidAlgebra.adamsOperation m x) =
      AddMonoidAlgebra.lift ℤ k P (t ^ m) x := by
  have h : ((AddMonoidAlgebra.lift ℤ k P t : AddMonoidAlgebra ℤ P →+* k).comp
      (AddMonoidAlgebra.adamsOperation m)) = (AddMonoidAlgebra.lift ℤ k P (t ^ m) :
        AddMonoidAlgebra ℤ P →+* k) := by
    ext ν
    · simp
    · simp [AddMonoidAlgebra.adamsOperation, ofAdd_nsmul]
  exact congrArg (fun f => f x) h

/-- **The Adams operations on functions and on formal characters agree.** Let the restriction of a
function `χ` on `G` along a map `ι` from the torus of a weight lattice `P` be given by the formal
character `x`. Then the restriction of the `m`-th Adams operation of `χ` is given by the official
`m`-th Adams operation of `x`. -/
theorem adamsOperation_of_formalCharacter {P : Type*} [AddCommMonoid P] (m : ℕ) (χ : G → k)
    (ι : (Multiplicative P →* k) →* G) (x : AddMonoidAlgebra ℤ P)
    (h : ∀ t, χ (ι t) = AddMonoidAlgebra.lift ℤ k P t x) (t : Multiplicative P →* k) :
    Representation.adamsOperation k m χ (ι t) =
      AddMonoidAlgebra.lift ℤ k P t (AddMonoidAlgebra.adamsOperation m x) := by
  rw [lift_adamsOperation, ← h, map_pow]
  rfl

/-- **The Adams operation on all functions** on a monoid, in terms of the official one: its value
at `g` is the one that `χ` takes along the powers `e^n ↦ g ^ n` at the official Adams operation of
`e^1` in the group ring of the natural numbers. -/
theorem adamsOperation_apply_eq (m : ℕ) (χ : G → k) (g : G) :
    Representation.adamsOperation k m χ g =
      (AddMonoidAlgebra.adamsOperation m (AddMonoidAlgebra.single (1 : ℕ) 1)).coeff.sum
        fun n a => a • χ (g ^ n) := by
  simp [AddMonoidAlgebra.adamsOperation, Representation.adamsOperation, LinearMap.funLeft_apply]

end Published2.Links.AdamsOperation
