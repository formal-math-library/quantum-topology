/-
The unitary group of the sum of the generators of a Weyl pair.
-/
import Canon.Lemmas.StateIntegral.WeylConvolution
import Canon.Published3.Analysis.HeisenbergSum

/-!
# The group of a sum of generators

The proofs on state integrals use the products `exp (i c² / 4π) V(c) U(c)` for any two families `U`
and `V`.  The official group is defined for a Heisenberg pair, by the closure of the sum of the two
generators.  There the two are equal, and for no other two unitary groups are the products a group.

## Main results

* `Published3.Links.HeisenbergSum.weylSum_eq`: for a Heisenberg pair the two are equal.
* `Published3.Links.HeisenbergSum.unitaryGroup_weylSum_iff`: the products of two unitary groups form
  a unitary group exactly when the two are a Heisenberg pair.
-/

namespace Published3.Links.HeisenbergSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U V : ℝ → H →L[ℂ] H}

/-- The products with the phase written as in the official library. -/
theorem weylSum_eq_weylProduct (U V : ℝ → H →L[ℂ] H) : StateIntegral.weylSum U V = fun c : ℝ =>
    Complex.exp (((c ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * Complex.I) • (V c * U c) := by
  funext c
  rw [StateIntegral.weylSum]
  congr 2
  push_cast
  ring

/-- **The groups of the sum are equal** for a Heisenberg pair. -/
theorem weylSum_eq [CompleteSpace H] (h : IsHeisenbergPair U V) :
    StateIntegral.weylSum U V = heisenbergSum h := by
  rw [weylSum_eq_weylProduct]
  exact (existsUnique_heisenbergSum h).unique
    ⟨unitaryGroup_weylProduct h, (closure_add_generator h).2.symm⟩
    (existsUnique_heisenbergSum h).choose_spec.1

/-- For two unitary groups the products form a unitary group exactly when the two groups are a
Heisenberg pair. -/
theorem unitaryGroup_weylSum_iff (hU : UnitaryGroup U) (hV : UnitaryGroup V) :
    UnitaryGroup (StateIntegral.weylSum U V) ↔ IsHeisenbergPair U V := by
  rw [weylSum_eq_weylProduct, unitaryGroup_weylProduct_iff hU hV]

end Published3.Links.HeisenbergSum
