import Canon.Lemmas.GridConcordance.Kunneth.BlockCone
import Canon.Lemmas.GridConcordance.Kunneth.BlockTensor
import Canon.Published3.Grid.HatDifferential
import Canon.Published3.Grid.Multiplicity

/-!
# The hat grid complex in coordinates

The proof of the Künneth formula of grid homology writes the hat grid complex in its basis of
monomials, and the multiplicities of the `O`s in a rectangle as a vector of exponents.

## Main results

* `Published3.Links.HatCoordinates.hatDiff_eq`: the differentials agree in the basis of monomials.
* `Published3.Links.HatCoordinates.rectExp_eq_oMultiplicity`: the exponents are the multiplicities.
-/

open GridConcordance

namespace Published3.Links.HatCoordinates

variable {n : ℕ} (G : Grid.Diagram n)

/-- **The differentials agree**: that of the proof is the matrix of the official one in the basis
of monomials. -/
theorem hatDiff_eq (i : Fin n) (z : HatIndex i →₀ ZMod 2) :
    hatDiff G i z =
      (hatBasis i).repr (Grid.hatDifferential G i ((hatBasis i).repr.symm z)) := by
  refine ((hatBasis_repr_differential G i _).trans ?_).symm
  rw [LinearEquiv.apply_symm_apply]

/-- **The exponents are the multiplicities** of the `O`s in the rectangle whose lower left and upper
right corners are points of the state `x`. -/
theorem rectExp_eq_oMultiplicity (x : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) (i : Fin n) :
    (rectExp G.O x a b i : ℤ) =
      Grid.oMultiplicity G (Grid.RectB.chain ⟨a, b, x a, x b, h, x.injective.ne h⟩) i := by
  simp [rectExp, Grid.oMultiplicity, Grid.RectB.chain]

end Published3.Links.HatCoordinates
