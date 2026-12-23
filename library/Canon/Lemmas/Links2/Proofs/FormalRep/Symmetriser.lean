import Canon.Bridge.Proofs.DrinfeldCategory.RootDatum
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum

/-!
# The symmetrisers of the root system of a reductive group

For a reductive group with a normalised invariant form, the proofs on Drinfeld's category attach an
integer to every simple root.

* `Published2.Links.FormalRep.datumWeight_eq_d`: it is the symmetriser of an official Cartan datum.
* `Published2.Links.FormalRep.datumWeight_mul_d`: up to a common factor for neighbouring simple
  roots, it is the symmetriser of every official Cartan datum with the same Cartan matrix.
-/

noncomputable section

open LinearAlgebraicGroup Lie.SplitReductive Bridge.FormalRep

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.FormalRep

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
  {S : IsDatum (lieSubalgebra G T) κ (definingHom G)} (C : Chevalley S α) {P : GL n ℂ}
  (W : C.IsWeightFamily (torusWeight G T P))
  (hn : (lieSubalgebra G T).IsLongRootNormalized κ)

/-- **The integer of a simple root** in the proofs is its symmetriser in the official Cartan datum
of the base, for every reductive group with a normalised invariant form. -/
theorem datumWeight_eq_d (i : ι) :
    datumWeight C W hn i = (QuantumGroup.cartanDatum (cartanDatum C W hn)).d i :=
  (cast_d C W hn i).symm

/-- The integers of neighbouring simple roots have the same ratio as the symmetrisers of every
official Cartan datum with the Cartan matrix of the base. -/
theorem datumWeight_mul_d (D : _root_.QuantumGroup.CartanDatum ι)
    (hD : ∀ i j, D.cartan i j = C.cartan i j) {i j : ι} (h : C.cartan i j ≠ 0) :
    datumWeight C W hn i * D.d j = datumWeight C W hn j * D.d i := by
  have h1 := datumWeight_mul_cartan C W hn i j
  have h2 := D.symm i j
  rw [hD, hD] at h2
  refine mul_right_cancel₀ h ?_
  linear_combination (D.d j : ℤ) * h1 - datumWeight C W hn j * h2

end Published2.Links.FormalRep
