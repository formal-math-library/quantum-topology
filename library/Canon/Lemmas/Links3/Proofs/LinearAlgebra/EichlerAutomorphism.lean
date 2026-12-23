import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Stabiliser
import Canon.Published3.LinearAlgebra.EichlerAutomorphism

/-!
# Heisenberg automorphisms and Eichler transformations

The proofs on the stabiliser of a vector `a` among the isometries of an alternating form use the
automorphisms `v ↦ v + ω(a, v) (k a + r) + ω(r, v) a`, which they call Heisenberg automorphisms.
They are the official Eichler transformations.

## Main results

* `heis_eq`
-/

open StableMappingClass.Unimodular

namespace Published3.Links.EichlerAutomorphism

/-- **Heisenberg automorphisms** are the official automorphisms given by Eichler transformations. -/
theorem heis_eq {V : Type*} [AddCommGroup V] {ω : LinearMap.BilinForm ℤ V} (h : IsLattice ω)
    {a r : V} (hr : ω a r = 0) (k : ℤ) : heis h a r k hr = eichlerEquiv h.alt hr k := rfl

end Published3.Links.EichlerAutomorphism
