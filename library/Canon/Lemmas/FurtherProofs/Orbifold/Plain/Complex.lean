/-
Slices over orbifolds with the complex of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice

/-!
# Slices with the complex of a closed three-manifold

## Main definition

* `FurtherProofs.Orbifold.FloerSlice.IsPlain N A e`: the complexes are the same.
-/

noncomputable section

namespace FurtherProofs.Orbifold

/-- The complex of the slice `N` is that of the closed three-manifold `A`. -/
structure FloerSlice.IsPlain (N : FloerSlice) (A : InstantonKnot.FloerSlice)
    (e : N.Generator ≃ A.Generator) : Prop where
  degree_eq (s : N.Generator) : N.degree s = A.parity (e s)
  differential_eq (s t : N.Generator) : (N.differential s t : ℂ) = A.differential (e s) (e t)

end FurtherProofs.Orbifold
