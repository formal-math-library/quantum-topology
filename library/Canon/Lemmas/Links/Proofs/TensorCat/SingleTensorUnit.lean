import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateEquivalence
import Canon.Published.VecG.SingleTensorIso

/-!
# The tensor product of two lines of inverse degrees

For elements `a` and `b` of a group with `a * b = 1`, the tensor product of the simple objects of
`Vec_G^ω` of degrees `a` and `b` is isomorphic to the unit object, which is the simple object of
degree `1`. The isomorphism `TensorCat.VecG.singleTensorUnitIso` is the case `m = 1` of the
isomorphism `Published.VecG.singleTensorIso` between `δ_a ⊗ δ_b` and `δ_m`.

## Main result

* `Published.Links.SingleTensorUnit.singleTensorUnitIso_eq`: the two isomorphisms are equal.
-/

universe u v

namespace Published.Links.SingleTensorUnit

/-- **The two isomorphisms agree**: `TensorCat.VecG.singleTensorUnitIso` is
`Published.VecG.singleTensorIso` for two elements of the group with product `1`. -/
theorem singleTensorUnitIso_eq {k : Type u} [Field k] {G : Type v} [Group G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} (a b : G) (h : a * b = 1) :
    TensorCat.VecG.singleTensorUnitIso (ω := ω) a b h = VecG.singleTensorIso h :=
  rfl

end Published.Links.SingleTensorUnit
