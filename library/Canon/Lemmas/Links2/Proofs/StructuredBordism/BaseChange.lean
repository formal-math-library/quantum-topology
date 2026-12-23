import Canon.CobordismProgram.BaseChange.Proofs.TangentialBaseChange
import Canon.Published2.StructuredBordism

/-!
# Change of base for bordisms with a tangential structure

A tangential structure on a space `X` pulls back along a map `Y → X`, and bordisms with the pulled
back structure become bordisms with the structure on `X`.  The proofs describe this map by an
isometry of the fibres, officially it comes from a map of vector bundles.

## Main results

* `Published2.Links.StructuredBordism.tangentialMap_eq_baseChange`
-/

open CobordismProgram

namespace Published2.Links.StructuredBordism

/-- **Change of base**: for all tangential structures and all maps of spaces, the map of bordisms of
the proofs is the official one, for bordisms of the dimension of the structure. -/
theorem tangentialMap_eq_baseChange {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X)) (k : ℕ) :
    BaseChange.tangentialMap θ f k = Published2.StructuredBordism.baseChange θ f d k :=
  rfl

end Published2.Links.StructuredBordism
