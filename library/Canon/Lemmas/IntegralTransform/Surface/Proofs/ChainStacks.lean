import Canon.Lemmas.IntegralTransform.Surface.Chains
import Canon.Lemmas.IntegralTransform.Surface.Proofs.SurfaceStacks

/-!
# The mapping stacks of a chain of simplices of bordisms

Mapping the spaces of a chain of simplices into a stack over a base gives, strictly functorially,
a diagram of stacks over the base on the entries of the chain, whose value at an entry is a value
of `IntegralTransform.Surface.surfaceStacks` of the simplex at the first index.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions

* `IntegralTransform.Surface.chainStacks f C`
-/

universe u w

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack

noncomputable section

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) {n N M : ℕ}
  {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V)

/-- **The mapping stacks over the base out of the spaces of a chain.** -/
def chainStacks : (ChainEntry V)ᵒᵖ ⥤ Over S :=
  (C.pieces ⋙ singular.{u}).op ⋙ mappingFunctor f

/-- The value at an entry is a value of the mapping stacks of the first simplex. -/
theorem chainStacks_obj (x : ChainEntry V) : (chainStacks f C).obj (op x) =
    (surfaceStacks f (C.tuple x.first) x.sel).obj (op (C.cuts x, Over.mk (𝟙 _))) :=
  rfl

/-- Selection of simplices selects the stacks. -/
theorem chainStacks_select (h : Fin (M + 1) →o Fin (N + 1)) :
    chainStacks f (C.select h) = (ChainEntry.select h).monotone.functor.op ⋙ chainStacks f C :=
  rfl

end IntegralTransform.Surface
