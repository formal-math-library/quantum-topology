/-
The action on a module that embeds as a stable submodule.
-/
import Canon.Lemmas.Links2.GroupFunctor.PointAction
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.RingTheory.Flat.Basic

/-!
# Actions on stable submodules

* `Published2.GroupFunctor.stableEnd a i`: an action of a monoid on a module `P` gives one on a
  module `Q` that embeds in `P` with stable image.
* `Published2.GroupFunctor.injective_baseChange_subtype`: over a field, the base change of the
  inclusion of a subspace is injective.
-/

universe u

open TensorProduct

noncomputable section

namespace Published2.GroupFunctor

/-- The action of a monoid on a module `Q` that embeds by `i` as a stable submodule in a module `P`
with an action `a`. -/
def stableEnd {M R P Q : Type*} [Monoid M] [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (a : M →* Module.End R P) (i : Q →ₗ[R] P)
    (hi : Function.Injective i) (h : ∀ m x, a m (i x) ∈ LinearMap.range i) :
    M →* Module.End R Q where
  toFun m := LinearMap.codRestrictOfInjective (a m ∘ₗ i) i hi (h m)
  map_one' := LinearMap.ext fun x => hi (by simp)
  map_mul' m m' := LinearMap.ext fun x => hi (by simp)

theorem apply_stableEnd {M R P Q : Type*} [Monoid M] [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (a : M →* Module.End R P) (i : Q →ₗ[R] P)
    (hi : Function.Injective i) (h : ∀ m x, a m (i x) ∈ LinearMap.range i) (m : M) (x : Q) :
    i (stableEnd a i hi h m x) = a m (i x) :=
  LinearMap.codRestrictOfInjective_comp_apply (a m ∘ₗ i) i hi (h m) x

/-- Over a field, the base change of the inclusion of a subspace is injective. -/
theorem injective_baseChange_subtype {k R V : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] (N : Submodule k V) :
    Function.Injective (N.subtype.baseChange R) :=
  Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.injective_subtype

end Published2.GroupFunctor
