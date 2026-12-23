import Canon.Published2.NDRPairs
import Canon.Topology.Homotopy.WellPointed
import Mathlib.CategoryTheory.Equivalence

/-!
# The category of NDR pairs

`TopPair.isNDRPair` and `NDRPairCat` are the property of a pair of spaces to be an NDR pair of
compactly generated spaces and the category of these pairs. They are the official property and the
official category `K₂`.

## Main results

* `Published2.Links.Cofibration.isNDRPair_eq`: the properties are equal.
* `Published2.Links.Cofibration.ndrPairEquivalence`: the categories are equivalent, by the identity
  on pairs and maps of pairs.
-/

universe u

open CategoryTheory unitInterval

namespace Published2.Links.Cofibration

/-- For every subset `A` of a space `X` the pair `(X, A)` is represented as an NDR pair exactly when
it is an official NDR pair; only the order of the factors of `X × [0, 1]` differs. -/
theorem nonempty_ndrPair_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    Nonempty (ContinuousMap.NDRPair A) ↔ Cofibration.IsNDRPair A := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.u, R.h.comp ⟨Prod.swap, continuous_swap⟩, R.preimage_u_zero.symm, R.h_zero,
      fun a ha t => R.h_of_mem t a ha, R.h_one_mem⟩
  · rintro ⟨u, h, hA, h0, h1, h2⟩
    exact ⟨⟨u, h.comp ⟨Prod.swap, continuous_swap⟩, hA.symm, h0, fun t a ha => h1 a ha t, h2⟩⟩

/-- **NDR pairs agree**: the property of a pair of spaces to be an NDR pair of compactly generated
spaces is the official one. -/
theorem isNDRPair_eq : TopPair.isNDRPair.{u} = NDRPairs.isNDRPair.{u} :=
  funext fun _ => propext <| and_congr_right fun _ => and_congr_right fun _ => nonempty_ndrPair_iff

/-- **The categories of NDR pairs agree**: the equivalence with the official category `K₂` that
keeps every pair of spaces and every map of pairs. -/
def ndrPairEquivalence : NDRPairCat.{u} ≌ NDRPairs.K₂.{u} :=
  ObjectProperty.fullSubcategoryCongr isNDRPair_eq

end Published2.Links.Cofibration
