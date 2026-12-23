/-
The map from relative to absolute cohomology and singular cohomology without a subspace.
-/
import Canon.AlgebraicTopology.RelativeToAbsolute
import Canon.Lemmas.RelativeCohomology.Forget

/-!
# From a pair to singular cohomology

The map `H^n(X, A; M) → H^n(X; M)` is read here with values in the cohomology of the pair
`(X, ∅)`, which is the singular cohomology of `X`.

## Main results

* `FurtherTheory.isLinearMap_relativeToAbsolute`.
* `FurtherTheory.injective_relativeToAbsolute_iff`.
* `FurtherTheory.forget_relativeToAbsolute`.
* `FurtherTheory.bijective_relativeToAbsolute_iff`.
* `FurtherTheory.relativeToAbsolute_mk_eq_zero_iff`.
-/

universe u v w

open AlgebraicTopology Set

namespace FurtherTheory

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] (M : Type v) [AddCommGroup M]
  [Module R M] (A : Set X) (n : ℕ)

/-- The map is linear. -/
theorem isLinearMap_relativeToAbsolute : IsLinearMap R (relativeToAbsolute R X M A n) :=
  (relativeCohomology.map R M n (ContinuousMap.id X) (mapsTo_empty _ A)).isLinear

/-- The map is injective exactly when no class other than zero goes to zero. -/
theorem injective_relativeToAbsolute_iff : Function.Injective (relativeToAbsolute R X M A n) ↔
    ∀ a, relativeToAbsolute R X M A n a = 0 → a = 0 :=
  injective_iff_map_eq_zero (relativeCohomology.map R M n (ContinuousMap.id X) (mapsTo_empty _ A))

/-- In singular cohomology the image of a class of the pair is the class of the same cocycle. -/
theorem forget_relativeToAbsolute (a : relativeCohomology R X M A n) :
    relativeCohomology.forget R X M ∅ n (relativeToAbsolute R X M A n a) =
      relativeCohomology.forget R X M A n a :=
  relativeCohomology.forget_map_id R M n _ a

/-- The map is bijective exactly when the one to singular cohomology is. -/
theorem bijective_relativeToAbsolute_iff :
    Function.Bijective (relativeToAbsolute R X M A n) ↔
      Function.Bijective (relativeCohomology.forget R X M A n) := by
  rw [← (relativeCohomology.forget_empty_bijective R M (rfl : (∅ : Set X) = ∅) n).of_comp_iff']
  exact Iff.of_eq (congrArg _ (funext (forget_relativeToAbsolute R M A n)))

/-- The image of the class of a relative cocycle is zero exactly when the cocycle is the coboundary
of a cochain of the space. -/
theorem relativeToAbsolute_mk_eq_zero_iff (φ : relativeCocycles R X M A n) :
    relativeToAbsolute R X M A n (Submodule.Quotient.mk φ) = 0 ↔
      φ.1 ∈ relativeCoboundaries R X M ∅ n := by
  rw [relativeToAbsolute, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  change singularCochainMap R M n (ContinuousMap.id X) φ.1 ∈ _ ↔ _
  rw [singularCochainMap_id, LinearMap.id_apply]

end FurtherTheory
