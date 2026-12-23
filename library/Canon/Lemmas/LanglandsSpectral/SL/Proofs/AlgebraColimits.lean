import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ProductPreserving.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.InfinityCat.LeftClasses.Compact
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimits of small diagrams of dg algebras

The infinity-category of connective commutative dg algebras over a `ℚ`-algebra is equivalent to
that of animated algebras, so it has colimits of small diagrams.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_slice_dgAlgebra`: the colimits, as initial cocones.
-/

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **Small diagrams of dg algebras have initial cocones.** -/
theorem exists_isStronglyInitial_slice_dgAlgebra (P : SSet.{u + 1})
    [∀ m, Small.{u} (P.obj m)] (p : P ⟶ DGAlgebra k) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  exact exists_isStronglyInitial_of_isCocomplete
    ((isEquivalence_toAnimated (k := k)).hasSmallColimits_iff.2
      (hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
        animatedAlgebras.hasColimitsOfShape k hK)) P p

end LanglandsSpectral

end
