/-
The Segal condition of `Δⁿ`-monoidal infinity-categories for all associated functors.
-/
import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The Segal condition for all associated functors

Over every edge of the base a coCartesian fibration has an associated functor between the fibres,
unique up to natural equivalence.  So the Segal condition of a `Δⁿ`-monoidal infinity-category does
not depend on the functors that are taken for the cells.

## Main result

* `InfinityCat.isDeltaMonoidal_iff_forall`: one choice of functors will do exactly if all do.
-/

universe u

open CategoryTheory Limits

namespace InfinityCat

/-- **The Segal condition holds for all functors associated to the cells**, if for some. -/
theorem isDeltaMonoidal_iff_forall {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsCoCartesianFibration p) :
    IsDeltaMonoidal n p ↔ ∀ (I : Fin n → SimplexCategory)
      (F : DeltaN.Cell I → ((fibre p (NDelta.pt I) : SSet.{u}) ⟶ fibre p (NDelta.corolla n))),
      (∀ c, IsAssociatedFunctor p (NDelta.cellEdge I c) (F c)) → IsEquivalence (Pi.lift F) := by
  refine ⟨fun h I F hF => ?_, fun h => ⟨hp, fun I => ?_⟩⟩
  · obtain ⟨G, hG, hE⟩ := h.segal I
    exact hE.of_areNaturallyEquivalent
      (.pi_lift fun c => (hG c).areNaturallyEquivalent hp rfl (hF c))
  · choose F hF using fun c => hp.exists_isAssociatedFunctor (NDelta.cellEdge I c)
    exact ⟨F, hF, h I F hF⟩

end InfinityCat
