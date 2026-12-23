import Canon.FloerAnalysis.TensorV
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.NormalisedSphere

/-!
# The complex with one generator

The proofs use the filtered complex `pointComplex G` without differential whose generators are the
elements of the finite type `G`, all of bidegree `(0, 0)`.  For a type with one element it is the
official complex `vPower 0`, the tensor product of no copy of `V`.

## Main result

* `exists_equiv_vPower_iff`
-/

namespace Published3.Links.PointComplex

open GridConcordance _root_.FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis.BP

/-- **The complex with one generator.**  There is a bijection from the generators of
`pointComplex G` to those of `vPower 0` that respects the gradings, the levels and the differentials
exactly when `G` has one element. -/
theorem exists_equiv_vPower_iff (G : Type) [Finite G] :
    (∃ e : (pointComplex G).Generator ≃ (vPower 0).Generator,
      (∀ x, (vPower 0).maslov (e x) = (pointComplex G).maslov x) ∧
      (∀ x, (vPower 0).level (e x) = (pointComplex G).level x) ∧
      ∀ v, Finsupp.mapDomain e ((pointComplex G).d v) =
        (vPower 0).d (Finsupp.mapDomain e v)) ↔ Nonempty (Unique G) := by
  constructor
  · rintro ⟨e, -⟩
    exact ⟨Equiv.unique (β := Fin 0 → Bool) e⟩
  · rintro ⟨h⟩
    exact ⟨Equiv.ofUnique G (Fin 0 → Bool), fun x => rfl, fun x => rfl,
      fun v => Finsupp.mapDomain_zero⟩

end Published3.Links.PointComplex
