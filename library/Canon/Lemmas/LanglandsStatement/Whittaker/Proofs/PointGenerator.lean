import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward
import Canon.InfinityCat.CompactGenerator
import Canon.Lemmas.DerivedGeometry.UnitSheaf

/-!
# The ground ring generates complexes

The structure sheaf of the point is a compact generator of the sheaves on it.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The ground ring is a compact generator of the sheaves on the point.** -/
theorem isCompactGenerator_structureSheaf_point :
    IsCompactGenerator.{u} (structureSheaf (point k)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_point (k := k)
  have hz := (isUnitVertex_structureSheaf (point k)).isUnitObject
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (point k))
  exact ⟨isCardinalCompact_unit_of_isStronglyInitial hy hz,
    forall_of_isUnitObject_of_closed hy hz⟩

end DerivedGeometry.Prestack

end
