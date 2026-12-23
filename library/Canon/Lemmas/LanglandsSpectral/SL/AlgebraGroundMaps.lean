import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCoreflection
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionMaps

/-!
# Maps out of the algebras over the ground ring

Restriction to the ground ring is right adjoint to the inclusion of the algebras over the ground
ring, which is fully faithful on homotopy categories, so it induces homotopy equivalences on the
mapping spaces out of these algebras.

## Main results

* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_groundAlgebras`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **Restriction to the ground ring is an equivalence on the maps out of the algebras over the
ground ring.** -/
theorem isHomotopyEquivalence_mapSpaceMap_groundAlgebras
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B))
    (a : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (y : (algebraFamily k : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap U ((groundAlgebras k).ι.app _ a) y) := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  exact isHomotopyEquivalence_mapSpaceMap_coreflection (isStronglyInitial_groundSemifree k)
    h₀ h₁ hH a y

end LanglandsSpectral

end
