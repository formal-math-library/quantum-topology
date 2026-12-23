import Canon.Lemmas.LanglandsSpectral.SL.AlgebraRestriction
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionMaps

/-!
# The coreflection of algebras onto the algebras over the ground ring

Restriction of algebras to the ground ring is a map, with a transformation to the identity whose
components are Cartesian over semifree algebras and final among the arrows from algebras over the
ground ring; so it is right adjoint to the inclusion.

## Main results

* `LanglandsSpectral.exists_algebraCoreflection`.
* `LanglandsSpectral.isStronglyFinal_algebraCoreflection`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The algebras over the ground ring. -/
abbrev groundAlgebras : (algebraFamily k : SSet.{u + 1}).Subcomplex :=
  fibre (algebraFamilyProj k) (algebraVertex (groundSemifree k))

/-- The map to a point, as the second base of the family. -/
abbrev algebraFamilyToPoint : (algebraFamily k : SSet.{u + 1}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

/-- Restriction of algebras to the ground ring, with its transformation to the identity. -/
theorem exists_algebraCoreflection :
    ∃ (U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1}))
      (K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})),
      ι₀ ≫ K = U ≫ (groundAlgebras k).ι ∧ ι₁ ≫ K = 𝟙 _ ∧
        ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace K B) ∧
          IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)) := by
  have := innerFibration_algebraFamilyProj k
  have := innerFibration_lift_point (p := algebraFamilyProj k)
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  obtain ⟨U, K, h₀, h₁, -, hK⟩ := exists_cartesian_coreflection
    (p := algebraFamilyProj k) (q := algebraFamilyToPoint k) (isStronglyInitial_groundSemifree k)
    (fun e => SSet.IsCartesianEdge (algebraFamilyProj k) e ∧
      IsQuasiIsoEdge ((algebraFamilyForget k).app _ e)) fun B => by
      obtain ⟨e, h₀, h₁, hc, hq⟩ := exists_cartesianEdge_algebraFamily k B
      exact ⟨e, h₁, h₀, SSet.yonedaEquiv.symm.injective
        (stdSimplex.isTerminalObj₀.hom_ext _ _), isCartesianEdge_lift_fromPoint hc, hc, hq⟩
  exact ⟨U, K, h₀, h₁, fun B => (hK B).2⟩

/-- A Cartesian edge from an algebra over the ground ring is final among the arrows from these to
its target. -/
theorem isStronglyFinal_algebraCoreflection {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌}
    {a : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌} (ε : Edge ((groundAlgebras k).ι.app _ a) B)
    (hε : SSet.IsCartesianEdge (algebraFamilyProj k) ε.edge) :
    IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
  have := innerFibration_algebraFamilyProj k
  exact isStronglyFinal_pointOfEdge_fibre_point (isStronglyInitial_groundSemifree k) ε hε

/-- The algebras form a quasicategory. -/
theorem quasicategory_algebraFamily : Quasicategory (algebraFamily k : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_algebraFamilyProj k
  exact quasicategory_of_innerFibration (algebraFamilyProj k)

/-- The algebras over the ground ring form a quasicategory. -/
theorem quasicategory_groundAlgebras : Quasicategory (groundAlgebras k : SSet.{u + 1}) := by
  have := innerFibration_algebraFamilyProj k
  exact quasicategory_fibre _ _

end LanglandsSpectral
