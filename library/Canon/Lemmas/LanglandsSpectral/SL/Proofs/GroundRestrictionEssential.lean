import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveAlgebrasAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionColimits
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionDictionary
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionVariables

/-!
# Connective algebras over the ground ring are restrictions of algebras over themselves

Restriction of algebras over themselves to the ground ring is fully faithful, and every connective
algebra over the ground ring receives an invertible edge to such a restriction (Lurie, *Spectral
algebraic geometry*, Proposition 25.1.2.2).

## Main results

* `LanglandsSpectral.isFullyFaithful_and_essential_groundRestriction`
* `LanglandsSpectral.exists_affine_of_connective`: connective algebras are affine.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- **Restriction to the ground ring identifies algebras over themselves with the connective
algebras over the ground ring.** -/
theorem isFullyFaithful_and_essential_groundRestriction {k : Type u} [Field k] [CharZero k]
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B)) :
    InfinityCat.IsFullyFaithful (unitAlgebras k ≫ U) ∧
      ∀ b : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌,
        (groundAlgebras k).ι.app _ b ∈ connectiveAlgebras k →
          ∃ (A₀ : (DGAlgebra k) _⦋0⦌) (e : Edge b ((unitAlgebras k ≫ U).app _ A₀)),
            InfinityCat.IsInvertibleEdge e := by
  have hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace H B)) := fun B =>
    (isCartesianEdge_algebraFamilyProj_iff k _).1 (hH B)
  obtain ⟨G, hG⟩ := exists_lift_groundRestriction h₀ h₁ hK
  have hvar := exists_isUniversalArrow_variables_groundRestriction h₀ h₁ hK hG
  obtain ⟨θ, hθt, hθ₀, hθ₁, hθ, -⟩ := exists_polynomialUnitArrows k
  have hN := areNaturallyEquivalent_polynomial_groundRestriction h₀ h₁ hK hθt hθ₀ hθ₁ hθ hG
  obtain ⟨-, η, -, hη, -⟩ := hvar ⟨1⟩
  have hGe : IsEquivalence G := isEquivalence_lift_groundRestriction h₀ h₁ hK hG hvar
    (isColimitCocone_comp_groundRestriction_polynomial hN hη)
  exact ⟨isFullyFaithful_groundRestriction_of_isEquivalence hG hGe,
    exists_isInvertibleEdge_groundRestriction hG hGe⟩

/-- **Every connective algebra over a semifree algebra is, up to a quasi-isomorphism, an algebra
over itself**, universally (Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2). -/
theorem exists_affine_of_connective {k : Type u} [Field k] [CharZero k]
    {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (hB : B ∈ connectiveAlgebras k) :
    ∃ (A : (DGAlgebra k) _⦋0⦌) (η : Edge B ((unitAlgebras k).app _ A)),
      InfinityCat.IsUniversalArrow (unitAlgebras k) η ∧
        IsQuasiIsoEdge ((algebraFamilyForget k).app _ η.edge) := by
  obtain ⟨U, H, h₀, h₁, hH⟩ := exists_algebraCoreflection k
  obtain ⟨hG, hess⟩ :=
    isFullyFaithful_and_essential_groundRestriction h₀ h₁ fun B => (hH B).1
  exact exists_affine_connectiveAlgebra h₀ h₁ (fun B => (hH B).1) hG hess hB

end LanglandsSpectral

end
