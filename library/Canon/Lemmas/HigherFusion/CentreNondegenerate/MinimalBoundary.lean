import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.SmallBoundary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.SuperUnit

/-!
# Minimal boundaries

Every Drinfeld centre of a fusion 2-category over `ℂ` is the Drinfeld centre of one whose point
particles are vector spaces or super vector spaces.

* `FurtherProofs.EmergentFermions.exists_minimal_boundary`: the two cases.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

/-- **A Drinfeld centre is that of a fusion 2-category with minimal point particles**: the identity
is the only simple endomorphism of the unit, or there is one more and it is a fermion. In the second
case the point particles of the centre are those of a fermionic supergroup. -/
theorem exists_minimal_boundary {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
    {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors}
    {C : Type 1} [Bicategory.{0, 1} C] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear ℂ (a ⟶ b)] {MC : MonoidalBicategory C} (hC : IsFusionTwoCategory ℂ MC)
    (hZ : IsLinearDrinfeldCentre Br ℂ MC) :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (MD : MonoidalBicategory D),
      IsFusionTwoCategory ℂ MD ∧ IsLinearDrinfeldCentre Br ℂ MD ∧
      ((∀ s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple s → Nonempty (s ≅ 𝟙 _)) ∨
        (∃ T : FiniteSupergroup.{0}, T.IsFermionic ∧ HasPointParticles ℂ MZ T) ∧
          ∃ S : FiniteSupergroup.{0}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
            HasPointParticles ℂ MD S) := by
  obtain ⟨D, _, _, _, _, MD, hD, hZ', h2, h⟩ := exists_small_boundary hC hZ
  obtain ⟨-, -, U, -, hU⟩ := id hZ'
  refine ⟨D, inferInstance, inferInstance, inferInstance, MD, hD, hZ', h.symm.imp_right fun hT =>
    ⟨hT, ?_⟩⟩
  obtain ⟨T, hT, hTZ⟩ := hT
  exact exists_hasPointParticles_of_FPdimCat_le_two
    ((hasFermionicPointParticles_iff_isFermionic hTZ).2 hT) hD h2 U.toMonoidalHomomorphism hU

end FurtherProofs.EmergentFermions
