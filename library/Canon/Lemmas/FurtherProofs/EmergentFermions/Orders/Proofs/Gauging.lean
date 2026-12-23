/-
The topological orders of fermion data.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.IsDrinfeldCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PresentationUniqueness
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Normal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Existence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Boundary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Proofs.FermionicBoundary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Point
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Presentation

/-!
# The topological order of a fermion datum

A fermion datum presents a fusion 2-category, whose Drinfeld centre is a topological order. The
order is unique, and comparable data have the same orders. All orders with emergent fermions and a
gapped boundary arise from the data of supergroup cocycles.

* `FurtherProofs.EmergentFermions.IsGauging`
* `FurtherProofs.EmergentFermions.exists_isGauging`: existence.
* `FurtherProofs.EmergentFermions.IsGauging.areBraidedEquivalent`: uniqueness.
* `FurtherProofs.EmergentFermions.isGauging_iff_of_comparison`: comparable data.
* `FurtherProofs.EmergentFermions.IsGauging.hasGappedBoundary`: the boundary.
* `FurtherProofs.EmergentFermions.exists_isGauging_of_hasEmergentFermions`
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion StatementNotions
open StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} (P : LineCrossing F)

/-- The order `A` is the Drinfeld centre of a fusion 2-category with the data `d`. -/
def IsGauging (d : FermionDatum) (A : TopologicalOrder) : Prop :=
  ∃ (D : Type 1) (_ : Bicategory.{0, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
    (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (MD : MonoidalBicategory D),
    IsFusionTwoCategory ℂ MD ∧ Nonempty (d.Presentation P MD) ∧
      IsLinearDrinfeldCentre A.braiding ℂ MD

variable {P} {d d' : FermionDatum} {A B : TopologicalOrder} (hF : F.IsIsing)

include hF

variable (P d) in
/-- All data have an order. -/
theorem exists_isGauging : ∃ A, IsGauging P d A := by
  obtain ⟨D, _, _, _, MD, hD, hp⟩ := exists_fusionTwoCategory P d hF
  obtain ⟨A, hA⟩ := exists_topologicalOrder hD
  exact ⟨A, D, _, _, _, MD, hD, hp, hA⟩

/-- An order with a boundary that the data present is the order of the data. -/
theorem isGauging_of_presentation {D : Type u} [Bicategory.{w, v} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
    (hD : IsFusionTwoCategory ℂ MD) (p : d.Presentation P MD)
    (hA : IsLinearDrinfeldCentre A.braiding ℂ MD) : IsGauging P d A := by
  obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩⟩ := exists_fusionTwoCategory P d hF
  have := hD.isLinear.toLocallyLinear
  exact ⟨D', _, _, _, MD', hD', ⟨p'⟩, isLinearDrinfeldCentre_of_areMonoidallyEquivalent ℂ
    (areMonoidallyEquivalent_of_presentation hD' hD p' p) hA⟩

/-- Data that compare have the same orders. -/
theorem isGauging_iff_of_comparison (h : Nonempty (d.Comparison d')) :
    IsGauging P d A ↔ IsGauging P d' A := by
  obtain ⟨E⟩ := h
  constructor
  · rintro ⟨D, _, _, _, MD, hD, ⟨p⟩, hA⟩
    obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩⟩ := exists_fusionTwoCategory P d' hF
    have := hD.isLinear.toLocallyLinear
    exact ⟨D', _, _, _, MD', hD', ⟨p'⟩, isLinearDrinfeldCentre_of_areMonoidallyEquivalent ℂ
      (areMonoidallyEquivalent_of_presentation hD' hD (p'.comap E) p) hA⟩
  · rintro ⟨D, _, _, _, MD, hD, ⟨p⟩, hA⟩
    exact ⟨D, _, _, _, MD, hD, ⟨p.comap E⟩, hA⟩

omit [TensorCat.IsFusion ℂ M] hF in
/-- The order of the data is unique. -/
theorem IsGauging.areBraidedEquivalent (hA : IsGauging P d A) (hB : IsGauging P d B) :
    AreBraidedEquivalent ℂ A.braiding B.braiding := by
  obtain ⟨D, _, _, _, MD, hD, ⟨p⟩, hA⟩ := hA
  obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩, hB⟩ := hB
  have := hD'.isLinear.toLocallyLinear
  exact areBraidedEquivalent_of_isLinearDrinfeldCentre hD hA
    (isLinearDrinfeldCentre_of_areMonoidallyEquivalent ℂ
      (areMonoidallyEquivalent_of_presentation hD hD' p p') hB)

omit [TensorCat.IsFusion ℂ M] hF in
/-- The order of the data has a gapped boundary. -/
theorem IsGauging.hasGappedBoundary (hA : IsGauging P d A) : HasGappedBoundary A.braiding :=
  let ⟨D, _, _, _, MD, hD, _, hA⟩ := hA
  ⟨D, _, _, _, MD, hD, hA⟩

variable (P) in
/-- **Every order with emergent fermions and a gapped boundary is the order of a cocycle.** -/
theorem exists_isGauging_of_hasEmergentFermions (hb : HasGappedBoundary A.braiding)
    (hA : HasEmergentFermions ℂ A.monoidal) :
    ∃ (S : FiniteSupergroup.{0}) (_ : S.IsFermionic) (γ : S.carrier → S.carrier → ZMod 2)
      (x : GroupCocycle S γ) (d : FermionDatum), Matches x.val d.cochain d.scalar ∧
        IsGauging P d A := by
  obtain ⟨D, _, _, _, MD, hD, hZ, S₀, hS₀, h₂, hpp⟩ := exists_fermionic_boundary hb hA
  obtain ⟨Ψ, hΨ, hs⟩ := exists_isFermion_of_hasPointParticles hpp hS₀ h₂
  obtain ⟨d, ⟨p⟩⟩ := exists_presentation P hF hD hΨ hs
  obtain ⟨S, hS, γ, x, d', hx, h⟩ := d.exists_groupCocycle
  refine ⟨S, hS, γ, x, d', hx, ?_⟩
  clear hx
  induction h with
  | refl => exact isGauging_of_presentation hF hD p hZ
  | tail _ h ih => exact (isGauging_iff_of_comparison hF h).1 ih

end FurtherProofs.EmergentFermions
