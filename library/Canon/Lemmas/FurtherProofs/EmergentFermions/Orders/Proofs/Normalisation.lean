import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.OrdinaryCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Proofs.Classification
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.PresentedFermion
import Canon.FurtherNotions.FermionicBoundary

/-!
# The topological orders of ordinary cocycles

An ordinary cocycle of the quotient of a supergroup by fermion parity is a supercohomology class.
The boundary of its order contains the 2-vector spaces that the quotient grades and the cocycle
twists.

## Main results

* `FurtherProofs.EmergentFermions.exists_boundary_gradedTwoVect`
-/

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion StatementNotions
open StatementNotions.Supercocycle FurtherNotions

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d : FermionDatum} {S : FiniteSupergroup.{0}}
  {γ : S.carrier → S.carrier → ZMod 2} {A : TopologicalOrder} (hF : F.IsIsing) {σ : M}
  (hσ : F.HasCharge 1 σ) (hσ' : Simple σ) (hP : P.IsCentral hσ)

include hF hσ hσ' hP

/-- **Boundaries of the orders of ordinary cocycles contain graded 2-vector spaces.** -/
theorem exists_boundary_gradedTwoVect (hS : S.IsFermionic)
    {α : (Fin 4 → S.carrier ⧸ Subgroup.zpowers S.parity) → ℂˣ} (hα : IsNormalizedCocycle α)
    {x : GroupCocycle S γ} (h : QuotientAddGroup.mk x.cls = ordinaryClass S α hα)
    (hd : Matches x.val d.cochain d.scalar) (hA : IsGauging P d A) :
    ∃ C : FermionicFusionTwoCategory, IsLinearDrinfeldCentre A.braiding ℂ C.monoidal ∧
      ∃ L : MonoidalHomomorphism (GradedTwoVect.monoidal α hα) C.monoidal,
        L.toPseudofunctor.IsLinear ℂ ∧
          ∀ x y, (∃ f : L.obj x ⟶ L.obj y, ¬ IsZero f) → ∃ f : x ⟶ y, ¬ IsZero f := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have := (TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian ℂ M).1.toHasFiniteBiproducts
  let y := ordinaryCocycle hα x
  obtain ⟨d', h'⟩ := y.isInvariant.exists_matches hS
  obtain ⟨B, hB⟩ := exists_isGauging P d' hF
  have hAB := areBraidedEquivalent_of_mk_cls_eq hF hσ hσ' hP hS
    (h.trans (mk_cls_ordinaryCocycle hα x).symm) hd h' hA hB
  obtain ⟨D, _, _, _, MD, hD, ⟨p⟩, hB⟩ := hB
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_section_of_matches hα x h'
  exact ⟨⟨D, MD, hD, p.hasPointParticles hF hD⟩,
    isLinearDrinfeldCentre_of_areBraidedEquivalent hD hB hAB,
    p.exists_gradedTwoVect hα hD (Simple.not_isZero _) s hs₁ hs₂ hs₃⟩

end FurtherProofs.EmergentFermions
