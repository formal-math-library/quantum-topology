import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.DatumHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.PullbackDatum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Proofs.Classification
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.PresentedFermion
import Canon.FurtherNotions.FermionicBoundary

/-!
# Functoriality of the topological orders of supercohomology classes

The class of an order is pulled back along a homomorphism of supergroups when the boundaries with a
fermion have a linear monoidal functor over the homomorphism.

## Main results

* `FurtherProofs.EmergentFermions.exists_boundary_homomorphism`
-/

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion StatementNotions
open StatementNotions.Supercocycle FurtherNotions

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d d' : FermionDatum} {S T : FiniteSupergroup.{0}}
  {γ : S.carrier → S.carrier → ZMod 2} {δ : T.carrier → T.carrier → ZMod 2}
  {A B : TopologicalOrder} (hF : F.IsIsing)

include hF

variable {σ : M} (hσ : F.HasCharge 1 σ) (hσ' : Simple σ) (hP : P.IsCentral hσ)

include hσ hσ' hP

/-- **Homomorphisms of supergroups give functors of boundaries.** -/
theorem exists_boundary_homomorphism (hS : S.IsFermionic) {x : GroupCocycle S γ}
    {y : GroupCocycle T δ} (f : FiniteSupergroup.Hom S T)
    (h : SupercohomologyModPoint.pullback f (QuotientAddGroup.mk y.cls) = QuotientAddGroup.mk x.cls)
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches y.val d'.cochain d'.scalar)
    (hA : IsGauging P d A) (hB : IsGauging P d' B) :
    ∃ C D : FermionicFusionTwoCategory, IsLinearDrinfeldCentre A.braiding ℂ C.monoidal ∧
      IsLinearDrinfeldCentre B.braiding ℂ D.monoidal ∧
      ∃ L : MonoidalHomomorphism C.monoidal D.monoidal, L.toPseudofunctor.IsLinear ℂ := by
  obtain ⟨z, hz, hz'⟩ := exists_cls_comap f y
  obtain ⟨d₁, ⟨E⟩, h₁⟩ := hd'.exists_hom y.isInvariant f
  obtain ⟨C, hC⟩ := exists_isGauging P d₁ hF
  have hAC := areBraidedEquivalent_of_mk_cls_eq hF hσ hσ' hP hS
    (h.symm.trans (congrArg QuotientAddGroup.mk hz'.symm)) hd (hz ▸ h₁) hA hC
  obtain ⟨D, _, _, _, MD, hD, ⟨p⟩, hC⟩ := hC
  obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩, hB⟩ := hB
  exact ⟨⟨D, MD, hD, p.hasPointParticles hF hD⟩, ⟨D', MD', hD', p'.hasPointParticles hF hD'⟩,
    isLinearDrinfeldCentre_of_areBraidedEquivalent hD hC hAC, hB, E.exists_homomorphism hD hD' p p'⟩

end FurtherProofs.EmergentFermions
