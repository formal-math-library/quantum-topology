import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentreClass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TwistedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.ClassesModPoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Elementary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Proofs.Gauging

/-!
# Topological orders of supercohomology classes

Let two cocycles of supercohomology be gauged. Their topological orders are equivalent exactly when
the classes of the cocycles modulo the point agree up to an isomorphism of the supergroups.

## Main results

* `FurtherProofs.EmergentFermions.areBraidedEquivalent_of_mk_cls_eq`
* `FurtherProofs.EmergentFermions.exists_pullback_eq_of_areBraidedEquivalent`
-/

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion StatementNotions
open StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d d' : FermionDatum} {S T : FiniteSupergroup.{0}}
  {γ γ' : S.carrier → S.carrier → ZMod 2} {δ : T.carrier → T.carrier → ZMod 2}
  {A B : TopologicalOrder} (hF : F.IsIsing) {σ : M} (hσ : F.HasCharge 1 σ) (hσ' : Simple σ)
  (hP : P.IsCentral hσ)

include hF hσ hσ' hP

/-- Cocycles that differ by moves have the same orders. -/
theorem areBraidedEquivalent_of_eqvGen (hS : S.IsFermionic) {x y : GroupCocycle S γ}
    (h : Relation.EqvGen Move x y) (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.val d'.cochain d'.scalar) (hA : IsGauging P d A) (hB : IsGauging P d' B) :
    AreBraidedEquivalent ℂ A.braiding B.braiding := by
  induction h generalizing A B d d' with
  | rel x y h =>
    by_cases hxy : y.val = x.addTwist.val
    · obtain ⟨D, _, _, _, MD, hD, ⟨p⟩, hA⟩ := hA
      obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩, hB⟩ := hB
      exact areBraidedEquivalent_of_isLinearDrinfeldCentre hD hA
        (isLinearDrinfeldCentre_of_addTwist hF hσ' hP x hd (hxy ▸ hd') hD hD' p p' hB)
    · exact ((isGauging_iff_of_comparison hF ((comparison_of_move h hd hd').resolve_left hxy)).1
        hA).areBraidedEquivalent hB
  | refl x =>
    exact ((isGauging_iff_of_comparison hF (x.isInvariant.comparison_of_matches hd hd')).1
      hA).areBraidedEquivalent hB
  | symm x y _ ih =>
    exact TopologicalOrder.areBraidedEquivalent_symm hA.hasGappedBoundary (ih hd' hd hB hA)
  | trans x y z _ _ ih ih' =>
    obtain ⟨d₁, h₁⟩ := y.isInvariant.exists_matches hS
    obtain ⟨C, hC⟩ := exists_isGauging P d₁ hF
    exact areBraidedEquivalent_trans (ih hd h₁ hA hC) (ih' h₁ hd' hC hB)

/-- **Cocycles of one class modulo the point have the same orders.** -/
theorem areBraidedEquivalent_of_mk_cls_eq (hS : S.IsFermionic) {x : GroupCocycle S γ}
    {y : GroupCocycle S γ'} (h : (QuotientAddGroup.mk x.cls : SupercohomologyModPoint S) =
      QuotientAddGroup.mk y.cls) (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.val d'.cochain d'.scalar) (hA : IsGauging P d A) (hB : IsGauging P d' B) :
    AreBraidedEquivalent ℂ A.braiding B.braiding := by
  obtain ⟨z, hz, hz'⟩ := exists_cls_withParity y x
  obtain ⟨d₁, h₁⟩ := z.isInvariant.exists_matches hS
  exact areBraidedEquivalent_of_eqvGen hF hσ hσ' hP hS
    ((mk_cls_eq_iff hS x z).1 (h.trans (congrArg _ hz'.symm))) hd h₁ hA
    ((isGauging_iff_of_comparison hF
      (y.isInvariant.comparison_withParity hd' x.parity_move (hz ▸ h₁))).1 hB)

/-- **Equivalent orders have cocycles of one class modulo the point**, up to an isomorphism of the
supergroups. -/
theorem exists_pullback_eq_of_areBraidedEquivalent (hS : S.IsFermionic) (hT : T.IsFermionic)
    {x : GroupCocycle S γ} {y : GroupCocycle T δ} (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.val d'.cochain d'.scalar) (hA : IsGauging P d A) (hB : IsGauging P d' B)
    (h : AreBraidedEquivalent ℂ A.braiding B.braiding) : ∃ e : FiniteSupergroup.Iso S T,
      SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ (QuotientAddGroup.mk y.cls) =
        QuotientAddGroup.mk x.cls := by
  obtain ⟨z, hz⟩ := y.exists_cls_eq hT (y.cls - twistClass T)
  replace hz : z.addTwist.cls = y.cls := by rw [z.cls_addTwist, hz, sub_add_cancel]
  obtain ⟨d₁, h₁⟩ := z.addTwist.isInvariant.exists_matches hT
  obtain ⟨C, hC⟩ := exists_isGauging P d₁ hF
  have hBC := areBraidedEquivalent_of_mk_cls_eq hF hσ hσ' hP hT (congrArg _ hz.symm) hd' h₁ hB hC
  obtain ⟨D, _, _, _, MD, hD, ⟨p⟩, hA⟩ := hA
  obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩, hC⟩ := hC
  obtain ⟨e, he⟩ := exists_iso_of_isLinearDrinfeldCentre hF hσ hσ' hP hS hT x z hd h₁ hD hD' p p' A
    hA (isLinearDrinfeldCentre_of_areBraidedEquivalent hD' hC (areBraidedEquivalent_trans h hBC))
  exact ⟨e, hz ▸ he⟩

end FurtherProofs.EmergentFermions
