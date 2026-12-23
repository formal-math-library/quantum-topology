/-
Fusion 2-categories with the same Drinfeld centre have the same cocycle modulo the point.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesAbsorbed
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MarkedEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.SimplePair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.TwistedPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.ClassComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Existence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationComponents
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Presentation

/-!
# The centre determines the cocycle

Let two fusion 2-categories with the same Drinfeld centre be presented by the data of cocycles.
Their marked objects are equivalent. If the odd objects correspond, the data compare over their
double covers. Otherwise there is a simple 1-morphism from one to a half-braided object that
corresponds to the other, and this comes from the data of the cocycle without the class of the
point.

## Main result

* `FurtherProofs.EmergentFermions.exists_iso_of_isLinearDrinfeldCentre`
-/

universe w w' v v' u u'

open CategoryTheory Bicategory Limits MonoidalCategory HigherFusion FarTopology.Fusion
open StatementNotions StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d d' : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {D' : Type u'} [Bicategory.{w', v'} D'] [∀ a b : D', Preadditive (a ⟶ b)]
  [∀ a b : D', Linear ℂ (a ⟶ b)] {MD' : MonoidalBicategory D'} {S T : FiniteSupergroup.{0}}
  {γ : S.carrier → S.carrier → ZMod 2} {δ : T.carrier → T.carrier → ZMod 2}

/-- **The centre determines the class modulo the point.** -/
theorem exists_iso_of_isLinearDrinfeldCentre (hF : F.IsIsing) {σ : M} (hσ : F.HasCharge 1 σ)
    (hσ' : Simple σ) (hP : P.IsCentral hσ) (hS : S.IsFermionic) (hT : T.IsFermionic)
    (x : GroupCocycle S γ) (y : GroupCocycle T δ) (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.addTwist.val d'.cochain d'.scalar) (hD : IsFusionTwoCategory ℂ MD)
    (hD' : IsFusionTwoCategory ℂ MD') (p : d.Presentation P MD) (p' : d'.Presentation P MD')
    (A : TopologicalOrder) (hA : IsLinearDrinfeldCentre A.braiding ℂ MD)
    (hA' : IsLinearDrinfeldCentre A.braiding ℂ MD') : ∃ e : FiniteSupergroup.Iso S T,
      SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ (QuotientAddGroup.mk y.addTwist.cls) =
        QuotientAddGroup.mk x.cls := by
  have hZ := hasPointParticles_of_presentation hF x hd hD p A hA
  obtain ⟨-, -, K, hK, hl⟩ := hA
  obtain ⟨-, -, K', hK', hl'⟩ := hA'
  obtain ⟨U, s, μ, m, h⟩ := p.exists_isMarkedCentre hF hD hK hl
  obtain ⟨U', s', μ', m', h'⟩ := p'.exists_isMarkedCentre hF hD' hK' hl'
  obtain ⟨Φ, hΦl, hΦ, ⟨i, hi⟩, hn⟩ := h.exists_marked_equivalence hS hZ h'
  have hdn := hd.isNormal_datum x.isNormalised
  have hdn' := hd'.isNormal_datum y.addTwist.isNormalised
  have hD₁ := h'.isFusionTwoCategory_marked
  have h₀ := centralizes_unitBraided hD' U' K'
  obtain ⟨q, hq⟩ := exists_markedPresentation hF hdn hD p μ h.endSwap
  obtain ⟨q', hq'⟩ := exists_markedPresentation hF hdn' hD' p' μ' h'.endSwap
  obtain ⟨q₁, hq₁⟩ := q.exists_along Φ hΦl hΦ
  have hq₂ {n : HalfBraided (marked μ').monoidal} (y : n.obj ⟶ Φ.obj (oddObject μ hD.isLinear))
      (h : Centralizes h'.lifts.central n) (hy : Bicategory.IsEquivalence y) :
      (FermionDelooping.strictCells P (FermionDatum.isTrivialAt_deck hdn.cochain)).IsImage
        q₁.homomorphism.toMonoidalHomomorphismData n.braiding.cells := by
    have h₁ := hn n y h hy
    exact hq₁ _ _ (hq.comp h₁)
  by_cases he : Nonempty (Bicategory.Equivalence (oddObject μ' hD'.isLinear)
    (Φ.obj (oddObject μ hD.isLinear)))
  · obtain ⟨e⟩ := he
    obtain ⟨E⟩ := nonempty_centralComparison_of_isImage hF hdn.cochain hdn'.cochain hD₁
      (n := oddBraided μ' hD'.isLinear) (hq₂ e.hom (centralizes_oddBraided hD'.isLinear h'.lifts h₀)
        ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) hq'
    exact E.exists_iso hd hd'
  obtain ⟨d₂, hd₂⟩ := y.isInvariant.exists_matches hT
  have hd₂n := hd₂.isNormal_datum y.isNormalised
  obtain ⟨D₀, _, _, _, MD₀, hD₀, ⟨p₀⟩⟩ := exists_fusionTwoCategory P d₂ hF
  obtain ⟨U₀⟩ := (centreLaws_of_isFusionTwoCategory hD₀).exists_unit
  obtain ⟨s₀, hs₀, hs₀'⟩ := p₀.exists_isFermion hF hD₀
  obtain ⟨μ₀⟩ := hs₀.square
  have L' := (centreLaws_of_isFusionTwoCategory hD₁).toTensorLaws
  obtain ⟨Ψ, N, ψ, hΨ, ⟨-, I, -⟩, hψ⟩ := exists_twisted_pair hF hP hσ' y hd₂ hd' hD₀ hD' p₀ p'
    (U := U₀) μ₀ hs₀' μ' h'.endSwap
      (centreLaws_of_isFusionTwoCategory (p₀.isFusionTwoCategory_marked hD₀ μ₀)).toTensorLaws L'
  obtain ⟨q₀, hq₀⟩ := exists_markedPresentation (U := U₀) hF hd₂n hD₀ p₀ μ₀ hs₀'
  obtain ⟨q₂, hq₂'⟩ := q₀.exists_along Ψ ⟨fun {a b _ _} _ _ => (hΨ.1.additive a b).map_add,
    fun {a b _ _} r η => (hΨ.1.linear a b).map_smul η r⟩ hΨ.2.isBiequivalence
  have hn₂ := hq₂' _ _ (hq₀.comp ⟨I.hom, I.squares, I.isEquivalence, I.natural, I.monoidal⟩)
  have hne := ψ.isEmpty_equivalence (isSimple_markedPair hD' μ' h'.endSwap L' h'.iso_of_simple) hψ
    ⟨fun j => h'.isEmpty_iso.false ⟨j.hom.val, j.inv.val,
      congrArg Restriction.Cell.val j.hom_inv_id, congrArg Restriction.Cell.val j.inv_hom_id⟩⟩
  have hn' : Simple (𝟙 N.odd.obj) := by
    obtain ⟨b, -, hb, -⟩ := hn₂
    exact (FurtherNotions.Presemisimple.simple_id_iff_of_equivalent ⟨b, hb⟩).2 (q₂.simple_id hF _)
  have hm : Simple (𝟙 (oddObject μ' hD'.isLinear)) := (simple_id_marked_iff hD').2 hD'.simple_unit
  have hm' : Simple (𝟙 (Φ.obj (oddObject μ hD.isLinear))) :=
    have := hΦ.2 (oddObject μ hD.isLinear) (oddObject μ hD.isLinear)
    have : Simple (𝟙 (oddObject μ hD.isLinear)) := (simple_id_marked_iff hD).2 hD.simple_unit
    (Simple.iff_of_iso (Φ.mapId _)).1 (simple_obj (Φ.mapFunctor _ _) (𝟙 _))
  have := hD₁.isLinear.toLocallyLinear
  obtain ⟨x', ⟨e⟩⟩ := q₁.exists_equivalence _ hm
  obtain ⟨i'⟩ := (q₁.nonempty_equivalence_or e hm' hi).resolve_left he
  obtain ⟨j'⟩ := (q₁.nonempty_equivalence_or e hn'
    (Simple.not_isZero (TwoHalfBraiding.Hom.hom ψ.onOdd))).resolve_left fun ⟨e⟩ => hne.false e
  obtain ⟨E⟩ := nonempty_centralComparison_of_isImage hF hdn.cochain
    hd₂n.cochain hD₁ (hq₂ (j'.hom ≫ i'.inv)
      (h'.centralizes_of_absorbs h₀ hn' ψ.onOdd hψ ⟨ψ.absorb⟩)
      (.comp ⟨j'.inv, ⟨j'.unit⟩, ⟨j'.counit⟩⟩ ⟨i'.hom, ⟨i'.counit.symm⟩, ⟨i'.unit.symm⟩⟩)) hn₂
  obtain ⟨e, he⟩ := E.exists_iso hd hd₂
  exact ⟨e, he ▸ congrArg _ (Move.mk_cls_eq (.point rfl)).symm⟩

end FurtherProofs.EmergentFermions
