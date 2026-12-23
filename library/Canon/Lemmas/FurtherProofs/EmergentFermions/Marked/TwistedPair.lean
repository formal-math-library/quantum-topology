import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PresentationUniqueness
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageSecondFactor
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.InverseEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPairHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PairImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.CentralComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.NormalDatum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.AbsorbingPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedPairImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationComparison

/-!
# Odd pairs of twisted data

If two data belong to a cocycle and to its sum with the cocycle of the point, then the marked
objects of the two fusion 2-categories are equivalent. The odd pair of one goes to an odd pair of
the other that has a simple 1-morphism from its own.

## Main results

* `FurtherProofs.EmergentFermions.GroupCocycle.exists_crossedPair`: in the delooping.
* `FurtherProofs.EmergentFermions.exists_twisted_pair`
-/

universe w w₁ v v₀ v₁ u u₀ u₁

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion StatementNotions
open StatementNotions.Supercocycle FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open SymBicatComp (compMonoidal)

noncomputable section

namespace FurtherProofs.EmergentFermions

open StepDelooping FermionDelooping

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d d' : FermionDatum}
  {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- The comparison of the marked data of a cocycle and of its sum with the twist takes the odd pair
of the deck transformation to one with a simple 1-morphism from that of the other. -/
theorem GroupCocycle.exists_crossedPair (hF : F.IsIsing) {σ : M} {hσ : F.HasCharge 1 σ}
    (hP : P.IsCentral hσ) (hs : Simple σ) (x : GroupCocycle S γ)
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches x.addTwist.val d'.cochain d'.scalar)
    (hdn : d.cochain.IsNormal) (hdn' : d'.cochain.IsNormal) [InverseLines P d.marked.cochain]
    [InverseLines P d'.marked.cochain] :
    ∃ (E : d.marked.Comparison d'.marked) (X : OddCells (d'.marked.monoidal P).toTensorAssociator)
      (φ : (FermionDatum.deckPair P hdn').Hom X), Simple φ.onOdd ∧
      (FermionDatum.deckPair P hdn).IsImage (E.homomorphism P).toMonoidalHomomorphismData X := by
  obtain ⟨E, hE⟩ := x.exists_comparison_addTwist hd hd'
  have h₁ := FermionDatum.isTrivialAt_one_marked hdn'
  have hu := FermionDatum.isTrivialAt_deck hdn'
  obtain ⟨φ, hφ⟩ := exists_hom_crossedPair hF h₁ (d'.isMark_marked hdn') hu d'.deck.mul_self hσ hs
    hP
  exact ⟨E, _, φ, hφ ▸ (simple_iff (absorbHom (c := d'.marked.involution) hσ d'.deck.elt)).2 hs,
    hE.isImage_crossedPair P hF _ _ _ h₁ _ hu _⟩

variable {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D} {D' : Type u₁} [Bicategory.{w₁, v₁} D']
  [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)] {MD' : MonoidalBicategory D'}

omit [TensorCat.IsFusion ℂ M] in
/-- Images along a presentation composed with a comparison of data. -/
theorem FermionDatum.Presentation.isImage_comap_pair {E : d.Comparison d'}
    {p : d'.Presentation P MD} {X : OddCells (d.monoidal P).toTensorAssociator}
    {Z : OddCells MD.toTensorAssociator} :
    X.IsImage (p.comap E).homomorphism.toMonoidalHomomorphismData Z ↔
      X.IsImage (compMonoidal (E.homomorphism P).toMonoidalHomomorphismData
        p.homomorphism.toMonoidalHomomorphismData) Z :=
  ⟨fun ⟨a, b, h⟩ => ⟨⟨a.1, a.2, a.3, a.4, a.5⟩, ⟨b.1, b.2, b.3, b.4, b.5⟩, h⟩,
    fun ⟨a, b, h⟩ => ⟨⟨a.1, a.2, a.3, a.4, a.5⟩, ⟨b.1, b.2, b.3, b.4, b.5⟩, h⟩⟩

/-- **The marked objects of data that differ by the cocycle of the point** are equivalent, and the
odd pair of one goes to a pair with a simple 1-morphism from the odd pair of the other. -/
theorem exists_twisted_pair (hF : F.IsIsing) {σ : M} {hσ : F.HasCharge 1 σ} (hP : P.IsCentral hσ)
    (hσ' : Simple σ) (x : GroupCocycle S γ) (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches x.addTwist.val d'.cochain d'.scalar) (hD : IsFusionTwoCategory ℂ MD)
    (hD' : IsFusionTwoCategory ℂ MD') (p : d.Presentation P MD) (p' : d'.Presentation P MD')
    {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
    (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj) (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))
    {U' : CentreUnit MD'} {s' : (unitBraided U').obj ⟶ (unitBraided U').obj}
    (μ' : s' ≫ s' ≅ 𝟙 (unitBraided U').obj)
    (hs' : ∀ θ, (MD'.tensorUnit.endSwap θ s' s').hom = -𝟙 (s' ≫ s'))
    (L : TensorLaws (marked μ).monoidal) (L' : TensorLaws (marked μ').monoidal) :
    ∃ (Φ : MonoidalHomomorphism (marked μ).monoidal (marked μ').monoidal) (N : OddPair L')
      (ψ : (markedPair μ' hD'.isLinear hs' L').Hom N),
      IsLinearBiequivalence ℂ Φ.toPseudofunctor ∧
      (markedPair μ hD.isLinear hs L).cells.IsImage Φ.toMonoidalHomomorphismData N.cells ∧
      Simple (TwoHalfBraiding.Hom.hom ψ.onOdd) := by
  have hdn := hd.isNormal_datum x.isNormalised
  have hdn' := hd'.isNormal_datum x.addTwist.isNormalised
  obtain ⟨_⟩ := nonempty_inverseLines P d.marked.cochain
  obtain ⟨_⟩ := nonempty_inverseLines P d'.marked.cochain
  obtain ⟨q, hq⟩ := exists_markedPresentation_pair hF hdn hD p μ hs L
  obtain ⟨q', hq'⟩ := exists_markedPresentation_pair hF hdn' hD' p' μ' hs' L'
  obtain ⟨E, X, φ, hφ, hX⟩ := x.exists_crossedPair hF hP hσ' hd hd' hdn.cochain hdn'.cochain
  have hPD := p.isFusionTwoCategory_marked hD μ
  have hPD' := p'.isFusionTwoCategory_marked hD' μ'
  obtain ⟨Φ, hΦ, hE⟩ := q.exists_homomorphism hPD hPD' (q'.comap E)
  have hΦ' := hΦ.2.isBiequivalence
  have : ∀ a b, (Φ.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    hΦ'.2
  obtain ⟨N, hN⟩ := (markedPair μ hD.isLinear hs L).exists_isImage L L' Φ hΦ'
  have : ∀ a b, (q'.homomorphism.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a
    b).IsEquivalence := q'.isEquivalence_mapFunctor
  have hNr := (hq.comp hN).of_areTensorEquivalent (AreTensorEquivalent.symm hE)
  have : ∀ a b, ((E.homomorphism P).toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a
    b).IsEquivalence := fun _ _ =>
      FermionDelooping.isEquivalence_mapFunctor_relabel (F := F) (φ := E.equiv.toMonoidHom)
        (hφ := E.map_involution) E.equiv.injective _ _
  have hXN : X.IsImage q'.homomorphism.toMonoidalHomomorphismData N.cells :=
    hX.of_comp_right (fun ⟨b⟩ => by
      obtain ⟨a, rfl⟩ := E.equiv.surjective b
      exact ⟨⟨a⟩, 𝟙 _, .id _⟩) (FermionDatum.Presentation.isImage_comap_pair.1 hNr)
  have := hPD'.isLinear.toLocallyLinear
  obtain ⟨ψ, e, e', he, he', ⟨i⟩⟩ := OddPair.exists_hom ℂ hPD'.isLinear
    (exists_cover_of_simple hPD'.isFiniteSemisimpleTwoCategory q'.exists_equivalence) φ hq' hXN
  refine ⟨Φ, N, ψ, hΦ, hN, ?_⟩
  have := Reduction.isEquivalence_precomp (z := N.odd.obj) he
  have : (postcomp (q'.homomorphism.toMonoidalHomomorphismData.obj
      (FermionDatum.deckPair P hdn'.cochain).odd) e').IsEquivalence :=
    Reduction.isEquivalence_postcomp he' _
  have : Simple (q'.homomorphism.toMonoidalHomomorphismData.map φ.onOdd) :=
    simple_obj (q'.homomorphism.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor _ _) _
  have : Simple (q'.homomorphism.toMonoidalHomomorphismData.map φ.onOdd ≫ e') :=
    simple_obj (postcomp _ e') _
  exact @Simple.of_iso _ _ _ _ _ (@simple_obj _ _ _ _ _ _ (precomp _ e) _ _ this) i

end FurtherProofs.EmergentFermions
