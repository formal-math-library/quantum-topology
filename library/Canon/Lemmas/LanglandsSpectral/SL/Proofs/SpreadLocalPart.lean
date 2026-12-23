import Canon.Lemmas.LanglandsSpectral.SL.Proofs.MappingFibreSmall
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadAccessible
import Canon.Lemmas.LanglandsSpectral.SL.SmallFibrationModel

/-!
# A small local part of a mapping object

The mapping object of a small discrete left fibration into a left fibration with small mapping
spaces and small fibres keeps the colimits of highly filtered diagrams.  So left fibrations are
local along its points over generators for such a cardinal, and these have small fibres, being maps
out of small local parts: a small simplicial set is equivalent to them.

See more: Lurie, *Higher topos theory*, Propositions 5.4.2.11 and 5.4.7.7.

## Main results

* `LanglandsSpectral.exists_small_localPart_mappingFibration`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.ArrowRetraction InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- **Mapping objects have small local parts.** -/
theorem exists_small_localPart_mappingFibration {A T : SSet.{u + 1}} [Quasicategory A]
    [Quasicategory T] (hA : InfinityCat.IsPresentable.{u} A) (hAs : HasSmallSimplices.{u} A)
    (hAf : HasSmallFillers.{u} A)
    (hcol : ∀ K : SSet.{u + 1}, (∀ d, Small.{u} (K.obj d)) → HasColimitsOfShape K A) {τ : T ⟶ A}
    (hτ : leftFibrations τ) (hτd : IsDiscreteLeftFibration τ)
    (hTs : ∀ a : A _⦋0⦌, Small.{u} {t : T _⦋0⦌ // τ.app _ t = a})
    (hTg : KeepsFilteredColimits Cardinal.aleph0.{u} τ) {N : Over T}
    (hN : leftFibrations N.hom) (hNd : IsDiscreteLeftFibration (N.hom ≫ τ))
    (hNs : ∀ a : A _⦋0⦌, Small.{u} {z : N.left _⦋0⦌ // (N.hom ≫ τ).app _ z = a})
    (hNg : KeepsFilteredColimits Cardinal.aleph0.{u} (N.hom ≫ τ)) {Z : Over A}
    (hZ : leftFibrations Z.hom) (hZs : HasSmallFillers.{u} Z.left)
    (hcl : ∀ a, ∃ S : Set (Z.left _⦋0⦌), Small.{u} S ∧
      ∀ z, Z.hom.app _ z = a → ∃ s ∈ S, ∃ e : Edge s z, IsInvertibleEdge e)
    {κ₀ : Cardinal.{u}} (hκ₀ : κ₀.IsRegular) (hZg : KeepsFilteredColimits κ₀ Z.hom) :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C) (_ : ∀ d, Small.{u} (C.obj d))
      (i : C ⟶ (mappingFibration N ((Over.pullback τ).obj Z)).left),
      ∀ {B : SSet.{u + 1}} [Quasicategory B]
        (c : (mappingFibration N ((Over.pullback τ).obj Z)).left ⟶ B) (V : Over B),
        leftFibrations V.hom → IsLocalAlong (Over.homMk i : Over.mk (i ≫ c) ⟶ Over.mk c) V := by
  obtain ⟨κ₁, hκ₁, hgood⟩ := exists_keepsFilteredColimits_mappingFibration hA hAs hcol hτ hτd hTs
    hTg hN hNd hNs hNg hZ hκ₀ hZg
  obtain ⟨κg, hκg, hgen⟩ := exists_filteredGenerators_of_isPresentable hA
  obtain ⟨κ, hκ, hle₁, hleg⟩ : ∃ κ : Cardinal.{u}, κ.IsRegular ∧ κ₁ ≤ κ ∧ κg ≤ κ := by
    rcases le_total κ₁ κg with h | h
    · exact ⟨κg, hκg, h, le_rfl⟩
    · exact ⟨κ₁, hκ₁, le_rfl, h⟩
  obtain ⟨P, hP, hPc, hPgen⟩ := hgen κ hκ hleg
  let M := mappingFibration N ((Over.pullback τ).obj Z)
  have hM : leftFibrations M.hom := mappingFibration.leftFibrations_hom
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hZ)
  -- the fibres over the generators are small
  obtain ⟨C, hCq, hC, i, hi⟩ := exists_small_isEquivalence_fullSubcomplex_pullback hAf hτ hτd hM P
    (fun a _ => hTs a) fun x hx => by
      let O := outArrows (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ T)
      let p := arrowTriples.hom (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ T) N.hom ≫ τ
      have hO : leftFibrations O.hom := MarkedPair.leftFibrations_outArrows x
      have hp' : leftFibrations (pullback.snd O.hom N.hom) :=
        MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hO
      have hp : leftFibrations p := (hp'.comp hN).comp hτ
      have sq := IsPullback.of_hasPullback O.hom N.hom
      have hg : KeepsFilteredColimits κ (pullback.snd O.hom N.hom ≫ N.hom ≫ τ) :=
        keepsFilteredColimits_of_isPullback_outArrows hκ hτ hN (hTg.of_le hκ.aleph0_le)
          (hNg.of_le hκ.aleph0_le) (hPc _ hx) sq
      refine hasSmallFillers_and_classes_fibre_mappingFibration hAf τ N hZ hZs x
        (small_obj_pullback_fullSubcomplex hAs hτd hNd P (fun a _ => hNs a) x sq
          (Category.assoc _ _ _).symm) hcl (pullback.snd (InfinityCat.fullSubcomplex A P).ι p)
        (isLocalAlong_of_generators hκ hp hPc (fun a => ?_) p hZ)
      obtain ⟨K, hK, h, hKf, hh, hk⟩ := hPgen a
      refine ⟨K, hK, h, hKf, hh, hk, ?_⟩
      rw [← Category.assoc] at hg
      exact hg hKf hh
  let D : A.Subcomplex := InfinityCat.fullSubcomplex A P
  have : Quasicategory D := quasicategory_fullSubcomplex _
  have : Quasicategory (pullback D.ι (M.hom ≫ τ)) :=
    have := leftFibrations.innerFibration
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) D.ι (M.hom ≫ τ) (hM.comp hτ))
    quasicategory_of_innerFibration (pullback.fst D.ι (M.hom ≫ τ))
  refine ⟨C, hCq, hC, i ≫ pullback.snd _ _, fun {B} _ c V hV => ?_⟩
  let η₁ : Over.mk ((i ≫ pullback.snd (InfinityCat.fullSubcomplex A P).ι (M.hom ≫ τ)) ≫ c) ⟶
      Over.mk (pullback.snd (InfinityCat.fullSubcomplex A P).ι (M.hom ≫ τ) ≫ c) :=
    Over.homMk i (Category.assoc _ _ _).symm
  let η₂ : Over.mk (pullback.snd (InfinityCat.fullSubcomplex A P).ι (M.hom ≫ τ) ≫ c) ⟶
      Over.mk c := Over.homMk (pullback.snd _ _)
  have h₁ : IsLocalAlong η₁ V := isLocalAlong_of_isEquivalence η₁ hi hV
  have h₂ : IsLocalAlong η₂ V := isLocalAlong_of_generators hκ (hM.comp hτ) hPc (fun a => by
    obtain ⟨K, hK, h, hKf, hh, hk⟩ := hPgen a
    exact ⟨K, hK, h, hKf, hh, hk, hgood κ hle₁ hκ hKf hh⟩) c hV
  have he : (Over.homMk (i ≫ pullback.snd _ _) :
      Over.mk ((i ≫ pullback.snd (InfinityCat.fullSubcomplex A P).ι (M.hom ≫ τ)) ≫ c) ⟶
        Over.mk c) = η₁ ≫ η₂ := Over.OverMorphism.ext rfl
  rw [he]
  exact h₁.comp h₂

end LanglandsSpectral

end
