/-
Invertibility tested on a category equivalent to the vector spaces.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.Lemmas.FurtherTheory.AlgTwoRex
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.MiddleRestriction
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.UnitBimodules
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.RestrictedComposites
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Labels

/-!
# Invertibility tested on a category equivalent to the vector spaces

An inverse of a braided tensor category is witnessed by 1-morphisms to the vector spaces and back.
They may as well end at any braided tensor category equivalent to the vector spaces: restriction
along the equivalence changes them into 1-morphisms to the vector spaces.

* `exists_restrict`: the restricted 1-morphisms and their composites.
* `areEquivalentOne_regular_vect`: over the vector spaces, the composite stays trivial.
* `HasInverse.of_unitObject`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability
open Canon.Bridge.PrTensorCells

attribute [local instance] brBraided Cardinal.fact_isRegular_aleph0

namespace HigherFusion.IsInvertibleBraidedCategory

variable {k : Type u} [Field k]

/-- An equivalence preserves compact objects. -/
theorem isFinitelyPresentable_obj {X Y : Type (u + 1)} [Category.{u} X] [Category.{u} Y]
    (U : X ⥤ Y) [U.IsEquivalence] (x : X) (hx : IsFinitelyPresentable.{u} x) :
    IsFinitelyPresentable.{u} (U.obj x) :=
  isCardinalPresentable_of_isEquivalence x Cardinal.aleph0.{u} U

/-- 1-morphisms to `V` and back restrict to every `W` with a braided equivalence `W ⥤ V`, with the
same composite over the middle and with the same tensor category as the other composite. -/
theorem exists_restrict {P V W : BrTensCat k} (U : (br W).carrier ⥤ (br V).carrier) [U.Braided]
    [U.IsEquivalence] (hU : Canon.IsCocontinuousLinear k U) (hP : IsObj P) (hV : IsObj V)
    {C : CentralAlg P V} {D : CentralAlg V P} {E : CentralAlg P P} {F : CentralAlg V V}
    (hC : IsOne C) (hD : IsOne D) (hF : IsOne F) (c : CentralAlg.Composite C D E)
    (d : CentralAlg.Composite D C F) :
    ∃ (C' : CentralAlg P W) (D' : CentralAlg W P) (F' : CentralAlg W W),
      (IsOne C' ∧ IsOne D' ∧ IsOne F') ∧ Nonempty (CentralAlg.Composite C' D' E) ∧
        Nonempty (CentralAlg.Composite D' C' F') ∧ F'.toTensCat = F.toTensCat := by
  have hU' := fun x hx => isFinitelyPresentable_obj U x hx
  let eC := (algBackIso (Objects.restrictTarget (alg C) U hU)).symm
  let eD := (algBackIso (Objects.restrictSource (alg D) U hU)).symm
  refine ⟨algBack (Objects.restrictTarget (alg C) U hU),
    algBack (Objects.restrictSource (alg D) U hU),
    algBack (Objects.restrictTarget (Objects.restrictSource (alg F) U hU) U hU), ⟨?_, ?_, ?_⟩,
    ⟨compositeBack (CentralStructureIso.compositionFst eC (CentralStructureIso.compositionSnd eD
      (Objects.compositionRestrictMiddle (algComposition c) U hU)))⟩,
    ⟨compositeBack (CentralStructureIso.compositionFst eD (CentralStructureIso.compositionSnd eC
      (CentralStructureIso.compositionTarget
        (algBackIso (Objects.restrictTarget (Objects.restrictSource (alg F) U hU) U hU)).symm
          (Objects.compositionRestrictTarget U
            (Objects.compositionRestrictSource U (algComposition d) hU) hU))))⟩, rfl⟩
  · exact ⟨hC.1, fun x w hx hw => hC.1.2.2 _ _ (hC.2 x (𝟙_ V.carrier) hx hV.2.1)
      (hC.2 (𝟙_ P.carrier) (U.obj w) hP.2.1 (hU' w hw))⟩
  · exact ⟨hD.1, fun w x hw hx => hD.1.2.2 _ _
      (hD.2 (U.obj w) (𝟙_ P.carrier) (hU' w hw) hP.2.1) (hD.2 (𝟙_ V.carrier) x hV.2.1 hx)⟩
  · exact ⟨hF.1, fun x y hx hy => hF.1.2.2 _ _
      (hF.2 (U.obj x) (𝟙_ V.carrier) (hU' x hx) hV.2.1)
      (hF.2 (𝟙_ V.carrier) (U.obj y) hV.2.1 (hU' y hy))⟩

/-- Let `V` be equivalent to the vector spaces. If a central algebra of `V` over itself is equivalent
to the identity of `V`, every central structure over the vector spaces on its tensor category is
equivalent to the identity of the vector spaces. -/
theorem areEquivalentOne_regular_vect {V : BrTensCat k}
    (U : (BrTensCat.vect k).toTensCat.carrier ⥤ V.toTensCat.carrier) [U.Monoidal]
    [U.IsEquivalence] (hU : IsCocontinuousLinear k U) {F : CentralAlg V V}
    {F' : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)} (hF : F'.toTensCat = F.toTensCat)
    (h : AreEquivalentOne F (CentralAlg.regular V)) :
    AreEquivalentOne F' (CentralAlg.regular (BrTensCat.vect k)) := by
  obtain ⟨T, G, hG, hG'⟩ := F'
  dsimp only at hF
  subst hF
  obtain ⟨M, N, P, Q, ⟨hM, hN, hP, hQ⟩, ⟨c⟩, ⟨e⟩, ⟨d⟩, ⟨e'⟩⟩ := h
  let M₀ : BimodCatB F.toTensCat V.toTensCat := M.toBimodCatB
  let N₀ : BimodCatB V.toTensCat F.toTensCat := N.toBimodCatB
  let Q₀ : BimodCatB V.toTensCat V.toTensCat := Q.toBimodCatB
  let c₀ : BimodCatB.Composite M₀ N₀ P.toBimodCatB := c.toComposite
  let d₀ : BimodCatB.Composite N₀ M₀ Q₀ := d.toComposite
  let M' := TensBridge.restrictRight U hU M₀
  let N' := TensBridge.restrictLeft U hU N₀
  let Q' := TensBridge.restrictLeft U hU (TensBridge.restrictRight U hU Q₀)
  obtain ⟨c'⟩ := TensBridge.nonempty_composite_restrictMiddle c₀ U hU
  obtain ⟨d₁⟩ := RigidField.nonempty_composite_restrictRight d₀ U hU
  obtain ⟨d'⟩ := TensBridge.nonempty_composite_restrictLeft (F := U) (hF := hU) d₁
  have hU' := fun x hx => isFinitelyPresentable_obj U x hx
  refine ⟨AdjointOne.centre M', AdjointOne.centre N', AdjointOne.centre P.toBimodCatB,
    AdjointOne.centre Q', ⟨⟨hM.1, hM.2.1, fun m x hm hx => hM.2.2 m (U.obj x) hm (hU' x hx)⟩,
      ⟨hN.1, fun x n hx hn => hN.2.1 (U.obj x) n (hU' x hx) hn, hN.2.2⟩, hP,
      ⟨hQ.1, fun x m hx hm => hQ.2.1 (U.obj x) m (hU' x hx) hm,
        fun m x hm hx => hQ.2.2 m (U.obj x) hm (hU' x hx)⟩⟩,
    ⟨AdjointOne.centreComposite c'⟩, ?_, ⟨AdjointOne.centreComposite d'⟩, ?_⟩
  · let H : AdjointOne.centre P.toBimodCatB ⟶ CenteredBimod.regular ⟨F.toTensCat, G, hG, hG'⟩ :=
      ⟨e.hom.toHom, LevelOne.centering_comm_of_vect _⟩
    have : H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
      (equivalenceOfCentered e).isEquivalence_functor
    exact ⟨(exists_centeredEquivalence_hom_eq H).choose⟩
  · let Ψ : Q'.carrier ⥤ V.toTensCat.carrier := e'.hom.toHom.toBimoduleFunctor.toFunctor
    have : Ψ.IsEquivalence := (equivalenceOfCentered e').isEquivalence_functor
    have hΨ : IsCocontinuousLinear k Ψ :=
      ⟨e'.hom.toHom.toBimoduleFunctor.isRightExactLinear.1,
        e'.hom.toHom.toBimoduleFunctor.isRightExactLinear.2.1, e'.hom.toHom.preservesColimits⟩
    obtain ⟨H₀, hH₀⟩ := FurtherProofs.WittPowers.exists_bimodHom_vect (M := Q')
      (N := BimodCatB.regular (BrTensCat.vect k).toTensCat) (Ψ ⋙ U.inv)
      (hΨ.comp k (isCocontinuousLinear_inv hU))
    let R := CentralAlg.regular (BrTensCat.vect k)
    let Z : CenteredBimod R R := AdjointOne.centre Q'
    let H : Z ⟶ CenteredBimod.regular R :=
      ⟨H₀, LevelOne.centering_comm_of_vect (M := Z) (N := CenteredBimod.regular R) H₀⟩
    have : H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
      change H₀.toBimoduleFunctor.toFunctor.IsEquivalence
      rw [hH₀]
      infer_instance
    exact ⟨(exists_centeredEquivalence_hom_eq H).choose⟩

/-- To show that `X` is invertible it is enough to have the 1-morphisms to `V` and back, with their
composites equivalent to identities, for one `V` that is equivalent to the vector spaces. -/
theorem HasInverse.of_unitObject {V X Y P : BrTensCat k}
    (U : (BrTensCat.vect k).carrier ⥤ V.carrier) [U.Braided] [U.Additive] [U.Linear k]
    [U.IsEquivalence] (hV : IsObj V) (hY : IsObj Y) (hP : IsObj P) (T : BrTensCat.Product X Y P)
    (C : CentralAlg P V) (D : CentralAlg V P) (E : CentralAlg P P) (F : CentralAlg V V)
    (h : IsOne C ∧ IsOne D ∧ IsOne E ∧ IsOne F) (hE : Nonempty (CentralAlg.Composite C D E))
    (hE' : AreEquivalentOne E (CentralAlg.regular P)) (hF : Nonempty (CentralAlg.Composite D C F))
    (hF' : AreEquivalentOne F (CentralAlg.regular V)) : HasInverse X := by
  obtain ⟨c⟩ := hE
  obtain ⟨d⟩ := hF
  have hU : IsCocontinuousLinear k U := ⟨inferInstance, inferInstance, inferInstance⟩
  let U₁ : (br (BrTensCat.vect k)).carrier ⥤ (br V).carrier := U
  let _ : U₁.Braided := ‹U.Braided›
  have : U₁.IsEquivalence := ‹U.IsEquivalence›
  let U₂ : (BrTensCat.vect k).toTensCat.carrier ⥤ V.toTensCat.carrier := U
  let _ : U₂.Monoidal := ‹U.Braided›.toMonoidal
  have : U₂.IsEquivalence := ‹U.IsEquivalence›
  obtain ⟨C', D', F', ⟨hC', hD', hF₁⟩, hE₁, hF₂, hT⟩ :=
    exists_restrict U₁ (isCocontinuousLinear_iff.1 hU) hP hV h.1 h.2.1 h.2.2.2 c d
  exact ⟨Y, P, ⟨hY, hP⟩, ⟨T⟩, C', D', E, F', ⟨hC', hD', h.2.2.1, hF₁⟩, hE₁, hE', hF₂,
    areEquivalentOne_regular_vect U₂ hU hT hF'⟩

end HigherFusion.IsInvertibleBraidedCategory
