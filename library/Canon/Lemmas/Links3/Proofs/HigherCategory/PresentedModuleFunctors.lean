/-
The centred bimodules that are presented as categories of module functors.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.CurriedBalanced
import Canon.Lemmas.Links3.Proofs.HigherCategory.ModuleFunctorBimodule
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical

/-!
# Presentations of centred bimodules of module functors

The official `Hom_C (M, L)` is given by a presentation, so it is a property of a centred bimodule to
be `Hom_C (M, L)`.  In the proofs on the Morita theory of braided tensor categories it is one
centred bimodule.  The centred bimodules with an official presentation are those that are equivalent
to it.

## Main result

* `Published3.Links.ModuleFunctorBimodule.nonempty_iff_areEquivalent`: this comparison.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability
open Canon.Bridge.PrTensorCells Published3.Links.CenteredBalanced Published3.Links.CurriedBalanced
open scoped MonoidalLeftAction
open Functor.LaxLeftLinear

namespace Published3.Links.ModuleFunctorBimodule

variable {k : Type u} [Field k]

section Equivalent

attribute [local instance] Canon.TensorCatBimodule.isBilinearAction
  Canon.PresentableLinearCategory.hasColimitsOfSize Canon.TensorCatBimodule.preservesColimits_left
  Canon.TensorCatBimodule.preservesColimits_right Canon.TensorCatBimodule.preservesColimits_right'

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C D E : Canon.CentralAlgebra A B}
  {M : Canon.CenteredBimodule C D} {L : Canon.CenteredBimodule C E} {P : Canon.CenteredBimodule D E}
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))]

/-- A centred bimodule `P` is equivalent to that of the module functors from `M` to `L` if and only
if a balanced functor `M × P ⥤ L` that carries the centred structures identifies it with them. -/
theorem areEquivalent_iff : P.AreEquivalent (M.moduleFunctors L) ↔
    ∃ (T : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier P.carrier
        L.carrier) (hT : Canon.IsCocontinuousBilinear k T.toFunctor),
      (T.CarriesCentering M.centeredLeft P.centeredLeft L.centeredLeft ∧
        T.CarriesCentering M.centeredRight P.centeredRight L.centeredRight) ∧
      (curry T hT).IsEquivalence := by
  constructor
  · rintro ⟨F, hF⟩
    have hb := BraidedDualizability.isCocontinuousBilinear_iff.1
      (isCocontinuousBilinear_evaluation M L)
    have hF' : Canon.IsCocontinuousLinear k F.functor.toFunctor :=
      ⟨F.functor.rightExactLinear.additive, F.functor.rightExactLinear.linear, F.preservesColimits⟩
    refine ⟨(evaluation M L).pullback (Canon.BimoduleFunctor.id k C.carrier D.carrier M.carrier)
      F.functor, ⟨fun m => hF'.comp (hb.cocontinuousLinear_left m),
        fun x => hb.cocontinuousLinear_right (F.functor.toFunctor.obj x)⟩,
      ⟨(carriesCentering_evaluation M L).1.pullback (.id _) F.centered_left,
        (carriesCentering_evaluation M L).2.pullback (.id _) F.centered_right⟩, ?_⟩
    let S := ShrinkHoms.equivalence.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier
      L.carrier)
    let G : P.carrier ⥤ Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier :=
      F.functor.toFunctor ⋙ S.inverse
    have hS : S.inverse.IsEquivalence := S.isEquivalence_inverse
    have : G.IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ F.functor.toFunctor S.inverse hF hS
    exact Functor.isEquivalence_of_iso (F := G) (NatIso.ofComponents
      (fun x => Canon.CocontinuousModuleFunctor.isoMk (Iso.refl (G.obj x).obj.functor)
        fun c m => by
          change μₗ (G.obj x).obj.functor c m ≫ 𝟙 _ =
            c ⊴ₗ 𝟙 _ ≫ μₗ (G.obj x).obj.functor c m ≫ (G.obj x).obj.functor.map (𝟙 _)
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp,
            CategoryTheory.Functor.map_id])
      fun f => Canon.CocontinuousModuleFunctor.hom_ext fun m =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  · rintro ⟨T, hT, h, he⟩
    exact ⟨⟨curryFunctor T hT, (isCocontinuousLinear_curry T hT).preservesColimits,
      isCentered_curryFunctor T hT h.1, isCentered_curryFunctor T hT h.2⟩,
      inferInstanceAs (curry T hT ⋙ (ShrinkHoms.equivalence.{u} _).functor).IsEquivalence⟩

end Equivalent

section Official

attribute [local instance] bimoduleCategory algLeftMonoidal algRightMonoidal

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M : CenteredBimod C D}
  {N : CenteredBimod C E} {P : CenteredBimod D E}

/-- The functor to module functors of the official version is the curried functor. -/
theorem isEquivalence_ofBalanced_iff (T : Canon.BimoduleBalancedFunctor k
    (tens C.toTensCat).carrier (tens D.toTensCat).carrier (tens E.toTensCat).carrier
    (bimod M.toBimodCatB).carrier (bimod P.toBimodCatB).carrier (bimod N.toBimodCatB).carrier)
    (hb : IsCocontinuousBilinear k T.toFunctor)
    (hT : Canon.IsCocontinuousBilinear k T.toFunctor) :
    (CocontinuousModuleFunctor.ofBalanced (TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor)
      (outerStructure T) hb).IsEquivalence ↔ (curry T hT).IsEquivalence :=
  ⟨fun h => @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (curry T hT)
      (CocontinuousFunctor.equivalence k C.carrier M.carrier N.carrier).functor _ h,
    fun _ => Functor.isEquivalence_trans (curry T hT)
      (CocontinuousFunctor.equivalence k C.carrier M.carrier N.carrier).functor⟩

/-- The official presentations are the balanced functors that carry the centred structures and
identify the third bimodule with the module functors. -/
theorem nonempty_presentation_iff : Nonempty (ModuleFunctorPresentation M N P) ↔
    ∃ (T : Canon.BimoduleBalancedFunctor k (tens C.toTensCat).carrier (tens D.toTensCat).carrier
        (tens E.toTensCat).carrier (bimod M.toBimodCatB).carrier (bimod P.toBimodCatB).carrier
        (bimod N.toBimodCatB).carrier) (hT : Canon.IsCocontinuousBilinear k T.toFunctor),
      (T.CarriesCentering (centered M).centeredLeft (centered P).centeredLeft
          (centered N).centeredLeft ∧
        T.CarriesCentering (centered M).centeredRight (centered P).centeredRight
          (centered N).centeredRight) ∧
      (curry T hT).IsEquivalence := by
  constructor
  · rintro ⟨Q⟩
    let T : Canon.BimoduleBalancedFunctor k (tens C.toTensCat).carrier (tens D.toTensCat).carrier
        (tens E.toTensCat).carrier (bimod M.toBimodCatB).carrier (bimod P.toBimodCatB).carrier
        (bimod N.toBimodCatB).carrier := BimoduleBalanced.equiv.symm
      { toBalancedFunctor := Q.eval
        leftLinear := Q.bimoduleStructure.1.1
        rightLinear := Q.bimoduleStructure.1.2
        isBimoduleBalanced := Q.bimoduleStructure.2 }
    have hT : Canon.IsCocontinuousBilinear k T.toFunctor :=
      BraidedDualizability.isCocontinuousBilinear_iff.1 Q.isCocontinuousBilinear
    refine ⟨T, hT, (isCenteredBalanced_iff_carriesCentering M P N T).1 fun p m φ => ?_,
      (isEquivalence_ofBalanced_iff T Q.isCocontinuousBilinear hT).1 Q.isEquivalence⟩
    let := Q.bimoduleStructure.1.1
    exact (eq_comp_iff _ (Functor.LeftLinear.μₗIso (Q.eval.functor.flip.obj φ)
      (C.functor.obj p).1 m) ((Q.eval.functor.mapIso (M.centering p m)).app φ)
        (Q.eval.balancing m (D.functor.obj p).1 φ) _).2 (Q.centering_eq p m φ)
  · rintro ⟨T, hT, h, he⟩
    have hb := BraidedDualizability.isCocontinuousBilinear_iff.2 hT
    exact ⟨ofBalanced T hb h.1 h.2 ((isEquivalence_ofBalanced_iff T hb hT).2 he)⟩

end Official

section All

attribute [local instance] bimoduleCategory

variable {A B : BrTensCat k} {C D E : Canon.CentralAlgebra (br A) (br B)}
  {M : Canon.CenteredBimodule C D} {L : Canon.CenteredBimodule C E} {P : Canon.CenteredBimodule D E}
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))]

/-- **Module functors as a centred bimodule.**  A centred bimodule is an official `Hom_C (M, L)` if
and only if it is equivalent to the centred bimodule of module functors of the proofs. -/
theorem nonempty_iff_areEquivalent : Nonempty (ModuleFunctorPresentation
    ((centeredBimoduleEquiv C D).symm M) ((centeredBimoduleEquiv C E).symm L)
      ((centeredBimoduleEquiv D E).symm P)) ↔ P.AreEquivalent (M.moduleFunctors L) := by
  rw [nonempty_presentation_iff, areEquivalent_iff]
  refine exists_congr fun T => exists_congr fun hT => and_congr_left fun _ => ?_
  rw [← carriesCentering_moveEquiv_iff (algBackIso C) (algBackIso D) (algBackIso E)
    (M := centered ((centeredBimoduleEquiv C D).symm M))
    (N := centered ((centeredBimoduleEquiv D E).symm P))
    (Q := centered ((centeredBimoduleEquiv C E).symm L)) T]
  rw [(centered_symm M).1, (centered_symm M).2, (centered_symm P).1, (centered_symm P).2,
    (centered_symm L).1, (centered_symm L).2]
  exact Iff.rfl

end All

end Published3.Links.ModuleFunctorBimodule
