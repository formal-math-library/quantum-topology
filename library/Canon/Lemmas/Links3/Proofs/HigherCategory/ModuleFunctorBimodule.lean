/-
The centred bimodule of module functors in the proofs and its official presentation.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.CenteredBalanced
import Canon.Lemmas.Links3.Proofs.HigherCategory.VerticalComposition
import Canon.Lemmas.Links3.Proofs.ModuleCategory.CocontinuousFunctor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Basic
import Canon.Published3.BraidedMorita.ModuleFunctors

/-!
# Centred bimodules of module functors

Let `M` and `L` be centred bimodules with the same source `C`.  The proofs on the Morita theory of
braided tensor categories make the cocontinuous `C`-module functors from `M` to `L` a centred
bimodule, if they form a locally presentable category.  It is the official `Hom_C (M, L)`, which is
given by a presentation: the evaluation `(m, F) ↦ F m` presents it.

## Main definitions

* `Published3.Links.ModuleFunctorBimodule.evaluation`: the evaluation as a balanced functor.
* `Published3.Links.ModuleFunctorBimodule.presentation`: the presentation that it gives.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability
open Canon.Bridge.PrTensorCells Published3.Links.CenteredBalanced

namespace Published3.Links.ModuleFunctorBimodule

variable {k : Type u} [Field k]

section Evaluation

attribute [local instance] Canon.TensorCatBimodule.isBilinearAction
  Canon.PresentableLinearCategory.hasColimitsOfSize Canon.TensorCatBimodule.preservesColimits_left
  Canon.TensorCatBimodule.preservesColimits_right Canon.TensorCatBimodule.preservesColimits_right'

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C D E : Canon.CentralAlgebra A B}
  (M : Canon.CenteredBimodule C D) (L : Canon.CenteredBimodule C E)
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))]

/-- The **evaluation** `(m, F) ↦ F m` of module functors, as a balanced functor of bimodules. -/
noncomputable def evaluation : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier
    M.carrier (M.moduleFunctors L).carrier L.carrier :=
  Canon.CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier E.carrier
    M.carrier L.carrier

/-- The evaluation is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_evaluation :
    IsCocontinuousBilinear k (evaluation M L).toFunctor :=
  BraidedDualizability.isCocontinuousBilinear_iff.2
    Canon.CocontinuousModuleFunctor.isCocontinuousBilinear_evalShrink

/-- The evaluation carries both centred structures. -/
theorem carriesCentering_evaluation :
    (evaluation M L).CarriesCentering M.centeredLeft (M.moduleFunctors L).centeredLeft
        L.centeredLeft ∧
      (evaluation M L).CarriesCentering M.centeredRight (M.moduleFunctors L).centeredRight
        L.centeredRight :=
  ⟨Canon.CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering _ _,
    Canon.CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering _ _⟩

end Evaluation

section Transport

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T T' T'' : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}
  {s' t' : Canon.CentralStructure k A.carrier B.carrier T'.carrier}
  {s'' t'' : Canon.CentralStructure k A.carrier B.carrier T''.carrier}
  (e : CentralStructureIso s t) (e' : CentralStructureIso s' t') (e'' : CentralStructureIso s'' t'')
  {M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) ⟨T', s'⟩}
  {N : Canon.CenteredBimodule (⟨T', s'⟩ : Canon.CentralAlgebra A B) ⟨T'', s''⟩}
  {Q : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) ⟨T'', s''⟩}
  (S : Canon.BimoduleBalancedFunctor k T.carrier T'.carrier T''.carrier M.carrier N.carrier
    Q.carrier)

/-- A balanced functor carries centred structures if and only if it carries the moved ones. -/
theorem carriesCentering_moveEquiv_iff :
    (S.CarriesCentering (moveEquiv e e' M).centeredLeft (moveEquiv e' e'' N).centeredLeft
        (moveEquiv e e'' Q).centeredLeft ∧
      S.CarriesCentering (moveEquiv e e' M).centeredRight (moveEquiv e' e'' N).centeredRight
        (moveEquiv e e'' Q).centeredRight) ↔
    S.CarriesCentering M.centeredLeft N.centeredLeft Q.centeredLeft ∧
      S.CarriesCentering M.centeredRight N.centeredRight Q.centeredRight :=
  have := e.leftIso_isMonoidal
  have := e'.leftIso_isMonoidal
  have := e''.leftIso_isMonoidal
  have := e.rightIso_isMonoidal
  have := e'.rightIso_isMonoidal
  have := e''.rightIso_isMonoidal
  and_congr
    (VerticalComposites.carriesCentering_move_iff S e.leftIso e'.leftIso e''.leftIso _ _ _)
    (VerticalComposites.carriesCentering_move_iff S e.rightIso e'.rightIso e''.rightIso _ _ _)

end Transport

attribute [local instance] bimoduleCategory algLeftMonoidal algRightMonoidal

variable {A B : BrTensCat k}

/-- Isomorphisms at the beginning of a composite of morphisms move to the other side. -/
theorem eq_comp_iff {K : Type*} [Category* K] {X₀ X₁ X₂ X₃ Y : K} (f : X₀ ⟶ Y) (a : X₀ ≅ X₁)
    (b : X₁ ≅ X₂) (c : X₂ ≅ X₃) (g : X₃ ⟶ Y) :
    f = a.hom ≫ b.hom ≫ c.hom ≫ g ↔ g = c.inv ≫ b.inv ≫ a.inv ≫ f := by
  rw [Iso.eq_inv_comp, Iso.eq_inv_comp, Iso.eq_inv_comp, eq_comm]

section Official

variable {C D E : CentralAlg A B} {M : CenteredBimod C D} {N : CenteredBimod C E}
  {P : CenteredBimod D E}
  (T : Canon.BimoduleBalancedFunctor k (tens C.toTensCat).carrier (tens D.toTensCat).carrier
    (tens E.toTensCat).carrier (bimod M.toBimodCatB).carrier (bimod P.toBimodCatB).carrier
    (bimod N.toBimodCatB).carrier)

/-- The isomorphisms of a balanced functor of the proofs with the outer actions. -/
noncomputable def outerStructure :
    (TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor).BimoduleStructure C.carrier E.carrier :=
  ⟨(balancedLeftLinear T, balancedRightLinear T), isBimoduleBalanced_ofOther T⟩

/-- A balanced functor of the proofs from `M × P` to `N` presents `P` as `Hom_C (M, N)` if it is
cocontinuous in each variable, carries the centred structures and identifies `P` with the category
of module functors. -/
noncomputable def ofBalanced (hb : IsCocontinuousBilinear k T.toFunctor)
    (hl : T.CarriesCentering (centered M).centeredLeft (centered P).centeredLeft
      (centered N).centeredLeft)
    (hr : T.CarriesCentering (centered M).centeredRight (centered P).centeredRight
      (centered N).centeredRight)
    (he : (CocontinuousModuleFunctor.ofBalanced
      (TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor) (outerStructure T)
        hb).IsEquivalence) :
    ModuleFunctorPresentation M N P where
  eval := .ofOther T.toBalancedFunctor
  bimoduleStructure := outerStructure T
  isCocontinuousBilinear := hb
  isEquivalence := he
  centering_eq p m φ :=
    letI := (outerStructure T).1.1
    letI F := TensorCat.BalancedFunctor.ofOther T.toBalancedFunctor
    (eq_comp_iff _ (Functor.LeftLinear.μₗIso (F.functor.flip.obj φ) (C.functor.obj p).1 m)
      ((F.functor.mapIso (M.centering p m)).app φ) (F.balancing m (D.functor.obj p).1 φ) _).1
        ((isCenteredBalanced_iff_carriesCentering M P N T).2 ⟨hl, hr⟩ p m φ)

end Official

section All

variable {C D E : Canon.CentralAlgebra (br A) (br B)}
  (M : Canon.CenteredBimodule C D) (L : Canon.CenteredBimodule C E)
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))]

/-- The two centred structures of a bimodule come back from the official one. -/
theorem centered_symm :
    (moveEquiv (algBackIso C) (algBackIso D)
        (centered ((centeredBimoduleEquiv C D).symm M))).centeredLeft = M.centeredLeft ∧
      (moveEquiv (algBackIso C) (algBackIso D)
        (centered ((centeredBimoduleEquiv C D).symm M))).centeredRight = M.centeredRight :=
  have h := (centeredBimoduleEquiv C D).apply_symm_apply M
  ⟨eq_of_heq (congr_arg_heq Canon.CenteredBimodule.centeredLeft h),
    eq_of_heq (congr_arg_heq Canon.CenteredBimodule.centeredRight h)⟩

/-- **Module functors as a centred bimodule.**  The centred bimodule of the cocontinuous module
functors from `M` to `L` in the proofs is the official `Hom_C (M, L)`, presented by the evaluation,
for the centred bimodules of any central algebras. -/
noncomputable def presentation : ModuleFunctorPresentation ((centeredBimoduleEquiv C D).symm M)
    ((centeredBimoduleEquiv C E).symm L)
    ((centeredBimoduleEquiv D E).symm (M.moduleFunctors L)) :=
  have h := (carriesCentering_moveEquiv_iff (algBackIso C) (algBackIso D) (algBackIso E)
    (M := centered ((centeredBimoduleEquiv C D).symm M))
    (N := centered ((centeredBimoduleEquiv D E).symm (M.moduleFunctors L)))
    (Q := centered ((centeredBimoduleEquiv C E).symm L)) (evaluation M L)).1 (by
      rw [(centered_symm M).1, (centered_symm M).2, (centered_symm (M.moduleFunctors L)).1,
        (centered_symm (M.moduleFunctors L)).2, (centered_symm L).1, (centered_symm L).2]
      exact carriesCentering_evaluation M L)
  ofBalanced (evaluation M L) (isCocontinuousBilinear_evaluation M L) h.1 h.2
    (inferInstanceAs ((ShrinkHoms.equivalence.{u} (Canon.CocontinuousModuleFunctor k C.carrier
      M.carrier L.carrier)).symm.trans (CocontinuousFunctor.equivalence k C.carrier M.carrier
        L.carrier)).functor.IsEquivalence)

end All

end Published3.Links.ModuleFunctorBimodule
