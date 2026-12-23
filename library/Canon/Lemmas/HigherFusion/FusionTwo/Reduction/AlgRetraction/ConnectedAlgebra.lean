/-
The free retraction of augmented objects over a connected étale algebra.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.ComponentCutSimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.ExistsFreeRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.FreeAction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.FreeAdjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.FreeBiadjunction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MaximalModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor

/-!
# The free retraction over a connected étale algebra

For a connected étale algebra among the endomorphisms of the unit, the free augmented object `J`
gives the module 2-functor `c ↦ c ▷ J`. Its value at the unit, forgotten, is joined to the unit by
the forgetful 1-morphism of the splitting of the algebra, whose free 1-morphism is adjoint to it
on both sides. So the augmented objects have a free retraction with adjoints.

* `HigherFusion.Reduction.exists_freeRetraction_alg`: the free retraction.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {M : Type u} [Bicategory.{w, v} M] {k : Type w₀} [Field k] [IsAlgClosed k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  {MC : MonoidalBicategory M} (hM : IsFusionTwoCategory k MC)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (A : EndMonoidal MC.tensorUnit.unit) [MonObj A]
  (hA : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ; IsCondensable k A)

include hM hA in
/-- **Augmented objects over a connected étale algebra have a free retraction with adjoints.** -/
theorem exists_freeRetraction_alg :
    ∃ (z : M) (Sp : Splitting (monadMul A) (monadUnit A) z)
      (R : FreeRetraction k (algModule MC (monadMul A) (monadUnit A))),
      let J := freeAlg MC.tensorUnit (monadMul A) (monadUnit A) Sp θ (endSwap_monadMul θ A hA)
      Simple (𝟙 J) ∧
      (∀ m : (algMonad A).Alg, ¬ IsZero (𝟙 m) →
        ∃ (c : M) (f : tensorAlg MC.toTensorAssociator (monadMul A) (monadUnit A) c J ⟶ m),
          ¬ IsZero f) ∧
      R.free = (algModule MC (monadMul A) (monadUnit A)).freeFunctor J ∧
      R.forget = forgetModule MC (monadMul A) (monadUnit A) ∧
      HasAdjoints R.sect ∧ HasAdjoints R.retr ∧
      ∃ u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget,
        IsBiadjunction (F := R.free) (G := R.forget) u R.retr := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have hC := hM.isFiniteSemisimpleTwoCategory
  have : ∀ p q : M, IsIdempotentComplete (p ⟶ q) := fun p q =>
    have := (hC.isFiniteSemisimple p q).1
    inferInstance
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := hA.2.1
  have hsep : IsSeparableMonad (p := A) := ⟨t, ht₂.symm, ht₃.symm, ht₁⟩
  obtain ⟨z, l, r, S, hS⟩ := hC.separableMonadsSplit _ A hsep
  have : IsSplitEpi S.adj.counit := hS
  let Sp := Splitting.ofMonadSplitting S (section_ S.adj.counit) (IsSplitEpi.id _)
  have hc₀ : IsCasimir (monadMul A) (monadUnit A) (monadUnit A ≫ t) :=
    isCasimir_of_section (MonObj.one_mul (X := A)) (MonObj.mul_one (X := A)) ht₂.symm ht₃.symm ht₁
  let J := freeAlg MC.tensorUnit (monadMul A) (monadUnit A) Sp θ (endSwap_monadMul θ A hA)
  let I := MC.tensorUnit.unit
  let Alg := algModule MC (monadMul A) (monadUnit A)
  have hη := monadUnit_ne_zero θ A hA
  have hzz := (hC.isFiniteSemisimple z z).1
  have hz : Simple (𝟙 z) :=
    haveI := hzz.toIsPresemisimple
    Sp.simple_id hA.2.2 hη
  have hJz : Simple (𝟙 J.obj) := hz
  have hJ : Simple (𝟙 J) :=
    haveI : IsPresemisimple (J.obj ⟶ J.obj) := hzz.toIsPresemisimple
    (TransMonad.simple_id_iff J).2 hz
  have hgen : ∀ m : (algMonad A).Alg, ¬ IsZero (𝟙 m) →
      ∃ (c : M) (f : tensorAlg MC.toTensorAssociator (monadMul A) (monadUnit A) c J ⟶ m),
        ¬ IsZero f := fun m hm =>
    ⟨m.obj, exists_nonzero_from_free MC _ _ Sp θ _ hC hM.isLinear hc₀ m fun h =>
      hm ((IsZero.iff_id_eq_zero _).2 (h.eq_of_src _ _))⟩
  -- the forgetful 1-morphism is adjoint to the free one on both sides
  have hu : S.adj.unit ≠ 0 := fun h => hη <| by rw [← S.unit_ψ, h, zero_comp]
  have hspan : ∀ s : 𝟙 I ⟶ l ≫ r, ∃ c : k, s = c • S.adj.unit := fun s => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (monadUnit A) hη).1 hA.2.2 (s ≫ S.ψ.hom)
    refine ⟨c, (cancel_mono S.ψ.hom).1 ?_⟩
    rw [Linear.smul_comp, S.unit_ψ]
    exact hc.symm
  obtain ⟨adjrl⟩ := nonempty_adjunction_symm hC S.adj hu hspan
  -- the free module 2-functor at the unit
  let free := Alg.freeFunctor J
  have := algModule_isLinear (monadMul A) (monadUnit A) k hM.isLinear
  have he : IsEquivalence (Alg.unitApp J : free.obj I ⟶ J) := Alg.freeFunctor_obj_unit J
  have he' : IsEquivalence (Alg.unitApp J : free.obj I ⟶ J).1 := by
    obtain ⟨e', ⟨i₁⟩, ⟨i₂⟩⟩ := he
    exact ⟨e'.1, ⟨TransMonad.isoVal i₁⟩, ⟨TransMonad.isoVal i₂⟩⟩
  obtain ⟨e', ⟨ie⟩, ⟨ie'⟩, ⟨ae⟩, ⟨ae'⟩⟩ := exists_inverse_adjoint he'
  obtain ⟨ν, ⟨iν⟩⟩ := exists_app_unit_iso (F := free.comp (forgetModule MC (monadMul A) (monadUnit A)))
    (G := ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)) ((Alg.unitApp J).1 ≫ r)
  obtain ⟨σ, ⟨iσ⟩⟩ := exists_app_unit_iso (F := ModuleTwoFunctor.id (ModuleTwoCategory.regular MC))
    (G := free.comp (forgetModule MC (monadMul A) (monadUnit A))) (l ≫ e')
  obtain ⟨adj⟩ := nonempty_adjunction_of_app_unit σ ν
    (adjOfIsoRight ((S.adj.comp ae').ofIsoLeft iσ.symm) iν.symm)
  obtain ⟨adj'⟩ := nonempty_adjunction_of_app_unit ν σ
    (adjOfIsoRight ((ae.comp adjrl).ofIsoLeft iν.symm) iσ.symm)
  have hk := SemisimpleAbelian.exists_smul_id_of_division k
    (fun g : 𝟙 J.obj ⟶ 𝟙 J.obj => (eq_or_ne g 0).imp_right
      (hC.isFiniteSemisimple J.obj J.obj).isIso_of_ne_zero)
    ((hC.isFiniteSemisimple J.obj J.obj).2.1 _ _)
  obtain ⟨F, e, heq, hF⟩ := exists_free_action MC (monadMul A) (monadUnit A) Sp θ
    (endSwap_monadMul θ A hA) J.obj
  have hν : IsCutSimple MC (monadUnit A ≫ t) k (n := free.obj J.obj) (m := J)
      (ν.trans.app J.obj) :=
    isCutSimple_component free ν he iν k (Y := J)
      (isCutSimple_of_free hM.isLinear hc₀ heq hF hk (id_nonzero _))
  have hAlg := isFiniteSemisimpleTwoCategory_alg hM A
  obtain ⟨sect, retr, incl, proj, h, h₃, h₄, hretr⟩ := exists_freeRetraction hc₀ hM.isLinear hC hAlg free
    (Alg.freeFunctor_isLinear J k) adj adj' (J := J) hgen hν
  refine ⟨z, Sp, ⟨forgetModule MC (monadMul A) (monadUnit A), free, forgetModule_isLinear,
    Alg.freeFunctor_isLinear J k, sect, retr, incl, proj, h⟩, hJ, hgen, rfl, rfl, h₃, h₄, σ, ?_⟩
  -- the biadjunction
  let e₁ : free.obj MC.tensorUnit.unit ⟶ J := Alg.unitApp J
  let j : σ.trans.app I ≫ ν.trans.app I ≅ A :=
    whiskerRightIso iσ _ ≪≫ whiskerLeftIso _ iν ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ie' r ≪≫ λ_ r) ≪≫ S.ψ
  let p₁ : Retract (𝟙 (free.obj I).obj) (ν.trans.app I ≫ σ.trans.app I) :=
    (Retract.ofIso (ie ≪≫ whiskerLeftIso e₁.1 (λ_ e').symm)).trans
      (((⟨Sp.s, Sp.r, Sp.s_r⟩ : Retract (𝟙 z) (r ≫ l)).map (postcomp z e' ⋙ precomp _ e₁.1)).trans
        (Retract.ofIso (whiskerLeftIso _ (α_ r l e') ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso iν.symm _ ≪≫ whiskerLeftIso _ iσ.symm)))
  exact isBiadjunction_free free hc₀ hM.isLinear hC (MonObj.one_mul (X := A)) adj he iν
    (fun Y => by
      obtain ⟨F, e, heq, -⟩ := exists_free_action MC (monadMul A) (monadUnit A) Sp θ
        (endSwap_monadMul θ A hA) Y
      exact ⟨F, e, heq⟩) j p₁ retr hretr

end HigherFusion.Reduction
