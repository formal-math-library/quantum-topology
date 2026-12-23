/-
The module 2-category of a largest connected étale algebra of the endomorphisms of the unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MaximalAlgebra
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FreeSimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Generator
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonadFinite
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.BraidRep.SimpleMap

/-!
# Augmented objects over a connected étale algebra

For a connected étale algebra `A` among the endomorphisms of the unit of a fusion 2-category over
an algebraically closed field, the objects `Y` with an algebra augmentation of `𝟙 Y ⊗ A` form an
indecomposable finite semisimple linear module 2-category.

* `HigherFusion.Reduction.exists_freeAlg`: the free augmented object, with simple identity.
* `HigherFusion.Reduction.isFiniteSemisimpleTwoCategory_alg`: finite semisimplicity.
* `HigherFusion.Reduction.isIndecomposable_algModule`: indecomposability.
* `HigherFusion.Reduction.exists_maximal_algModule`: the case of a largest algebra.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] {k : Type w₀} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  {MC : MonoidalBicategory M} (hM : IsFusionTwoCategory k MC)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (A : EndMonoidal MC.tensorUnit.unit) [MonObj A]

/-- The pointwise monad `𝟙 Y ⊗ A` of an algebra among the endomorphisms of the unit. -/
abbrev algMonad : TransMonad (partialObj MC.tensor MC.tensorUnit.unit) :=
  endMonad MC.toTensorAssociator (a := A) (monadMul A) (monadUnit A)

variable (hA : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ; IsCondensable k A)

omit [LocallyLinear k M] in
include hA in
/-- The multiplication is commutative for the interchange. -/
theorem endSwap_monadMul : (MC.tensorUnit.endSwap θ A A).hom ≫ monadMul A = monadMul A :=
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  let _ := hA.1
  IsCommMonObj.mul_comm A

include hA in
/-- The unit of a connected algebra is not zero. -/
theorem monadUnit_ne_zero : monadUnit A ≠ 0 := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  intro h
  have := postcomp_additive k MC.tensorUnit.unit (b := MC.tensorUnit.unit) A
  have hid : 𝟙 A = 0 := by
    rw [← Iso.inv_hom_id (Bicategory.leftUnitor A),
      show (Bicategory.leftUnitor A).hom = monadUnit A ▷ A ≫ monadMul A from
      (MonObj.one_mul (X := A)).symm, h,
      show (0 : 𝟙 MC.tensorUnit.unit ⟶ A) ▷ A = 0 from (postcomp _ A).map_zero _ _,
      zero_comp, comp_zero]
  have : Subsingleton (𝟙 MC.tensorUnit.unit ⟶ A) := ⟨fun g g' => by
    rw [← Category.comp_id g, ← Category.comp_id g', hid, comp_zero, comp_zero]⟩
  exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hA.2.2)

include hM hA in
/-- Connected étale algebras have free augmented objects with simple identity, which generate. -/
theorem exists_freeAlg :
    ∃ J : (algMonad A).Alg, Simple (𝟙 J) ∧
      ∀ m : (algMonad A).Alg, ¬ IsZero (𝟙 m) →
        ∃ (c : M) (f : tensorAlg MC.toTensorAssociator (monadMul A) (monadUnit A) c J ⟶ m),
          ¬ IsZero f := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have hC := hM.isFiniteSemisimpleTwoCategory
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := hA.2.1
  have hsep : IsSeparableMonad (p := A) := ⟨s, hs₂.symm, hs₃.symm, hs₁⟩
  obtain ⟨z, l, r, S, hS⟩ := hC.separableMonadsSplit _ A hsep
  have : IsSplitEpi S.adj.counit := hS
  let Sp := Splitting.ofMonadSplitting S (section_ S.adj.counit) (IsSplitEpi.id _)
  have hc₀ : IsCasimir (monadMul A) (monadUnit A) (monadUnit A ≫ s) :=
    isCasimir_of_section (MonObj.one_mul (X := A)) (MonObj.mul_one (X := A)) hs₂.symm hs₃.symm hs₁
  let J := freeAlg MC.tensorUnit (monadMul A) (monadUnit A) Sp θ (endSwap_monadMul θ A hA)
  have hzz := (hC.isFiniteSemisimple z z).1
  have hz : Simple (𝟙 z) := Sp.simple_id hA.2.2 (monadUnit_ne_zero θ A hA)
  refine ⟨J, (haveI : IsPresemisimple (J.obj ⟶ J.obj) := hzz.toIsPresemisimple
    (TransMonad.simple_id_iff J).2 hz), fun m hm => ?_⟩
  have hm' : ¬ IsZero (𝟙 m.obj) := fun h =>
    hm ((IsZero.iff_id_eq_zero _).2 (h.eq_of_src _ _))
  exact ⟨m.obj, exists_nonzero_from_free MC _ _ Sp θ _ hC hM.isLinear hc₀ m hm'⟩

include hM hA in
/-- The module 2-category is indecomposable. -/
theorem isIndecomposable_algModule :
    (algModule MC (monadMul A) (monadUnit A)).IsIndecomposable := by
  obtain ⟨J, hJ, hgen⟩ := exists_freeAlg hM θ A hA
  exact isIndecomposable_of_generator k _ J hgen

include hM in
/-- The augmented objects form a finite semisimple 2-category. -/
theorem isFiniteSemisimpleTwoCategory_alg [IsAlgClosed k] :
    IsFiniteSemisimpleTwoCategory (algMonad A).Alg k := by
  have hC := hM.isFiniteSemisimpleTwoCategory
  have : ∀ a b : M, ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor a b).Additive :=
    fun a b => additive_partialObj MC k hM.isLinear _ a b
  refine TransMonad.isFiniteSemisimpleTwoCategory hC
    (fun X => hC.isFiniteSemisimple _ _) fun X hX => ?_
  have := isEquivalence_partialObj_mapFunctor MC X X
  have := (BraidRep.simple_map_iff
    ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor X X) (𝟙 X)).2 hX
  exact @Simple.of_iso _ _ _ _ _ this ((partialObj MC.tensor MC.tensorUnit.unit).mapId X).symm

include hM in
/-- **A fusion 2-category acts indecomposably on the augmented objects over a largest connected
étale algebra of the endomorphisms of its unit.** -/
theorem exists_maximal_algModule [IsAlgClosed k] :
    ∃ (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
      (A : EndMonoidal MC.tensorUnit.unit) (_ : MonObj A),
      letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      IsCondensable k A ∧ (∀ (B : EndMonoidal MC.tensorUnit.unit) [MonObj B],
        IsCondensable k B → FPdim B ≤ FPdim A) ∧
      IsFiniteSemisimpleTwoCategory (algMonad A).Alg k ∧
      (algModule MC (monadMul A) (monadUnit A)).IsLinear k ∧
      (algModule MC (monadMul A) (monadUnit A)).IsIndecomposable := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have := isFusion_endUnit hM
  obtain ⟨A, _, hA, hmax⟩ := exists_isCondensable_maximal k (C := EndMonoidal MC.tensorUnit.unit)
  exact ⟨θ, A, inferInstance, hA, hmax, isFiniteSemisimpleTwoCategory_alg hM A,
    algModule_isLinear _ _ k hM.isLinear, isIndecomposable_algModule hM θ A hA⟩

end HigherFusion.Reduction
