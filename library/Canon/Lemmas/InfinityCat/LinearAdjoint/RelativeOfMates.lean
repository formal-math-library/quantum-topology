import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.InfinityCat.LinearRelativeLeftAdjoint

/-!
# Linear adjoints from invertible mates at the objects of the monoidal infinity-category

An adjoint of the underlying functor of a linear functor induces an adjoint on the homotopy
category of the fibre over `[0]`, and a one-letter word is the word of an object of the underlying
infinity-category of `A`.  So when the mates at these words are invertible the adjoint underlies
an adjoint among linear functors (Lurie, *Higher algebra*, Example 7.3.2.8).

## Main results

* `InfinityCat.IsLinearFunctor.exists_linear_rightAdjoint_of_mates`: right adjoints.
* `InfinityCat.IsLinearFunctor.exists_linear_leftAdjoint_of_mates`: left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction

namespace InfinityCat

/-- A one-letter word is the word of an object of the underlying infinity-category. -/
theorem exists_eq_objectWord {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    (W : Word (baseFunctor p) (ordinal 0) IsLastVertex)
    (hW : (⟨(baseFunctor p).obj W.obj, W.s, W.t⟩ : Σ d, (d ⟶ ordinal 0) × (d ⟶ ordinal 0)) =
      ⟨ordinal.{u} 1, vertexHom.{u} 1 0, vertexHom.{u} 1 (Fin.last 1)⟩) :
    ∃ a, W = objectWord p a := by
  obtain ⟨obj, s, t, mem⟩ := W
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective obj
  have hd : (baseFunctor p).obj (HomotopyCategory.mk x) = ordinal 1 := congrArg Sigma.fst hW
  have hst : ∀ {d : (DeltaN.{u} 1)ᵒᵖ} {s t : d ⟶ ordinal 0} (h : d = ordinal 1),
      (⟨d, s, t⟩ : Σ d, (d ⟶ ordinal 0) × (d ⟶ ordinal 0)) =
          ⟨ordinal.{u} 1, vertexHom.{u} 1 0, vertexHom.{u} 1 (Fin.last 1)⟩ →
        s = eqToHom h ≫ vertexHom 1 0 ∧ t = eqToHom h ≫ vertexHom 1 (Fin.last 1) := by
    intro d s t h he
    subst h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
    exact ⟨(Category.id_comp _).symm, (Category.id_comp _).symm⟩
  obtain ⟨rfl, rfl⟩ := hst hd hW
  exact ⟨⟨x, (vertex_mem_fibre_iff _ _ _).2
    ((nerveEquiv.symm_apply_apply _).symm.trans (congrArg nerveEquiv.symm hd))⟩, rfl⟩

variable {A : SSet.{u}} {M N : SSet.QCat.{u}} {p : A ⟶ NDelta.{u} 1} {r : M.obj ⟶ A}
  {r' : N.obj ⟶ A} {F : M ⟶ N} (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
  (hF : IsLinearFunctor p r r' F.hom)
  [hM₀ : Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [hN₀ : Quasicategory (tensoredUnderlying p r' : SSet.{u})]

include hM hN

/-- A right adjoint of the underlying functor of a linear functor underlies a right adjoint
among linear functors when the mates at the objects of `A` are invertible. -/
theorem IsLinearFunctor.exists_linear_rightAdjoint_of_mates
    {G : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk hF.underlying) G)
    (hmate : ∀ a, ∀ {G₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
        (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
      (adj₀ : (hF.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀) (k),
      IsIso (adj₀.homEquiv ((act hM.isTensored_homotopy (objectWord p a)).obj (G₀.obj k))
        ((act hN.isTensored_homotopy (objectWord p a)).obj k)
        (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
          (objectWord p a)).hom.app (G₀.obj k) ≫
            (act hN.isTensored_homotopy (objectWord p a)).map (adj₀.counit.app k)))) :
    ∃ (G' : N ⟶ M) (adj' : InfinityCat.Adjunction F G'), IsLinearAdjunction p r r' adj' ∧
      ∃ hG' : IsLinearFunctor p r' r G'.hom, SSet.NatEquiv hG'.underlying G.hom := by
  have : InnerFibration p := hM.isDeltaMonoidal.isCoCartesianFibration.1
  have : InnerFibration (r ≫ p) := hM.isCoCartesianFibration.1
  have : InnerFibration (r' ≫ p) := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  obtain ⟨Gh, ⟨adjh⟩⟩ := adj.homotopyCategoryAdjunction.exists_rightAdjoint_along
    (Φ := fibreHo p r 0) (Ψ := fibreHo p r' 0) (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0))
  refine hF.exists_linear_rightAdjoint hM hN (G₀ := G) adj adjh ?_
  intro W hW m
  obtain ⟨a, rfl⟩ := exists_eq_objectWord W hW
  exact hmate a adjh m

/-- A left adjoint of the underlying functor of a linear functor underlies a left adjoint among
linear functors when the mates at the objects of `A` are invertible. -/
theorem IsLinearFunctor.exists_linear_leftAdjoint_of_mates
    {L : (⟨_, hN₀⟩ : QCat.{u}) ⟶ ⟨_, hM₀⟩}
    (adj : InfinityCat.Adjunction L (ObjectProperty.homMk hF.underlying))
    (hmate : ∀ a, ∀ {L₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
        (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
      (adj₀ : L₀ ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor) (k),
      IsIso ((adj₀.homEquiv ((act hN.isTensored_homotopy (objectWord p a)).obj k)
        ((act hM.isTensored_homotopy (objectWord p a)).obj (L₀.obj k))).symm
        ((act hN.isTensored_homotopy (objectWord p a)).map (adj₀.unit.app k) ≫
          ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
            (objectWord p a)).inv.app (L₀.obj k)))) :
    ∃ (L' : N ⟶ M) (adj' : InfinityCat.Adjunction L' F), IsLinearAdjunction p r' r adj' ∧
      ∃ hL' : IsLinearFunctor p r' r L'.hom, SSet.NatEquiv hL'.underlying L.hom := by
  have : InnerFibration p := hM.isDeltaMonoidal.isCoCartesianFibration.1
  have : InnerFibration (r ≫ p) := hM.isCoCartesianFibration.1
  have : InnerFibration (r' ≫ p) := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := hN.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1 0
  have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1 0
  obtain ⟨Lh, ⟨adjh⟩⟩ := adj.homotopyCategoryAdjunction.exists_leftAdjoint_along
    (Φ := fibreHo p r 0) (Ψ := fibreHo p r' 0) (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN 0))
  refine hF.exists_linear_leftAdjoint hM hN (L₀ := L) adj adjh ?_
  intro W hW m
  obtain ⟨a, rfl⟩ := exists_eq_objectWord W hW
  exact hmate a adjh m

end InfinityCat
