import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianSectionsDescent
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.RelativeNerveConstants
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Constant sections over a category with an initial object

For a diagram of Kan complexes on a category with an initial object, restriction of the sections
of its relative nerve to that object is a homotopy equivalence onto the value there.  So constants
which are an isomorphism at the initial object give a weak equivalence to the sections.

## Main results

* `InfinityCat.RelativeNerve.isWeakEquivalence_constantsOver_of_isInitial`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {P : I ⥤ SSet.{u}} {B : SSet.{u}}
  (c : (Functor.const I).obj B ⟶ P) (i₀ : I)

/-- Constants restricted to an object are the included values there. -/
theorem constantsOver_restrict_objVertex_val {n : SimplexCategoryᵒᵖ} (b : B.obj n) :
    ((constantsOver c ≫ mapOver.restrict (SSet.yonedaEquiv.symm (objVertex i₀))
        (Export.relativeNerve.proj P)).app n b).1 =
      snd _ _ ≫ SSet.yonedaEquiv.symm b ≫ c.app i₀ ≫ valueIncl P i₀ := by
  change (SSet.yonedaEquiv.symm (objVertex i₀) ▷ _) ≫
    (nerve I ◁ SSet.yonedaEquiv.symm b) ≫ (constantFamily c).toHom = _
  ext d ⟨s, t⟩
  refine simplex_ext rfl fun l θ => ?_
  refine eq_of_heq (((map_eqToHom_heq P _ _).trans (map_eqToHom_heq P _ _)).trans
    (HEq.symm ((map_eqToHom_heq P _ _).trans (heq_of_eq ?_))))
  exact (NatTrans.naturality_apply (c.app i₀) θ.op ((SSet.yonedaEquiv.symm b).app d t)).symm

/-- Constants which are an isomorphism at an object restrict there to an isomorphism. -/
theorem isIso_constantsOver_restrict_objVertex [IsIso (c.app i₀)] :
    IsIso (constantsOver c ≫ mapOver.restrict (SSet.yonedaEquiv.symm (objVertex i₀))
        (Export.relativeNerve.proj P)) := by
  have : Mono (valueIncl P i₀) := by
    have h : (fibreValueIso P (𝟙 (nerve I)) i₀).hom ≫
        (fibre (Export.relativeNerve.proj P ≫ 𝟙 _) ((𝟙 (nerve I) : _ ⟶ _).app _ (objVertex i₀))).ι =
      valueIncl P i₀ := rfl
    exact h ▸ mono_comp _ _
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => (isIso_iff_bijective _).2 ⟨?_, fun h => ?_⟩
  · intro b b' e
    have e' := (constantsOver_restrict_objVertex_val c i₀ b).symm.trans
      ((congrArg Subtype.val e).trans (constantsOver_restrict_objVertex_val c i₀ b'))
    have e'' := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) e'
    rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp, ← Category.assoc,
      ← Category.assoc, cancel_mono, cancel_mono] at e''
    exact SSet.yonedaEquiv.symm.injective e''
  · obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (X := i₀) h.1 (h.2.trans (by
      rw [SSet.yonedaEquiv_symm_zero, comp_const]))
    refine ⟨SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v ≫
      inv (c.app i₀)), Subtype.ext ?_⟩
    rw [constantsOver_restrict_objVertex_val, Equiv.symm_apply_apply, Category.assoc,
      Category.assoc]
    erw [IsIso.inv_hom_id_assoc, hv]
    rw [← Category.assoc]
    convert Category.id_comp h.1 using 2
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- **Constants which are an isomorphism at an initial object are a weak equivalence** to the
sections of a diagram of Kan complexes. -/
theorem isWeakEquivalence_constantsOver_of_isInitial (hP : ∀ i, KanComplex (P.obj i))
    (hi₀ : IsInitial i₀) [IsIso (c.app i₀)] :
    HigherCat.IsWeakEquivalence (constantsOver c) := by
  have hv : IsStronglyInitial (X := nerve I) (objVertex i₀) := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial hi₀ n σ hσ
  have hp : SSet.leftFibrations (Export.relativeNerve.proj P) := leftFibrations_proj P hP
  have hr := isHomotopyEquivalence_restrict_of_isLocalAlong hp
    (isLocalAlong_of_leftAnodyne (Over.homMk (SSet.yonedaEquiv.symm (objVertex i₀)) :
      Over.mk (SSet.yonedaEquiv.symm (objVertex i₀)) ⟶ Over.mk (𝟙 (nerve I)))
      hv.leftAnodyne (W := Over.mk (Export.relativeNerve.proj P)) hp)
  have := isIso_constantsOver_restrict_objVertex c i₀
  exact HigherCat.IsWeakEquivalence.of_comp_right hr.isWeakEquivalence
    (HigherCat.isWeakEquivalence_of_isIso _)

end InfinityCat.RelativeNerve
