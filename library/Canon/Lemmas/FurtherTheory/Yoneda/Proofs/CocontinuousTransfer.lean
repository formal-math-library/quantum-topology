import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionCocontinuous
import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.SmallReplacement
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# The universal property of presheaves on a small simplicial set

Precomposition with an equivalence identifies the functors that preserve small colimits.  So
when a small simplicial set `S` has an inner anodyne map to a small quasicategory `C`, presheaves
on `C` and presheaves on `S` are both free cocompletions of `S`.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6.

## Main results

* `FurtherTheory.preservesSmallColimits_comp_equivalence_iff`
* `FurtherTheory.exists_isEquivalence_pre_cocontinuousFunctors`
* `FurtherTheory.isEquivalence_restriction_of_innerAnodyne`
* `FurtherTheory.isEquivalence_restriction_presheaves_of_innerAnodyne`
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace FurtherTheory

variable {D D' E : SSet.{u}} [Quasicategory E] {r : D ⟶ D'}

/-- Preservation of small colimits is unchanged by precomposition with an equivalence. -/
theorem preservesSmallColimits_comp_equivalence_iff (hE : InfinityCat.HasSmallColimits.{w} E)
    (hr : InfinityCat.IsEquivalence r) (F : D' ⟶ E) :
    SSet.PreservesSmallColimits.{w} (r ≫ F) ↔ SSet.PreservesSmallColimits.{w} F := by
  obtain ⟨hD, hD', g, hg₁, hg₂⟩ := id hr
  have hg : InfinityCat.IsEquivalence g := ⟨hD', hD, r, hg₂.symm, hg₁.symm⟩
  have heq : ∀ {A B : SSet.{u}} {f : A ⟶ B}, InfinityCat.IsEquivalence f →
      SSet.PreservesSmallColimits.{w} f := fun {_ _ f} hf => by
    have := hf.1
    have := hf.2.1
    exact (InfinityCat.preservesSmallColimits_iff f).2 fun K _ =>
      InfinityCat.preservesColimitsOfShape_of_isEquivalence hf K
  refine ⟨fun h => ?_, fun h => InfinityCat.PresentableObj.preservesSmallColimits_comp (heq hr) h⟩
  refine InfinityCat.preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => InfinityCat.hasColimitsOfShape_of_isCocomplete hE hK)
    (InfinityCat.PresentableObj.preservesSmallColimits_comp (heq hg) h) ?_
  simpa only [Category.assoc, Category.id_comp] using hg₂.comp_right F

/-- Precomposition with an equivalence is an equivalence between the infinity-categories of
functors that preserve small colimits. -/
theorem exists_isEquivalence_pre_cocontinuousFunctors (hE : InfinityCat.HasSmallColimits.{w} E)
    (hr : InfinityCat.IsEquivalence r) :
    ∃ R : (InfinityCat.cocontinuousFunctors.{w} D' E : SSet.{u}) ⟶
        InfinityCat.cocontinuousFunctors.{w} D E,
      R ≫ (InfinityCat.cocontinuousFunctors.{w} D E).ι =
          (InfinityCat.cocontinuousFunctors.{w} D' E).ι ≫ (pre r).app E ∧
        InfinityCat.IsEquivalence R := by
  have := hr.1
  have := hr.2.1
  refine InfinityCat.exists_isEquivalence_restrict_of_iff (InfinityCat.CatTransfer.isEquivalence_pre hr E)
    (fun x => ?_) fun a b hab ha => ?_
  · rw [InfinityCat.mem_cocontinuousFunctors_iff_forall_shape,
      InfinityCat.mem_cocontinuousFunctors_iff_forall_shape, homOfVertex_pre_app_vertex,
      ← InfinityCat.preservesSmallColimits_iff, ← InfinityCat.preservesSmallColimits_iff]
    exact (preservesSmallColimits_comp_equivalence_iff hE hr _).symm
  · rw [InfinityCat.mem_cocontinuousFunctors_iff_forall_shape,
      ← InfinityCat.preservesSmallColimits_iff] at ha ⊢
    refine InfinityCat.preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => InfinityCat.hasColimitsOfShape_of_isCocomplete hE hK) ha ?_
    refine InfinityCat.areNaturallyEquivalent_iff_vertexIso.2 ?_
    have e : ∀ p : D ⟶ E, InfinityCat.homVertexEquiv D E p = diagramVertex p := fun p => by
      apply Functor.functorHom_ext
      intro _ _
      rfl
    rwa [e, e, diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]

end FurtherTheory

namespace FurtherTheory

variable {S C : SSet.{w + 1}} [Quasicategory C] {i : S ⟶ C}
  {j : C ⟶ presheaves.{w} C}

/-- The composite of an inner anodyne map with a Yoneda embedding exhibits presheaves on the
quasicategory as the free cocompletion of the simplicial set. -/
theorem isEquivalence_restriction_of_innerAnodyne (hC : ∀ n, Small.{w} (C.obj n))
    (hi : innerAnodyneExtensions i) (hj : InfinityFoundations.IsYonedaEmbedding j)
    (E : SSet.{max (w + 1) v}) [Quasicategory E] (hE : InfinityCat.HasSmallColimits.{w} E) :
    InfinityCat.IsEquivalence
      ((InfinityCat.cocontinuousFunctors.{w}
          (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C)) E).ι ≫
        (pre (SSet.uliftFunctor.{v, w + 1}.map (i ≫ j))).app E) := by
  rw [Functor.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc]
  exact (InfinityFoundations.isEquivalence_restriction_cocontinuousFunctors hj hE).comp
    (isEquivalence_pre_of_innerAnodyne (innerAnodyneExtensions_ulift hi) E)

/-- **Presheaves on a small simplicial set are its free cocompletion.**  The composite of an
inner anodyne map `S ⟶ C`, a Yoneda embedding of `C` and the restriction of presheaves to `S`
induces an equivalence from the functors on presheaves on `S` preserving small colimits to all
functors out of `S`. -/
theorem isEquivalence_restriction_presheaves_of_innerAnodyne (hC : ∀ n, Small.{w} (C.obj n))
    (hi : innerAnodyneExtensions i) (hj : InfinityFoundations.IsYonedaEmbedding j)
    (E : SSet.{max (w + 1) v}) [Quasicategory E] (hE : InfinityCat.HasSmallColimits.{w} E) :
    InfinityCat.IsEquivalence
      ((InfinityCat.cocontinuousFunctors.{w}
          (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} S)) E).ι ≫
        (pre (SSet.uliftFunctor.{v, w + 1}.map
          (i ≫ j ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}))).app E) := by
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_pre_cocontinuousFunctors hE
    (InfinityCat.CatTransfer.isEquivalence_uliftMap.{w + 1, v}
      (isEquivalence_restrictPresheaves_of_innerAnodyne hi))
  rw [← Category.assoc, Functor.map_comp _ (i ≫ j), MonoidalClosed.pre_map, NatTrans.comp_app,
    ← Category.assoc]
  refine (congrArg InfinityCat.IsEquivalence ?_).mp
    (hRe.comp (isEquivalence_restriction_of_innerAnodyne hC hi hj E hE))
  rw [← Category.assoc, hR]

end FurtherTheory
