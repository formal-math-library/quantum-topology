import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.RestrictedTransform
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.AdjunctionComposite

/-!
# Composition and restriction of linear adjunctions

Adjunctions among linear functors compose, and an adjunction that is linear over a monoidal
infinity-category is linear over every monoidal infinity-category that acts through it.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_comp_isLinearAdjunction`
* `FurtherTheorems.PerfectTransforms.exists_restrict_isLinearAdjunction`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace FurtherTheorems.PerfectTransforms

open InfinityCat InfinityCat.leftModuleOfFunctor

/-- **Linear adjunctions compose.** -/
theorem exists_comp_isLinearAdjunction {A : SSet.{u}} [Quasicategory A] {p : A ⟶ NDelta.{u} 1}
    {C D E : SSet.QCat.{u}} {r : C.obj ⟶ A} {r' : D.obj ⟶ A} {r'' : E.obj ⟶ A} [InnerFibration r]
    [InnerFibration r''] {F : C ⟶ D} {G : D ⟶ C} {F' : D ⟶ E} {G' : E ⟶ D}
    {adj : InfinityCat.Adjunction F G} {adj' : InfinityCat.Adjunction F' G'}
    (h : IsLinearAdjunction p r r' adj) (h' : IsLinearAdjunction p r' r'' adj') :
    ∃ a : InfinityCat.Adjunction (F ≫ F') (G' ≫ G), IsLinearAdjunction p r r'' a := by
  obtain ⟨hF, hG, hη, hε, hσ, hτ⟩ := h
  obtain ⟨hF', hG', hη', hε', hσ', hτ'⟩ := h'
  obtain ⟨a, -, -, ha⟩ := exists_comp_isOver (adj := adj) (adj' := adj')
    ⟨hF.1, hG.1, hη, hε, hσ, hτ⟩ ⟨hF'.1, hG'.1, hη', hε', hσ', hτ'⟩
  exact ⟨a, ⟨(Category.assoc _ _ _).trans (by rw [hF'.1, hF.1]),
      fun e he => hF'.2 _ (hF.2 e he)⟩,
    ⟨(Category.assoc _ _ _).trans (by rw [hG.1, hG'.1]), fun e he => hG.2 _ (hG'.2 e he)⟩, ha⟩

variable {A B C D : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qD : D ⟶ NDelta.{u} 1} {a : A ⟶ B} {f : B ⟶ C} {f' : A ⟶ C}
  {h : B ⟶ D} {h' : A ⟶ D}

/-- The tensored infinity-category of a composite of monoidal functors is a pullback. -/
theorem exists_isPullback_module (hf' : a ≫ f = f') :
    ∃ t : leftModuleOfFunctor qC f' ⟶ leftModuleOfFunctor qC f,
      IsPullback t (toAlgebra qC f') (toAlgebra qC f) a ∧ t ≫ arrow qC f = arrow qC f' := by
  subst hf'
  let t : leftModuleOfFunctor qC (a ≫ f) ⟶ leftModuleOfFunctor qC f :=
    pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have ht : t ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  refine ⟨t, IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := f)
    (v₁₃ := selfTensored.toOperad qC) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback _ _).flip, ?_⟩
  · rw [ht]
    exact (IsPullback.of_hasPullback _ _).flip
  · rw [arrow, arrow, reassoc_of% ht]

/-- **Restriction of linear adjunctions** along a monoidal functor of the acting monoidal
infinity-categories. -/
theorem exists_restrict_isLinearAdjunction (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hqC : IsDeltaMonoidal 1 qC) (hqD : IsDeltaMonoidal 1 qD) (ha : IsMonoidalFunctor p q a)
    (hf : IsMonoidalFunctor q qC f) (hh : IsMonoidalFunctor q qD h) (hf' : a ≫ f = f')
    (hh' : a ≫ h = h') {t : leftModuleOfFunctor qC f' ⟶ leftModuleOfFunctor qC f}
    (ht : IsPullback t (toAlgebra qC f') (toAlgebra qC f) a)
    (hta : t ≫ arrow qC f = arrow qC f')
    {s : leftModuleOfFunctor qD h' ⟶ leftModuleOfFunctor qD h}
    (hs : IsPullback s (toAlgebra qD h') (toAlgebra qD h) a)
    (hsa : s ≫ arrow qD h = arrow qD h')
    [hM : Quasicategory (leftModuleOfFunctor qC f)] [hN : Quasicategory (leftModuleOfFunctor qD h)]
    [hM' : Quasicategory (leftModuleOfFunctor qC f')]
    [hN' : Quasicategory (leftModuleOfFunctor qD h')]
    {F : (⟨_, hM⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN⟩} {G : (⟨_, hN⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM⟩}
    {adj : InfinityCat.Adjunction F G}
    (hadj : IsLinearAdjunction q (toAlgebra qC f) (toAlgebra qD h) adj) :
    ∃ (F' : (⟨_, hM'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN'⟩) (G' : (⟨_, hN'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM'⟩)
      (adj' : InfinityCat.Adjunction F' G'),
      IsLinearAdjunction p (toAlgebra qC f') (toAlgebra qD h') adj' ∧ F'.hom ≫ s = t ≫ F.hom ∧
        G'.hom ≫ t = s ≫ G.hom := by
  obtain ⟨hF, hG, hη, hε, hσ, hτ⟩ := hadj
  obtain ⟨F', G', adj', ⟨e₁, e₂, e₃⟩, hFs, hGt, -⟩ :=
    Adjunction.IsOver.exists_of_isPullback (C' := ⟨_, hM'⟩) (D' := ⟨_, hN'⟩)
      (adj := adj) ⟨hF.1, hG.1, hη, hε, hσ, hτ⟩ ht hs
  have hf₁ : IsMonoidalFunctor p qC f' := by
    subst hf'
    exact ⟨ha.comp_proj hf, fun e he => hf.2 _ (ha.2 e he)⟩
  have hh₁ : IsMonoidalFunctor p qD h' := by
    subst hh'
    exact ⟨ha.comp_proj hh, fun e he => hh.2 _ (ha.2 e he)⟩
  have hta' : t ≫ arrow qC f = arrow qC f' ≫ (ihom (Δ[1] : SSet.{u})).map (𝟙 C) := by
    rw [hta, CategoryTheory.Functor.map_id, Category.comp_id]
  have hsa' : s ≫ arrow qD h = arrow qD h' ≫ (ihom (Δ[1] : SSet.{u})).map (𝟙 D) := by
    rw [hsa, CategoryTheory.Functor.map_id, Category.comp_id]
  have hts : t ≫ source qC f = source qC f' :=
    (IntegralKernel.source_of_arrow hta').trans (Category.comp_id _)
  have hss : s ≫ source qD h = source qD h' :=
    (IntegralKernel.source_of_arrow hsa').trans (Category.comp_id _)
  refine ⟨F', G', adj', ⟨?_, ?_, e₃⟩, hFs, hGt⟩
  · refine IntegralKernel.isLinearFunctor_of_source (S := t) (a := a) (u' := 𝟙 C) (Φ := F.hom)
      hq hp hqC hqC hqD hf hf₁ hh ha (IsMonoidalFunctor.id _) hh₁ ht.w hta' hF ?_ e₁
    rw [← hss, reassoc_of% hFs]
  · refine IntegralKernel.isLinearFunctor_of_source (S := s) (a := a) (u' := 𝟙 D) (Φ := G.hom)
      hq hp hqD hqD hqC hh hh₁ hf ha (IsMonoidalFunctor.id _) hf₁ hs.w hsa' hG ?_ e₂
    rw [← hts, reassoc_of% hGt]

end FurtherTheorems.PerfectTransforms
