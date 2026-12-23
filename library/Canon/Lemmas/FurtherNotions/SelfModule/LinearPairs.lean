import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.ModuleUnit.Retraction
import Canon.Lemmas.InfinityCat.ModuleUnit.UnitActionIdentity
import Canon.Lemmas.FurtherNotions.ModuleUnit.ExteriorAction

/-!
# Bilinear functors out of an algebra and a module

A functor out of the pairs of an object of a symmetric monoidal infinity-category and an object of
a module over it, linear in each variable, is the action followed by a linear functor out of the
module: its values at the unit (Lurie, *Higher algebra*, Proposition 4.4.3.16).

## Main results

* `InfinityCat.IsSelfAction.areNaturallyEquivalentOver_comp_unitSection`
* `FurtherNotions.exists_unitSection_functorPairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M E : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V} {h : IsCommutativeModule q s r}
  {act : selfDomain q s r ⟶ M} {i : M ⟶ selfDomain q s r}

/-- The marked point, sent to the second of two and merged with the first, comes back. -/
theorem IsUnitSection.comp_keepBoth (hi : IsUnitSection i) :
    i ≫ selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth = s := by
  rw [reassoc_of% hi.1]
  refine (congrArg (s ≫ ·) ?_).trans (Category.comp_id s)
  exact congrArg nerveMap ((MarkedFin.relabel_comp MarkedFin.asSecondIndex NMarked.keepBoth some
    fun _ => by simp [MarkedFin.asSecondIndex, NMarked.keepBoth]).trans
      (MarkedFin.relabel_some some fun _ => rfl))

/-- A unit section lies over the algebra. -/
theorem IsUnitSection.comp_toAlgebra (hi : IsUnitSection i) :
    i ≫ selfDomain.toAlgebra q s r = r := by
  rw [show selfDomain.toAlgebra q s r = selfDomain.sndVar q s r ≫ r from
    (bilinearDomain.sndVar_comp_algebra (selfModule.toBase q) (selfModule.toAlgebra q) s r).symm,
    reassoc_of% hi.2.1]

/-- **A bilinear functor out of the algebra and a module** is the action followed by its values at
the unit. -/
theorem IsSelfAction.areNaturallyEquivalentOver_comp_unitSection (ha : IsSelfAction h act)
    (hi : IsUnitSection i) (hE : IsCommutativeModule q sE rE) {F : selfDomain q s r ⟶ E}
    (hs : F ≫ sE = selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth)
    (hr : F ≫ rE = selfDomain.toAlgebra q s r)
    (hF : ∀ e, IsCoCartesianEdge (selfDomain.toBase q s r) e → IsCoCartesianEdge sE (F.app _ e)) :
    AreNaturallyEquivalentOver hE.toAlgebraOver F (act ≫ i ≫ F) := by
  have := hE.isIsofibration.2.2.1
  obtain ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, rfl⟩ := id ha
  obtain ⟨η, hηb, hηs, hη₀, hη₁, hηc⟩ := hi.exists_retraction h hσ
  have hv : selfDomain.toAlgebra q s r = selfDomain.sndVar q s r ≫ r :=
    (bilinearDomain.sndVar_comp_algebra (selfModule.toBase q) (selfModule.toAlgebra q) s r).symm
  have key := hE.areNaturallyEquivalentOver_ends (H := η ≫ F) (H' := ζ ≫ i ≫ F)
    (fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hF _ (hηc k))
    (fun k => by
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      exact hF _ (hi.isCoCartesianEdge_map h _ (hζc k)))
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, hs, hi.comp_keepBoth, hζs,
        reassoc_of% hηb]
      exact congrArg (selfDomain.toBase q s r ▷ Δ[1] ≫ ·) NMarked.promotedToFirst_keepBoth)
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, hr, hi.comp_toAlgebra, hζr, hv,
        reassoc_of% hηs])
    (by
      rw [reassoc_of% hη₀, reassoc_of% hζ₀]
      exact areNaturallyEquivalentOver_of_transformation (fst _ _ ≫ _) (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _) (Category.assoc _ _ _) fun k =>
          isInvertibleEdge_of_edge_eq (f := Edge.id _) (component_fst_comp _ k).symm
            (isInvertibleEdge_id _))
  rwa [reassoc_of% hη₁] at key

end InfinityCat

open InfinityCat

namespace FurtherNotions

variable {V T : SSet.{u}} {q : V ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}} {f : V ⟶ T}

/-- **Bilinear functors out of `V` and a module** `T` are linear functors out of `T`: a bilinear
functor `F` goes to its values at the unit, from which the exterior product gives it back. -/
theorem exists_unitSection_functorPairs {i : V ⟶ V} (hi : i = 𝟙 V) {i' : T ⟶ T} (hi' : i' = 𝟙 T)
    (hV : IsSymmetricMonoidal q) (hT : IsSymmetricMonoidal qT) (hf : IsSymMonFunctor q qT f)
    {P : functorPairs q qT i f ⟶ functorModule qT f}
    (hP : IsExternalTensorProduct q qT qT i f f f i' P) :
    ∃ I : functorModule qT f ⟶ functorPairs q qT i f, I ≫ bilinearDomain.sndVar _ _ _ _ = 𝟙 _ ∧
      ∀ {E : SSet.{u}} {s : E ⟶ NMarked.{u} Unit} {r : E ⟶ V} (hE : IsCommutativeModule q s r),
        (∀ F : functorPairs q qT i f ⟶ E,
          F ≫ s = bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth →
          F ≫ r = bilinearDomain.toAlgebra _ _ _ _ →
          (∀ e, IsCoCartesianEdge (bilinearDomain.toBase _ _ _ _) e →
            IsCoCartesianEdge s (F.app _ e)) →
          (I ≫ F) ≫ s = functorModule.toBase qT f ∧ (I ≫ F) ≫ r = functorModule.toAlgebra qT f ∧
            (∀ e, IsCoCartesianEdge (functorModule.toBase qT f) e →
              IsCoCartesianEdge s ((I ≫ F).app _ e)) ∧
            AreNaturallyEquivalentOver hE.toAlgebraOver F (P ≫ I ≫ F)) ∧
        ∀ G : functorModule qT f ⟶ E, G ≫ s = functorModule.toBase qT f →
          G ≫ r = functorModule.toAlgebra qT f →
            AreNaturallyEquivalentOver hE.toAlgebraOver (I ≫ P ≫ G) G := by
  subst hi hi'
  let e : functorModule q (𝟙 V) ≅ selfModule q := asIso (pullback.fst _ _)
  have hs : e.hom ≫ selfModule.toBase q = functorModule.toBase q (𝟙 V) := rfl
  have hr : e.hom ≫ selfModule.toAlgebra q = functorModule.toAlgebra q (𝟙 V) :=
    pullback.condition.trans (Category.comp_id _)
  have hs' : e.inv ≫ functorModule.toBase q (𝟙 V) = selfModule.toBase q := by
    rw [← hs, e.inv_hom_id_assoc]
  have hr' : e.inv ≫ functorModule.toAlgebra q (𝟙 V) = selfModule.toAlgebra q := by
    rw [← hr, e.inv_hom_id_assoc]
  let s₀ := functorModule.toBase qT f
  let r₀ := functorModule.toAlgebra qT f
  let j := bilinearDomain.mapFst s₀ r₀ e.inv hs' hr'
  let j' := bilinearDomain.mapFst s₀ r₀ e.hom hs hr
  have hj : j' ≫ j = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp [j, j']
  have hj' : j ≫ j' = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp [j, j']
  have hM := isCommutativeModule_functorModule hV hT hf
  have ha : IsSelfAction hM (j ≫ P) := by
    refine isSelfAction_of_isExternalTensorProduct hV hT hf hP (j := j) ?_ ?_ ?_
    · rw [bilinearDomain.mapFst_fstVar_assoc]
      exact (congrArg (_ ≫ ·) e.inv_hom_id).trans (Category.comp_id _)
    · exact bilinearDomain.mapFst_sndVar ..
    · exact bilinearDomain.mapFst_toBase ..
  obtain ⟨u, hu⟩ := IsUnitSection.exists_unitSection hM
  have hb : j ≫ bilinearDomain.toBase _ _ _ _ = selfDomain.toBase q s₀ r₀ :=
    bilinearDomain.mapFst_toBase ..
  have hv : j ≫ bilinearDomain.toAlgebra _ _ _ _ = selfDomain.toAlgebra q s₀ r₀ := by
    simp only [← bilinearDomain.sndVar_comp_algebra, selfDomain.toAlgebra]
    exact congrArg (· ≫ r₀) (bilinearDomain.mapFst_sndVar ..)
  have : IsIso j' := ⟨j, hj, hj'⟩
  have sq : IsPullback j' (bilinearDomain.toBase _ _ _ _) (selfDomain.toBase q s₀ r₀) (𝟙 _) :=
    .of_horiz_isIso ⟨(bilinearDomain.mapFst_toBase ..).trans (Category.comp_id _).symm⟩
  refine ⟨u ≫ j, ?_, fun {E s r} hE => ⟨fun F hFs hFr hFc => ?_, fun G hGs hGr => ?_⟩⟩
  · rw [Category.assoc, bilinearDomain.mapFst_sndVar]
    exact hu.2.1
  · have hjs : (j ≫ F) ≫ s = selfDomain.toBase q s₀ r₀ ≫ NMarked.relabel NMarked.keepBoth := by
      rw [Category.assoc, hFs, reassoc_of% hb]
    have hjr : (j ≫ F) ≫ r = selfDomain.toAlgebra q s₀ r₀ := by
      rw [Category.assoc, hFr, hv]
    have hjc : ∀ e, IsCoCartesianEdge (selfDomain.toBase q s₀ r₀) e →
        IsCoCartesianEdge s ((j ≫ F).app _ e) := fun e he => hFc _ <| .of_isPullback sq <|
      (congrArg (fun φ : selfDomain q s₀ r₀ ⟶ selfDomain q s₀ r₀ =>
        IsCoCartesianEdge (selfDomain.toBase q s₀ r₀) (φ.app _ e)) hj').mpr he
    have hF : (u ≫ j) ≫ F = u ≫ j ≫ F := Category.assoc _ _ _
    refine ⟨?_, ?_, fun e he => ?_, ?_⟩
    · rw [hF, Category.assoc, hjs, hu.comp_keepBoth]
    · rw [hF, Category.assoc, hjr, hu.comp_toAlgebra]
    · rw [hF]
      exact hjc _ (hu.isCoCartesianEdge_map hM e he)
    · have := CatTransfer.areNaturallyEquivalentOver_comp_left j'
        (ha.areNaturallyEquivalentOver_comp_unitSection hu hE hjs hjr hjc)
      rwa [reassoc_of% hj, Category.assoc, reassoc_of% hj, ← hF] at this
  · have := hE.isIsofibration.2.2.1
    have hG : G ≫ hE.toAlgebraOver = hM.toAlgebraOver := pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hGr])
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hGs])
    simpa using (ha.areNaturallyEquivalentOver_comp hu).comp_of_comm (q := hE.toAlgebraOver) G
      (𝟙 _) (hG.trans (Category.comp_id _).symm)

end FurtherNotions
