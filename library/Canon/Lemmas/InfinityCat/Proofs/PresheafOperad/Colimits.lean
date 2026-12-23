import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.NextUniverseColimits
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Underlying
import Canon.Lemmas.InfinityCat.PrLTensor.PresheafFunctor
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Universal
import Canon.Lemmas.InfinityCat.UniversalArrowColimits
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart

/-!
# Presheaves keep colimits

The map from a small infinity-category to its presheaves is a universal arrow to the presentable
infinity-categories.  So presheaves are a left adjoint as far as it exists, and they carry small
colimits of small infinity-categories to colimits of presentable infinity-categories.

## Main results

* `InfinityCat.PresheafFunctor.exists_universal_homotopy`
* `InfinityCat.PresheafFunctor.preservesColimitsOfShape`
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite
  CartesianMonoidalCategory

namespace InfinityCat

/-- The morphism of families with one member given by a functor. -/
theorem CatFamily.underlying_single_map {C D : CatObj.{u}} (f : C ⟶ D) :
    (CoherentNerve.underlying CatFamily.single).map f =
      CatFamily.homOfMembers (X := fun _ : Fin 1 => C) (Y := fun _ => D) fun _ => f := by
  refine (CoherentNerve.underlying_map _ _).trans ?_
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  exact Eq.trans (CatFamily.mapObj_ext rfl fun j c g x => rfl)
    ((SSet.unitHomEquiv (CatFamily.mapObj _ _)).apply_symm_apply _).symm

variable {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
  {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}}

/-- The underlying infinity-category of a model is that of presentable infinity-categories. -/
theorem exists_isEquivalence_toPrL (hq : IsCoCartesianFibration q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) :
    ∃ E : SSet.uliftFunctor.{w + 2}.obj (underlying q : SSet.{w + 1}) ⟶ PrL.{w, w + 1},
      IsEquivalence E ∧ E ≫ PrL.inclusion ≫ CatInftyTimes.single =
        SSet.uliftFunctor.{w + 2}.map (underlying q).ι ≫ φ ≫ PrLTensor.inclusion := by
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor hq hφ h
  have := hs.isCoCartesianFibration.1
  have := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{w}.isCoCartesianFibration.1
  let p : SSet.uliftFunctor.{w + 2}.obj V ⟶ NFin.{w + 2} :=
    SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift
  let i : SSet.uliftFunctor.{w + 2}.obj (underlying q : SSet.{w + 1}) ≅
      (fibre p (NFin.pt 1) : SSet.{w + 2}) :=
    fibreUliftIso.{w + 2} q NFin.uliftIso.{w + 2, w + 1} (NFin.pt 1)
  have hi : i.hom ≫ (fibre p (NFin.pt 1)).ι = SSet.uliftFunctor.{w + 2}.map (underlying q).ι := rfl
  let f := fibreMap φ hE.1 (NFin.pt 1)
  have hf : IsEquivalence f := hE.isEquivalence_fibreMap (NFin.pt 1)
  obtain ⟨s, hs⟩ := PrLTensor.exists_iso_underlying.{w, w + 1}
  obtain ⟨e, he⟩ := exists_iso_prL.{w, w + 1}
  refine ⟨i.hom ≫ f ≫ s.hom ≫ e.inv, ?_, ?_⟩
  · have := hf.1
    have := hf.2.1
    have := quasicategory_of_iso i.symm
    exact (isEquivalence_of_isIso i.hom).comp (hf.comp (isEquivalence_of_isIso (s.hom ≫ e.inv)))
  · have key : f ≫ s.hom ≫ e.inv ≫ PrL.inclusion ≫ CatInftyTimes.single =
        (fibre p (NFin.pt 1)).ι ≫ φ ≫ PrLTensor.inclusion := by
      rw [← he, Category.assoc e.hom, Iso.inv_hom_id_assoc, hs]
      exact Subcomplex.lift_ι_assoc _ _ _
    rw [← hi, Category.assoc, Category.assoc, Category.assoc, Category.assoc, key]

/-- The Yoneda arrow of a small infinity-category, as an edge between infinity-categories. -/
theorem PresheafFunctor.exists_single_eq (P : PresheafFunctor q φ) (C : CatObj.{w})
    {e : CatInfty.{w + 1} _⦋1⦌} (he : CatInftyTimes.single.app _ e =
      SSet.yonedaEquiv (lift (SSet.const (ULift.up (CoherentNerve.vertexOf
        (CatFamily.singleObj C)))) (𝟙 Δ[1]) ≫ P.yoneda)) :
    ∃ (Y : CatObj.{w + 1}) (j : (CatObj.uliftObj.{w + 1} C).carrier ⟶ Y.carrier),
      e = (CoherentNerve.nerveEdge (C := CatObj.{w + 1}) (X := CatObj.uliftObj.{w + 1} C) j).edge ∧
        Supplements.IsFreeCocompletion.{w} j := by
  obtain ⟨Y, j, hj, hf⟩ := P.isFreeCocompletion (CatFamily.singleObj C)
  obtain ⟨Y, rfl⟩ : ∃ Y₀, Y = fun _ => Y₀ :=
    ⟨Y (0 : Fin 1), funext fun i => congrArg Y (Subsingleton.elim (α := Fin 1) _ _)⟩
  obtain ⟨j, rfl⟩ : ∃ j₀ : (CatObj.uliftObj.{w + 1} C).carrier ⟶ Y.carrier, j = fun _ => j₀ :=
    ⟨j (0 : Fin 1), funext fun i => by
      obtain rfl : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) _ _
      rfl⟩
  refine ⟨Y, j, CatInftyTimes.single_app_injective _ (he.trans (hj.trans ?_)), hf (0 : Fin 1)⟩
  exact ((CoherentNerve.nerveEdge_map CatFamily.single _).trans (congrArg (fun f =>
    (CoherentNerve.nerveEdge f).edge) (CatFamily.underlying_single_map
      (C := CatObj.uliftObj.{w + 1} C) j))).symm

/-- **The Yoneda arrows of small infinity-categories are universal** to the presentable ones. -/
theorem PresheafFunctor.exists_universal_homotopy (P : PresheafFunctor q φ)
    (hq : IsCoCartesianFibration q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift)
    {F : CatInfty.{w} ⟶ (underlying q : SSet.{w + 1})}
    (hF : F ≫ (underlying q).ι = CatInftyTimes.single ≫ P.functor) :
    ∃ (G : SSet.uliftFunctor.{w + 2}.obj (underlying q : SSet.{w + 1}) ⟶ CatInfty.{w + 1})
      (u : SSet.uliftFunctor.{w + 2}.obj CatInfty.{w} ⊗ Δ[1] ⟶ CatInfty.{w + 1})
      (h₀ : ι₀ ≫ u = CatInfty.raise) (h₁ : ι₁ ≫ u = SSet.uliftFunctor.{w + 2}.map F ≫ G),
      ∀ x, IsUniversalArrow G (MapEdge.component u h₀ h₁ x) := by
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_toPrL hq hφ h
  let v := SSet.uliftFunctor.{w + 2}.map CatInftyTimes.single ▷ Δ[1] ≫ P.yoneda
  have hv : Subcomplex.range v ≤ underlying CatInftyTimes.proj := by
    have hs : CatInftyTimes.single.{w} ≫ CatInftyTimes.proj = SSet.const (NFin.pt 1) := by
      rw [← Subcomplex.lift_ι _ CatInftyTimes.range_single_le, Category.assoc, fibre_ι_comp,
        SSet.comp_const]
    refine range_le_fibre _ _ _ ?_
    rw [Category.assoc, P.yoneda_proj, whiskerRight_fst_assoc, ← Functor.map_comp_assoc, hs]
    rfl
  obtain ⟨t, ht⟩ := CatInftyTimes.exists_iso_underlying.{w + 1}
  let u := Subcomplex.lift v hv ≫ t.inv
  have hu : u ≫ CatInftyTimes.single = v := by
    rw [← ht, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
  have : ∀ d, Mono (CatInftyTimes.single.{w + 1}.app d) := fun d =>
    (mono_iff_injective _).2 (CatInftyTimes.single_app_injective d)
  have : Mono CatInftyTimes.single.{w + 1} := NatTrans.mono_of_mono_app _
  have h₀ : ι₀ ≫ u = CatInfty.raise := by
    rw [← cancel_mono CatInftyTimes.single, Category.assoc, hu,
      ← CatInftyTimes.map_single_comp_raise, ← P.ι₀_yoneda]
    rfl
  have h₁ : ι₁ ≫ u = SSet.uliftFunctor.{w + 2}.map F ≫ E ≫ PrL.inclusion := by
    rw [← cancel_mono CatInftyTimes.single, Category.assoc, hu, Category.assoc, Category.assoc, hE',
      ← Functor.map_comp_assoc, hF, Functor.map_comp_assoc, ← P.ι₁_yoneda]
    rfl
  refine ⟨E ≫ PrL.inclusion, u, h₀, h₁, fun ⟨x⟩ => ?_⟩
  obtain ⟨C, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  let e := MapEdge.component u h₀ h₁ ⟨CoherentNerve.vertexOf C⟩
  have hs : CatInftyTimes.single.app _ (CoherentNerve.vertexOf C) =
      CoherentNerve.vertexOf (CatFamily.singleObj C) := CoherentNerve.eq_vertexOf_obj _
  have hc : SSet.const (X := Δ[1]) (Y := SSet.uliftFunctor.{w + 2}.obj CatInfty.{w})
      (ULift.up (CoherentNerve.vertexOf C)) ≫ SSet.uliftFunctor.{w + 2}.map CatInftyTimes.single =
        SSet.const (ULift.up (CoherentNerve.vertexOf (CatFamily.singleObj C))) :=
    (SSet.const_comp _ _).trans (congrArg (fun z : CatInftyTimes.{w} _⦋0⦌ => SSet.const (X := Δ[1])
      (Y := SSet.uliftFunctor.{w + 2}.obj CatInftyTimes.{w}) (ULift.up z)) hs)
  obtain ⟨Y, j, hj, hf⟩ := P.exists_single_eq C (e := e.edge) (by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hu, lift_whiskerRight_assoc]
    exact congrArg (fun z => SSet.yonedaEquiv (lift z (𝟙 Δ[1]) ≫ P.yoneda)) hc)
  obtain ⟨D, hD⟩ := CoherentNerve.exists_eq_vertexOf (E.app _ ⟨F.app _ (CoherentNerve.vertexOf C)⟩)
  obtain rfl : Y = PresentableObj.forget.obj D := by
    have ht := (congrArg (CatInfty.{w + 1}.δ 0) hj).symm.trans e.tgt_eq
    have ht' := (CoherentNerve.nerveEdge (C := CatObj.{w + 1}) (X := CatObj.uliftObj.{w + 1} C)
      j).tgt_eq.symm.trans (ht.trans (congrArg (PrL.inclusion.app _) hD))
    exact congrArg (fun z : CatInfty.{w + 1} _⦋0⦌ => EnrichedFunctor.obj z ⟨⟨0⟩⟩) ht'
  obtain ⟨η, hη, hU⟩ := exists_isUniversalArrow_of_isFreeCocompletion
    (C := CatObj.uliftObj.{w + 1} C) j hf
  have := hE.1
  have := hE.2.1
  have : Quasicategory CatInfty.{w + 1} := Straightening.quasicategory_catInfty
  have he : η.edge = e.edge := hη.trans hj.symm
  exact IsUniversalArrow.comp_fullyFaithful hE.isFullyFaithful_mapSpace
    (hU.of_endpoints_eq (η.src_eq.symm.trans ((congrArg _ he).trans e.src_eq)) hD.symm
      (Edge.mk e.edge e.src_eq e.tgt_eq) he.symm)

/-- **Presheaves keep the colimits** of small infinity-categories over small shapes. -/
theorem PresheafFunctor.preservesColimitsOfShape (P : PresheafFunctor q φ)
    (hq : IsCoCartesianFibration q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift)
    {K : SSet.{w + 1}} (hK : ∀ d, Small.{w} (K.obj d)) :
    PreservesColimitsOfShape K (fibreMap P.functor P.functor_proj (NFin.pt 1)) := by
  intro c x hc
  obtain ⟨s, hs⟩ := CatInftyTimes.exists_iso_underlying.{w}
  let f : (underlying CatInftyTimes.proj.{w} : SSet.{w + 1}) ⟶ (underlying q : SSet.{w + 1}) :=
    fibreMap P.functor P.functor_proj (NFin.pt 1)
  have hF : (s.hom ≫ f) ≫ (underlying q).ι = CatInftyTimes.single ≫ P.functor := by
    rw [← hs, Category.assoc, Category.assoc]
    exact congrArg (s.hom ≫ ·) (Subcomplex.lift_ι _ _)
  obtain ⟨G, u, h₀, h₁, hu⟩ := P.exists_universal_homotopy hq hφ h hF
  have : Quasicategory CatInfty.{w + 1} := Straightening.quasicategory_catInfty
  have := hq.1
  have hc' := hc.comp_iso s.symm
  have key : IsColimitCocone ((c ≫ s.inv) ≫ s.hom ≫ f) ((s.hom ≫ f).app _ (s.inv.app _ x)) := by
    rw [← isColimitCocone_ulift_iff.{w + 2}, uliftCylinder_comp]
    exact IsColimitCocone.of_isUniversalArrow h₀ h₁ (fun y => ⟨_, rfl, hu y⟩)
      ((ι₁_uliftCylinder _).trans (congrArg _ hc'.1)) (CatInfty.isColimitCocone_raise hK hc')
  rw [Category.assoc, Iso.inv_hom_id_assoc] at key
  exact (congrArg (fun t => IsColimitCocone (c ≫ f) (f.app _ (t.app _ x))) s.inv_hom_id).mp key

end InfinityCat
