import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.Lemmas.HigherCat.Proofs.RowColimits
import Canon.Lemmas.InfinityCat.MeetsFibres
import Canon.Lemmas.InfinityCat.PrLTensor.Members
import Canon.Lemmas.InfinityCat.UliftTensorColimits
import Canon.Lemmas.Links2.Proofs.Quasicategory.Sifted
import Canon.Lemmas.FurtherNotions.Proofs.LinearPresentable.Centre

/-!
# A small model of the operad of presentable infinity-categories

A presentable infinity-category is a full part of presheaves on a small simplicial set, up to
equivalence, so one universe up there are few of them.  Hence there is a small family `o` that
contains each of them up to equivalence, and the operad of its members is a symmetric monoidal
infinity-category one universe below the operad of all presentable infinity-categories.

## Main results

* `InfinityCat.exists_presentable_representatives`: presentable infinity-categories are few.
* `InfinityCat.exists_prLTensor_model`: a model of the operad one universe below.
* `InfinityCat.hasGoodRelativeTensorProducts_of_prLTensor`: such a model has good relative tensor
  products.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

/-- The full part of an isomorphic simplicial set on the corresponding vertices. -/
theorem exists_isIso_fullSubcomplex {X Y : SSet.{w}} (e : X ≅ Y) (Q : Set (Y _⦋0⦌)) :
    ∃ f : (fullSubcomplex X (e.hom.app _ ⁻¹' Q) : SSet.{w}) ⟶ (fullSubcomplex Y Q : SSet.{w}),
      IsIso f := by
  let A := fullSubcomplex X (e.hom.app (op ⦋0⦌) ⁻¹' Q)
  let B := fullSubcomplex Y Q
  let f : (A : SSet.{w}) ⟶ (B : SSet.{w}) := Subcomplex.lift (A.ι ≫ e.hom)
    (range_le_fullSubcomplex _ fun v =>
      (vertex_mem_fullSubcomplex_iff (P := e.hom.app (op ⦋0⦌) ⁻¹' Q) v.1).1 v.2)
  let g : (B : SSet.{w}) ⟶ (A : SSet.{w}) := Subcomplex.lift (B.ι ≫ e.inv)
    (range_le_fullSubcomplex _ fun v => by
      have h : e.hom.app _ (e.inv.app _ v.1) = v.1 :=
        congrArg (fun φ : Y ⟶ Y => φ.app _ v.1) e.inv_hom_id
      exact (congrArg (· ∈ Q) h).mpr ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  refine ⟨f, g, ?_, ?_⟩
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono B.ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **The presentable infinity-categories are few up to equivalence.** -/
theorem exists_presentable_representatives : ∃ (J : Type (w + 1))
    (o : J → PresentableObj.{w, w + 1}), Function.Injective o ∧
      ∀ X : PresentableObj.{w, w + 1}, ∃ j, ∃ f : (o j).carrier ⟶ X.carrier, IsEquivalence f := by
  let P : SSet.{w} → SSet.{w + 1} := fun D => presheaves.{w} (uliftFunctor.{w + 1}.obj D)
  let I : Type (w + 1) := Σ D : SSet.{w}, Set ((P D) _⦋0⦌)
  let F : I → SSet.{w + 1} := fun i => (fullSubcomplex (P i.1) i.2 : SSet.{w + 1})
  let J : Type (w + 1) := {i : I // ∃ _ : (F i).Quasicategory, IsPresentable.{w} (F i)}
  let S := Set.range fun j : J => (⟨F j.1, j.2⟩ : PresentableObj.{w, w + 1})
  have : Small.{w + 1} S := small_range _
  refine ⟨Shrink.{w + 1} S, fun j => ((equivShrink S).symm j).1,
    Subtype.val_injective.comp (equivShrink S).symm.injective, fun X => ?_⟩
  obtain ⟨-, -, D, -, hD, Q, -, -, -, E, hE⟩ := X.isPresentable.exists_isEquivalence_indCategory
  obtain ⟨K, -, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w, w + 1, w} D
  let p : P K ≅ presheaves.{w} D := ((MonoidalClosed.internalHom.mapIso
    (opFunctor.mapIso e).op).app kanComplexNerve.{w}).symm
  obtain ⟨f, _⟩ := exists_isIso_fullSubcomplex p Q
  have := hE.1
  have := quasicategory_of_iso (asIso f).symm
  have hf : IsEquivalence (f ≫ E) := (isEquivalence_of_isIso f).comp hE
  have hK := (IsEquivalence.isPresentable_iff hf).2 X.isPresentable
  let i : J := ⟨⟨K, _⟩, hf.1, hK⟩
  obtain ⟨j, hj⟩ : ∃ j, ((equivShrink S).symm j).1 = ⟨F i, i.2⟩ :=
    ⟨equivShrink S ⟨_, i, rfl⟩, congrArg Subtype.val ((equivShrink S).symm_apply_apply _)⟩
  exact ⟨j, (congrArg (fun Y : PresentableObj.{w, w + 1} =>
    ∃ g : Y.carrier ⟶ X.carrier, IsEquivalence g) hj).mpr ⟨f ≫ E, hf⟩⟩

/-- Families of equivalent presentable infinity-categories are equivalent over the identity. -/
theorem PrLTensor.exists_isCoCartesianEdge_of_isEquivalence {n : ℕ}
    {C D : Fin n → PresentableObj.{w, u}} {f : ∀ j, (C j).carrier ⟶ (D j).carrier}
    (hf : ∀ j, IsEquivalence (f j)) :
    ∃ e : PrLTensor.{w, u} _⦋1⦌, PrLTensor.{w, u}.δ 1 e = object C ∧
      PrLTensor.{w, u}.δ 0 e = object D ∧ IsCoCartesianEdge proj e ∧
      proj.app _ e = NFin.{u + 1}.σ 0 (NFin.pt n) := by
  let g (j : Fin n) : piSSet (fun i : {i : Fin n // some i = some j} => (C i.1).carrier) ⟶
      (D j).carrier :=
    piSSetProj (X := fun i : {i : Fin n // some i = some j} => (C i.1).carrier) ⟨j, rfl⟩ ≫ f j
  have hs (j : Fin n) (i : {i : Fin n // some i = some j}) : i = ⟨j, rfl⟩ :=
    Subtype.ext (Option.some.inj i.2)
  have hg (j : Fin n) : PreservesColimitsSeparately.{w} (g j) := fun i x => by
    obtain rfl := hs j i
    rw [← Category.assoc, piSSetInsert_proj_self, Category.id_comp]
    exact (hf j).preservesSmallColimits
  let h := familyHom C D some g hg
  have hu : PresentableFamily.IsUniversalHom h := fun k => by
    let σ : Unit → {i : Fin n // some i = some k} := fun _ => ⟨k, rfl⟩
    have hσ : Function.Bijective σ := ⟨fun _ _ _ => rfl, fun b => ⟨(), (hs k b).symm⟩⟩
    refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
      ((isUniversalMultilinear_reindex.{w}
        (X := fun i : {i : Fin n // some i = some k} => (C i.1).carrier) hσ).comp
        (isUniversalMultilinear_of_isEquivalence.{w} (hf k)))
    refine piSSet_hom_ext fun _ => ?_
    exact (show _ = g k from rfl).trans (CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily ⟨n, C⟩) (Y := PresentableFamily.toCatFamily ⟨n, D⟩)
      some g k).symm
  refine ⟨(CoherentNerve.ofNerve _).app _ (ComposableArrows.mk₁ h), δ_one_edge_ofNerve h,
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve _) (0 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)), isCoCartesianEdge_of_isUniversalHom h hu, ?_⟩
  exact (proj_app_edge_ofNerve h).trans (ComposableArrows.ext₁ rfl rfl rfl)

/-- Compatibility with colimits passes along equivalences over pointed finite sets. -/
theorem IsCompatibleWithColimitsOfShape.of_isEquivalenceOver {K X Y : SSet.{u}} {p : X ⟶ NFin.{u}}
    {q : Y ⟶ NFin.{u}} (h : IsCompatibleWithColimitsOfShape K (𝟙 _) q) (hp : IsSymmetricMonoidal p)
    (hq : IsSymmetricMonoidal q) {e : X ⟶ Y} (he : IsEquivalenceOver p q e) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) p := by
  obtain ⟨he₀, hec, -⟩ := CatTransfer.exists_inverse_preserving hp.isCoCartesianFibration
    hq.isCoCartesianFibration he
  have := hp.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  have hφ (m : ℕ) := he.isEquivalence_fibreMap (NFin.pt m)
  refine isCompatibleWithColimitsOfShape_of_fibres_detect (ι := PUnit.{1}) (D := fun _ => Y)
    (q := fun _ => q) hp (fun _ => hq) (fun _ m => fibreMap e he₀ (NFin.pt m))
    (fun _ m f _ ha _ hb => (IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap
      hq.isCoCartesianFibration e he₀ hec ha hb).symm)
    ((h.1 _ rfl).of_isEquivalence (hφ 1)) (fun _ => h) fun c x hx => ?_
  rw [← (hφ 1).isColimitCocone_comp_iff hx]
  exact ⟨fun hh _ => hh, fun hh => hh PUnit.unit⟩

/-! ### Models one universe below -/

section Model

open FurtherNotions.LinearPresentable (isSymmetricMonoidal_prLTensor)

variable {V : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
  {e : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}}

/-- The lift of a coCartesian fibration over pointed finite sets, if it is equivalent to the operad
of presentable infinity-categories, is a symmetric monoidal infinity-category, and the equivalence
is one over pointed finite sets. -/
theorem isSymmetricMonoidal_ulift_of_prLTensor (hq : IsCoCartesianFibration q)
    (he : IsEquivalence e)
    (h : e ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) :
    IsSymmetricMonoidal (SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) ∧
      IsEquivalenceOver (SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) PrLTensor.proj e := by
  have hr := isSymmetricMonoidal_prLTensor.{w}
  have hq' : IsCoCartesianFibration (SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) :=
    (isCoCartesianFibration_ulift_comp_iff (j := NFin.uliftIso.{w + 2, w + 1})).2 hq
  have : Quasicategory NFin.{w + 2} := inferInstanceAs (Quasicategory (nerve FinPtd.{w + 2}))
  have hE := he.isEquivalenceOver hq' hr.isCoCartesianFibration h
  obtain ⟨g, hg, -⟩ := hE.exists_inverse hq'
  exact ⟨hr.of_isEquivalenceOver hq' hg, hE⟩

/-- **Small sifted colimits** in a model of the operad of presentable infinity-categories: they
exist, and the tensor product preserves them in each variable. -/
theorem isCompatibleWithColimitsOfShape_of_prLTensor (hq : IsCoCartesianFibration q)
    (he : IsEquivalence e)
    (h : e ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) {K : SSet.{w + 1}}
    (hK : ∀ d, Small.{w} (K.obj d)) (hK' : InfinityCat.IsSifted K) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) q := by
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor hq he h
  have : InnerFibration (SSet.uliftFunctor.{w + 2}.map q ≫ (NFin.uliftIso.{w + 2, w + 1}).hom) :=
    hs.isCoCartesianFibration.1
  exact .of_ulift.{w + 2} ((FieldTheoryResults.SurfaceTFT.isCompatibleWithColimitsOfShape_prLTensor.{w}
    (fun _ => small_map Equiv.ulift) ((Published2.Links.Quasicategory.isSifted_iff _).2
      ((isSifted_ulift_iff.{w + 2} K).2 hK'))).of_isEquivalenceOver hs
        isSymmetricMonoidal_prLTensor hE)

/-- **A model of the operad of presentable infinity-categories has good relative tensor
products.** -/
theorem hasGoodRelativeTensorProducts_of_prLTensor (hq : IsCoCartesianFibration q)
    (he : IsEquivalence e)
    (h : e ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) {D : SSet.{w + 1}}
    {r : D ⟶ NDelta.{w + 1} 1} (hr : IsDeltaOfSymmetric q r) : HasGoodRelativeTensorProducts r :=
  have := isSymmetricMonoidal_of_ulift.{w + 2} (isSymmetricMonoidal_ulift_of_prLTensor hq he h).1
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    (isCompatibleWithColimitsOfShape_of_prLTensor hq he h (small_nDelta 1) (isSifted_nDelta 1)) hr

end Model

/-- **The operad of the members of a family** that contains every presentable infinity-category up
to equivalence is such a model. -/
theorem PrLTensorOf.isSymmetricMonoidal_and_isEquivalence {J : Type (w + 1)}
    {o : J → PresentableObj.{w, w + 1}} (ho : Function.Injective o)
    (hO : ∀ X : PresentableObj.{w, w + 1}, ∃ j, ∃ f : (o j).carrier ⟶ X.carrier, IsEquivalence f) :
    IsSymmetricMonoidal (PrLTensorOf.proj o) ∧ IsEquivalence (PrLTensorOf.inclusion o) := by
  have hM : MeetsFibres PrLTensor.proj (PrLTensorOf.families o) := by
    intro x
    obtain ⟨⟨n, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
    choose c f hf using fun i => hO (C i)
    choose hfC hfY g h₁ h₂ using hf
    obtain ⟨e, h, h', hc, hp⟩ := PrLTensor.exists_isCoCartesianEdge_of_isEquivalence (C := C)
      (D := fun i => o (c i)) (f := g)
      fun i => ⟨hfY i, hfC i, f i, (h₂ i).symm, (h₁ i).symm⟩
    exact ⟨e, h, h' ▸ ⟨⟨n, c⟩, rfl⟩, hc, hp⟩
  have hr := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{w}
  obtain ⟨e, he⟩ := PrLTensorOf.exists_iso ho
  have hι := hM.isEquivalence_ι hr.isCoCartesianFibration
  have := hι.1
  have := quasicategory_of_iso e.symm
  have hE : IsEquivalence (PrLTensorOf.inclusion o) :=
    he ▸ (isEquivalence_of_isIso e.hom).comp hι
  have hq : IsCoCartesianFibration (PrLTensorOf.proj o) := by
    have he' : e.hom ≫ (fullSubcomplex PrLTensor.{w, w + 1} (PrLTensorOf.families o)).ι ≫
        PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map (PrLTensorOf.proj o) ≫ NFin.ofULift := by
      rw [← PrLTensorOf.inclusion_proj, ← he, Category.assoc]
    refine (isCoCartesianFibration_ulift_comp_iff (j := NFin.uliftIso.{w + 2, w + 1})).1 ?_
    exact he' ▸ (hM.isSymmetricMonoidal hr).isCoCartesianFibration.of_isPullback
      (IsPullback.of_horiz_isIso ⟨show e.hom ≫ _ = _ ≫ 𝟙 _ from (Category.comp_id _).symm⟩)
  exact ⟨isSymmetricMonoidal_of_ulift.{w + 2} (isSymmetricMonoidal_ulift_of_prLTensor hq hE
    (PrLTensorOf.inclusion_proj o)).1, hE⟩

/-- **A small model of the operad of presentable infinity-categories**: a symmetric monoidal
infinity-category one universe below, with an equivalence of its lift. -/
theorem exists_prLTensor_model : ∃ (V : SSet.{w + 1}) (q : V ⟶ NFin.{w + 1})
    (e : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}), IsSymmetricMonoidal q ∧
      IsEquivalence e ∧
      e ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift := by
  obtain ⟨J, o, ho, hO⟩ := exists_presentable_representatives.{w}
  obtain ⟨hs, hE⟩ := PrLTensorOf.isSymmetricMonoidal_and_isEquivalence ho hO
  exact ⟨_, _, _, hs, hE, PrLTensorOf.inclusion_proj o⟩

end InfinityCat
