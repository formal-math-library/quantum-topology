import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.Lemmas.InfinityCat.CoCartesianLiftImage
import Canon.Lemmas.InfinityCat.FamilyColimitCocomplete.Proofs.CompactPresentation
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.InfinityCat.PrLTensor.PresheafFunctor
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeMembers

/-!
# Presheaves with values in the operad of a family

If a family of presentable infinity-categories contains a free cocompletion of each small
infinity-category, then free cocompletions are a symmetric monoidal functor from small
infinity-categories to the operad of its members.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `InfinityCat.exists_isFreeCocompletion`: presheaves are a free cocompletion.
* `InfinityCat.PrLTensorOf.nonempty_presheafFunctor`
-/

universe w u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open Supplements (IsFreeCocompletion)

noncomputable section

namespace InfinityCat

/-- A small infinity-category has a presentable free cocompletion, that of its presheaves. -/
theorem exists_isFreeCocompletion (C : SSet.{w}) [Quasicategory C] :
    ∃ (X : PresentableObj.{w, w + 1}) (y : SSet.uliftFunctor.{w + 1}.obj C ⟶ X.carrier),
      IsFreeCocompletion.{w} y := by
  let D := SSet.uliftFunctor.{w + 1}.obj C
  have hD : ∀ n, Small.{w} (D.obj n) := fun n => small_ulift (C.obj n)
  have : Quasicategory (presheaves.{w} D) := inferInstance
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  exact ⟨⟨presheaves.{w} D, ‹_›, isPresentable_presheaves_small D hD⟩, j, fun E _ hE =>
    isEquivalence_restrictionOn_of_isYonedaEmbedding hj fun K hK =>
      hasColimitsOfShape_of_isCocomplete hE hK⟩

end InfinityCat

namespace CoherentNerve.FunctorAcross

variable {C : Type*} [Category.{v} C] [SimplicialCategory C] {D : Type*} [Category.{u} D]
  [SimplicialCategory D] (F : FunctorAcross C D)

/-- The functor to the full part on the values has the same values. -/
theorem toFull_functor_map {X Y : C} (f : X ⟶ Y) :
    (F.toFull.functor.map f).1 = F.functor.map f := by
  refine (homEquiv' (F.obj X) (F.obj Y)).injective ?_
  have h₁ := (full F.obj).homEquiv'_val (F.toFull.functor.map f)
  have h₂ : homEquiv' _ _ (F.toFull.functor.map f) = F.toFull.map (homEquiv' X Y f) :=
    (homEquiv' _ _).apply_symm_apply _
  exact (congrArg Subtype.val (h₁.symm.trans h₂)).trans
    ((homEquiv' _ _).apply_symm_apply (F.map (homEquiv' X Y f))).symm

end CoherentNerve.FunctorAcross

namespace InfinityCat

open FreeFamily

variable {J : Type (w + 1)} (o : J → PresentableObj.{w, w + 1})

/-- The lift of a product is the product of the lifts. -/
def piSSetUliftIso {ι : Type} (X : ι → SSet.{u}) :
    piSSet (fun i => SSet.uliftFunctor.{v}.obj (X i)) ≅ SSet.uliftFunctor.{v}.obj (piSSet X) :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun x := ⟨fun i => (x i).down⟩
      invFun y := fun i => ⟨y.down i⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The lift of a morphism to the products is strictly coCartesian. -/
theorem isStrictlyCoCartesian_ulift_collect (X : CatFamily.{w}) {n : ℕ}
    (α : Fin X.card → Option (Fin n)) :
    CoherentNerve.IsStrictlyCoCartesian CatFamily.indexFunctor
      (CatFamily.ulift.{w + 1}.functor.map (X.collect α)) := by
  have h := FurtherNotions.CartesianTuples.isStrictlyCoCartesian_homMk
    (X := CatFamily.uliftObj.{w + 1} X) (Y := CatFamily.uliftObj.{w + 1} (X.collected α)) α
    (fun j => (piSSetUliftIso.{w, w + 1} fun i : {i // α i = some j} => X.member i.1).hom)
    fun j => Iso.isIso_hom (piSSetUliftIso.{w, w + 1} fun i : {i // α i = some j} => X.member i.1)
  refine cast (congrArg (CoherentNerve.IsStrictlyCoCartesian _) ?_) h
  exact CatFamily.mapObj_ext rfl fun j c f x => rfl

namespace FreeFamily

variable {A J : Type u} {L : A → CatFamily.{u}} {o : J → PresentableObj.{w, u}}

/-- The inclusion of the left side keeps the morphisms of families. -/
theorem underlying_left_map {x y : (CoherentNerve.FunctorAcross.full L).Obj} (g : x ⟶ y) :
    ((CoherentNerve.underlying (left L o)).map g).1 = g.1 := by
  have h := (congrArg (homEquiv' _ _) (CoherentNerve.underlying_map (left L o) g)).trans
    ((homEquiv' _ _).apply_symm_apply _)
  refine (homEquiv' (L x) (L y)).injective ?_
  exact (congrArg Subtype.val ((subcategory L
    (PresentableFamily.named o)).homEquiv'_val _)).symm.trans ((congrArg Subtype.val h).trans
      (congrArg Subtype.val ((CoherentNerve.FunctorAcross.full L).homEquiv'_val g)))

/-- An edge on the left that is strictly coCartesian for families is coCartesian. -/
theorem isCoCartesianEdge_ofLeft {x y : (CoherentNerve.FunctorAcross.full L).Obj} (g : x ⟶ y)
    (hg : CoherentNerve.IsStrictlyCoCartesian CatFamily.indexFunctor (X := L x) (Y := L y) g.1) :
    IsCoCartesianEdge (proj L o) ((ofLeft L o).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g))) := by
  refine (congrArg (IsCoCartesianEdge (proj L o)) (CoherentNerve.nerveEdge_map (left L o) g)).mpr ?_
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (base L (PresentableFamily.named o))
    (isConstantOnEdges_base L _) (proj L o) (fun _ _ => rfl) _
    (isStrictlyCoCartesian_of_left ((underlying_left_map g).symm ▸ hg))

end FreeFamily

/-- **CoCartesian edges between small infinity-categories are coCartesian among all.** -/
theorem isCoCartesianEdge_ofSmall {e : CatInftyTimes.{w} _⦋1⦌}
    (he : IsCoCartesianEdge CatInftyTimes.proj e) :
    IsCoCartesianEdge (FreeFamily.proj CatFamily.uliftObj.{w + 1, w} o)
      ((CatInftyTimes.uliftIso.hom ≫ FreeFamily.ofLeft _ o).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : CatFamily.{w}) (f : X ⟶ Y),
      e = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  have := CatInftyTimes.isCoCartesianFibration_proj.{w}.1
  let g := X.collect (CatFamily.index f)
  let e₀ : CatInftyTimes.{w} _⦋1⦌ :=
    (CoherentNerve.ofNerve CatFamily.{w}).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  have he₀ : IsCoCartesianEdge CatInftyTimes.proj e₀ :=
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ CatFamily.indexFunctor
      CatFamily.isConstantOnEdges_indexFunctor CatInftyTimes.proj (fun _ _ => rfl) _
      (CatFamily.isStrictlyCoCartesian_collect X _)
  have h₀ : IsCoCartesianEdge (FreeFamily.proj CatFamily.uliftObj.{w + 1, w} o)
      ((CatInftyTimes.uliftIso.hom ≫ FreeFamily.ofLeft _ o).app _ e₀) := by
    refine (congrArg (fun z => IsCoCartesianEdge (FreeFamily.proj CatFamily.uliftObj.{w + 1, w} o)
      ((FreeFamily.ofLeft _ o).app _ z)) (CatFamily.ulift.{w + 1}.toFull.onSimplex_mk₁ g)).mpr ?_
    refine FreeFamily.isCoCartesianEdge_ofLeft _ ?_
    exact (CatFamily.ulift.{w + 1}.toFull_functor_map g).symm ▸
      isStrictlyCoCartesian_ulift_collect X _
  refine isCoCartesianEdge_app_of_lift (r := CatInftyTimes.proj.{w})
    (q := FreeFamily.proj CatFamily.uliftObj.{w + 1, w} o) _ he he₀ h₀ ?_ ?_
  · exact (CoherentNerve.nerveEdge f).src_eq.trans (CoherentNerve.nerveEdge g).src_eq.symm
  · exact (CoherentNerve.toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor g).trans
      (CoherentNerve.toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor f).symm

variable {o}

/-- The inclusion of the small infinity-categories lies over pointed finite sets. -/
theorem uliftIso_hom_leftProj : CatInftyTimes.uliftIso.{w}.hom ≫
    FreeFamily.leftProj CatFamily.uliftObj.{w + 1, w} o = CatInftyTimes.proj := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  have hij : i ≤ j := leOfHom h
  let S' := CatFamily.ulift.{w + 1}.toFull.onSimplex S
  let p := CoherentNerve.edgePath (⟨i⟩ : ULift.{w + 1} (Fin (d.unop.len + 1))) ⟨j⟩ hij
  let p' := CoherentNerve.edgePath (⟨i⟩ : ULift.{w} (Fin (d.unop.len + 1))) ⟨j⟩ hij
  have h₁ := congrArg Subtype.val (CoherentNerve.underlying_comp_map S'
    (FreeFamily.left CatFamily.uliftObj.{w + 1, w} o) p)
  have h₂ := congrArg Subtype.val
    (CatFamily.ulift.{w + 1}.toFull.underlying_onSimplex_edgePath S hij)
  have h₃ := CatFamily.ulift.{w + 1}.toFull_functor_map ((CoherentNerve.underlying S).map p')
  exact congrArg CatFamily.index ((h₁.trans (FreeFamily.underlying_left_map _)).trans (h₂.trans h₃))

/-- The inclusion of a simplicial subcategory keeps the morphisms. -/
theorem SimplicialSubcategory.underlying_inclusion_map {C : Type*} [Category.{u} C]
    [SimplicialCategory C] {O : Type*} (P : SimplicialSubcategory C O) {x y : P.Obj} (g : x ⟶ y) :
    (CoherentNerve.underlying P.inclusion).map g = g.1 :=
  (homEquiv' (P.obj x) (P.obj y)).injective ((congrArg (homEquiv' _ _)
    (CoherentNerve.underlying_map P.inclusion g)).trans (((homEquiv' _ _).apply_symm_apply _).trans
      (congrArg Subtype.val (P.homEquiv'_val g))))

/-- The component of the lift of a cylinder. -/
theorem component_uliftCylinder {K K' C : SSet.{u}} (f : K ⟶ K') (h : K' ⊗ Δ[1] ⟶ C) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const (ULift.up k)) (𝟙 Δ[1]) ≫ uliftCylinder.{v} (f ▷ Δ[1] ≫ h)) =
      ULift.up (SSet.yonedaEquiv (lift (SSet.const (f.app _ k)) (𝟙 Δ[1]) ≫ h)) := by
  rw [← SSet.const_comp, ← lift_whiskerRight_assoc]
  rfl

namespace FreeFamily

/-- The families on both sides among all. -/
def toCatInftyTimes {A J : Type u} (L : A → CatFamily.{u}) (o : J → PresentableObj.{w, u}) :
    SSet.uliftFunctor.{u + 1}.obj (Total L o) ⟶ CatInftyTimes.{u} where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S.down
    (subcategory L (PresentableFamily.named o)).inclusion
  naturality _ _ _ := rfl

/-- The families on both sides lie over pointed finite sets. -/
theorem toCatInftyTimes_proj {A J : Type u} (L : A → CatFamily.{u})
    (o : J → PresentableObj.{w, u}) :
    toCatInftyTimes L o ≫ CatInftyTimes.proj = SSet.uliftFunctor.{u + 1}.map
      (proj L o ≫ nerveMap (CategoryTheory.Prod.fst FinPtd.{u} (Fin 2))) ≫ NFin.ofULift := by
  ext d ⟨S⟩
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  have h₁ := CoherentNerve.underlying_comp_map S
    (subcategory L (PresentableFamily.named o)).inclusion
    (CoherentNerve.edgePath (ULift.up.{u} i) (ULift.up j) (leOfHom h : i ≤ j))
  exact congrArg CatFamily.index (h₁.trans (SimplicialSubcategory.underlying_inclusion_map _ _))

/-- The edge of a morphism among all families. -/
theorem toCatInftyTimes_mk₁ {A J : Type u} {L : A → CatFamily.{u}} {o : J → PresentableObj.{w, u}}
    {x y : (subcategory L (PresentableFamily.named o)).Obj} (f : x ⟶ y) :
    (toCatInftyTimes L o).app _ ⟨(CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)⟩ =
      (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) := by
  let I := (subcategory L (PresentableFamily.named o)).inclusion
  have h : ComposableArrows.mk₁ f ⋙ CoherentNerve.underlying I = ComposableArrows.mk₁ f.1 :=
    (CoherentNerve.mk₁_comp f (CoherentNerve.underlying I)).trans (congrArg
      (fun g : familyOf L (PresentableFamily.named o) x ⟶
        familyOf L (PresentableFamily.named o) y => ComposableArrows.mk₁ g)
      (SimplicialSubcategory.underlying_inclusion_map _ f))
  exact (CoherentNerve.ofOrderFunctor_comp_enriched I (CoherentNerve.down.{u} _ ⋙
    ComposableArrows.mk₁ f)).trans (congrArg (fun z : ComposableArrows CatFamily.{u} 1 =>
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ z)) h)

/-- The small infinity-categories on the left among all families. -/
theorem ofLeft_toCatInftyTimes :
    SSet.uliftFunctor.{w + 2}.map (CatInftyTimes.uliftIso.hom ≫ ofLeft _ o) ≫ toCatInftyTimes _ o =
      CatInftyTimes.raise :=
  rfl

end FreeFamily

/-- **Presheaves are a symmetric monoidal functor.** -/
theorem PrLTensorOf.nonempty_presheafFunctor (ho : ∀ (C : SSet.{w}) [Quasicategory C],
      ∃ (j : J) (y : SSet.uliftFunctor.{w + 1}.obj C ⟶ (o j).carrier), IsFreeCocompletion.{w} y) :
    Nonempty (PresheafFunctor (PrLTensorOf.proj o) (PrLTensorOf.inclusion o)) := by
  choose c y hy using fun (X : CatFamily.{w}) (i : Fin X.card) => ho (X.member i)
  obtain ⟨Q, G, hQ, hp, h₀, h₁, hG, hc⟩ := FreeFamily.exists_freeFunctor (o := o)
    (L := CatFamily.uliftObj.{w + 1, w}) (fun X => ⟨X.card, c X⟩)
    (FreeFamily.homOfMembers (L := CatFamily.uliftObj.{w + 1, w}) (c := c) y)
    (fun X => FreeFamily.isFreeHom_homOfMembers (L := CatFamily.uliftObj.{w + 1, w}) (c := c) y X
      (hy X))
    (fun X => rfl)
  refine ⟨{
    functor := CatInftyTimes.uliftIso.hom ≫ Q
    functor_proj := (congrArg (CatInftyTimes.uliftIso.{w}.hom ≫ ·) hQ).trans uliftIso_hom_leftProj
    isCoCartesianEdge e he := hc _ (isCoCartesianEdge_ofSmall o he)
    yoneda := uliftCylinder.{w + 2} (CatInftyTimes.uliftIso.hom ▷ Δ[1] ≫ G) ≫
      FreeFamily.toCatInftyTimes _ o
    ι₀_yoneda := ?_
    ι₁_yoneda := ?_
    yoneda_proj := ?_
    isFreeCocompletion X := ?_ }⟩
  · rw [ι₀_uliftCylinder_assoc, ι₀_comp_assoc, h₀]
    exact FreeFamily.ofLeft_toCatInftyTimes
  · rw [ι₁_uliftCylinder_assoc, ι₁_comp_assoc, h₁]
    rfl
  · have h : (CatInftyTimes.uliftIso.hom ▷ Δ[1] ≫ G) ≫ FreeFamily.proj _ o ≫
        nerveMap (CategoryTheory.Prod.fst FinPtd.{w + 1} (Fin 2)) =
          fst _ _ ≫ CatInftyTimes.proj := by
      refine (congrArg (fun f : _ ⟶ nerve (FinPtd.{w + 1} × Fin 2) =>
        CatInftyTimes.uliftIso.hom ▷ Δ[1] ≫ f ≫
          nerveMap (CategoryTheory.Prod.fst FinPtd.{w + 1} (Fin 2))) hp).trans ?_
      exact congrArg (fst CatInftyTimes.{w} Δ[1] ≫ ·) (uliftIso_hom_leftProj (o := o))
    refine (congrArg (uliftCylinder.{w + 2} (CatInftyTimes.uliftIso.hom ▷ Δ[1] ≫ G) ≫ ·)
      (FreeFamily.toCatInftyTimes_proj _ o)).trans ?_
    exact congrArg (fun f : CatInftyTimes.{w} ⊗ Δ[1] ⟶ NFin.{w + 1} =>
      uliftCylinder.{w + 2} f ≫ NFin.ofULift) h
  · refine ⟨(PresentableFamily.toCatFamily (PresentableFamily.named o ⟨X.card, c X⟩)).2, y X, ?_,
      hy X⟩
    have h := (component_uliftCylinder.{w + 1, w + 2} CatInftyTimes.uliftIso.hom G
      (CoherentNerve.vertexOf X)).trans (congrArg ULift.up ((congrArg (fun v => SSet.yonedaEquiv
        (lift (SSet.const v) (𝟙 Δ[1]) ≫ G)) (CoherentNerve.eq_vertexOf_obj _)).trans (hG X)))
    exact (congrArg ((FreeFamily.toCatInftyTimes _ o).app (op ⦋1⦌)) h).trans
      (FreeFamily.toCatInftyTimes_mk₁ _)

end InfinityCat
