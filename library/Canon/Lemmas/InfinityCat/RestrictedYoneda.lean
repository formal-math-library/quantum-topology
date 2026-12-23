import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.MapsOutUniversal
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Representable
import Canon.Lemmas.FurtherNotions.YonedaRigid.TwoSidedMaps
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# The maps into the objects of a coherent nerve, as presheaves

Let the mapping objects of a simplicial category be Kan complexes.  The maps out of an object are
corepresented by it, and the maps into an object are represented by it.  So the maps from the
objects of a full part to all objects are a functor from the coherent nerve to the presheaves on the
part, which takes the objects of the part to representable presheaves.

See more: Lurie, *Higher topos theory*, Section 5.1.3.

## Main definitions and results

* `CoherentNerve.restrictedYoneda i`: the functor to the presheaves on a part.
* `CoherentNerve.isRepresentable_restrictedYoneda`: it takes the part to representable presheaves.
* `CoherentNerve.restrictedYoneda_comp_evalAt`: its values are the maps out of the objects.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat FurtherNotions.YonedaRigid

noncomputable section

namespace CoherentNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]

/-- Composition with the identity on the other side is precomposition. -/
theorem twoSided_sId_right {S S' : C} (V : C) {d : SimplexCategoryᵒᵖ} (f : (sHom S' S).obj d) :
    twoSided f (sId V d) = mapsOutMap (op V) (S := op S) (T := op S') f := by
  refine Functor.functorHom_ext fun c φ => ?_
  ext x
  change sComp ((sHom S' S).map φ f) (sComp x ((sHom V V).map φ (sId V d))) = _
  rw [show (sHom V V).map φ (sId V d) = sId V c from
    (congrArg ((sHom V V).map φ) (constSimplex_id V _).symm).trans
      ((map_constSimplex (𝟙 V) φ).trans (constSimplex_id V c)), sComp_id]
  rfl

/-- The vertex of an object, in the coherent nerve of the opposite category. -/
theorem opNerveIso_hom_app_vertexOf (V : C) :
    (opNerveIso C).hom.app _ (vertexOf (op V)) = opObjEquiv.symm (vertexOf V) := by
  refine (opObjEquiv (X := SimplicialNerve C) (n := op ⦋0⦌)).injective ?_
  exact eq_vertexOf_obj _

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- With the second object fixed the maps between two objects are the nerve of the maps into it. -/
theorem opNerveIso_hom_comp_homNerve (V : C) :
    (opNerveIso C).hom ≫ CartesianMonoidalCategory.lift (𝟙 (SimplicialNerve C).op)
      (SSet.const (vertexOf V)) ≫ homNerve C = mapOfEnriched (mapsOutFunctor (op V)) := by
  ext d σ
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ e s => ?_
  let σ' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1))))
    Cᵒᵖ := σ
  let ρ := unreverseFunctor σ'
  have h : (⟨ρ.obj ⟨revIdx b⟩, ρ.obj ⟨revIdx a⟩, (ρ.map ⟨revIdx b⟩ ⟨revIdx a⟩).app e (revChain s)⟩ :
      Σ X Y : C, (sHom X Y).obj e) =
      ⟨(σ'.obj ⟨b⟩).unop, (σ'.obj ⟨a⟩).unop, (σ'.map ⟨a⟩ ⟨b⟩).app e s⟩ :=
    congrArg (fun w : Σ X Y : Cᵒᵖ, (sHom X Y).obj e =>
      (⟨w.2.1.unop, w.1.unop, w.2.2⟩ : Σ X Y : C, (sHom X Y).obj e))
      (map_app_sigma_congr σ' s (revChain (revChain s)) (revIdx_revIdx a) (revIdx_revIdx b)
        fun _ => image_revIdx_image _)
  refine Eq.trans (congrArg₂ (fun w w' : Σ X Y : C, (sHom X Y).obj e =>
      (⟨homKan w.2.1 w'.1, homKan w.1 w'.2.1, twoSided w.2.2 w'.2.2⟩ :
        Σ X Y : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom X Y).obj e)) h (vertexOf_sigma V _ _ (Chains.push
          (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap s))) ?_
  exact congrArg (fun z : (sHom (homKan (σ'.obj ⟨a⟩).unop V) (homKan (σ'.obj ⟨b⟩).unop V)).obj e =>
    (⟨homKan (σ'.obj ⟨a⟩).unop V, homKan (σ'.obj ⟨b⟩).unop V, z⟩ :
      Σ X Y : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
        (sHom X Y).obj e)) (twoSided_sId_right V _)

/-- The identity of an object is a universal element of the maps into it. -/
theorem exists_isUniversalArrow_mapsInto (V : C) :
    ∃ e : SSet.Edge kanComplexNerve.point.{v}
        ((CartesianMonoidalCategory.lift (𝟙 (SimplicialNerve C).op) (SSet.const (vertexOf V)) ≫
          homNerve C).app (op ⦋0⦌) (opObjEquiv.symm (vertexOf V))),
      IsUniversalArrow (CartesianMonoidalCategory.lift (𝟙 (SimplicialNerve C).op)
        (SSet.const (vertexOf V)) ≫ homNerve C) e := by
  have : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve C).op := JoyalHorn.quasicategory_op
  have : Quasicategory (SimplicialNerve Cᵒᵖ) := quasicategory_of_iso (opNerveIso C).symm
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  have : ∀ X Y : Cᵒᵖ, KanComplex (sHom X Y) := fun X Y =>
    (inferInstance : KanComplex (sHom Y.unop X.unop))
  obtain ⟨e, he⟩ := exists_isUniversalArrow_mapsOutFunctor (op V)
  have h := opNerveIso_hom_comp_homNerve V
  have hv := opNerveIso_hom_app_vertexOf V
  let G := CartesianMonoidalCategory.lift (𝟙 (SimplicialNerve C).op) (SSet.const (vertexOf V)) ≫
    homNerve C
  have ht : (mapOfEnriched (mapsOutFunctor (op V))).app _ (vertexOf (op V)) =
      G.app _ ((opNerveIso C).hom.app _ (vertexOf (op V))) :=
    congrArg (fun f => f.app _ (vertexOf (op V))) h.symm
  have he' := he.of_isos (opNerveIso C) (Iso.refl _) (h.trans (Category.comp_id _).symm)
    (Edge.mk e.edge e.src_eq (e.tgt_eq.trans ht)) rfl
  exact ⟨_, he'.of_endpoints_eq rfl hv (Edge.mk e.edge e.src_eq
    (e.tgt_eq.trans (ht.trans (congrArg _ hv)))) rfl⟩

section Restricted

variable {A : SSet.{v + 1}} (i : A ⟶ SimplicialNerve C)

/-- The maps from the objects of an infinity-category over a coherent nerve to the objects of the
nerve, as a functor to presheaves. -/
def restrictedYoneda : SimplicialNerve C ⟶ SSet.presheaves.{v} A :=
  MonoidalClosed.curry (SSet.opFunctor.map i ▷ SimplicialNerve C ≫ homNerve C)

/-- The presheaf of the maps into one object. -/
theorem toHom_restrictedYoneda (V : C) :
    SSet.presheaves.toHom ((restrictedYoneda i).app _ (vertexOf V)) = SSet.opFunctor.map i ≫
      CartesianMonoidalCategory.lift (𝟙 (SimplicialNerve C).op) (SSet.const (vertexOf V)) ≫
        homNerve C := by
  refine (SSet.homOfVertex_curry_app _ _).trans ?_
  rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]

variable {i}

/-- **Yoneda's lemma for a full part.**  The maps into an object of the part are a representable
presheaf. -/
theorem isRepresentable_restrictedYoneda [Quasicategory A] (hi : IsFullInclusion i) (a : A _⦋0⦌) :
    SSet.presheaves.IsRepresentable ((restrictedYoneda i).app _ (i.app _ a)) := by
  have : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve C).op := JoyalHorn.quasicategory_op
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨V, hV⟩ := exists_eq_vertexOf (i.app _ a)
  obtain ⟨e, he⟩ := exists_isUniversalArrow_mapsInto V
  have ha : (opFunctor.map i).app _ (opObjEquiv.symm a) = opObjEquiv.symm (vertexOf V) :=
    congrArg opObjEquiv.symm hV
  rw [hV, FurtherNotions.AccessibleNerve.isRepresentable_iff, toHom_restrictedYoneda]
  exact ⟨opObjEquiv.symm a, Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg _ ha.symm)),
    IsUniversalArrow.comp_fullyFaithful (LanglandsSpectral.isFullyFaithful_of_isFullInclusion hi.op)
      (he.of_endpoints_eq rfl ha.symm _ rfl)⟩

/-- The values of the presheaves at an object of the part are the maps out of it. -/
theorem restrictedYoneda_comp_evalAt {a : A _⦋0⦌} {V : C} (hV : i.app _ a = vertexOf V) :
    restrictedYoneda i ≫ SSet.evalAt _ (opObjEquiv.symm a) = mapOfEnriched (mapsOutFunctor V) := by
  rw [comp_evalAt, restrictedYoneda, MonoidalClosed.uncurry_curry, ← lift_const_homNerve V,
    lift_whiskerRight_assoc, const_comp]
  exact congrArg (fun x => CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (SimplicialNerve C)) ≫
    homNerve C) (congrArg opObjEquiv.symm hV)

end Restricted

end CoherentNerve
