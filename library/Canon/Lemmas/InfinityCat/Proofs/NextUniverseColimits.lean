import Canon.Bridge.Proofs.InfinityCat.CatColimits.Universal
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Lemmas.InfinityCat.CatElements.Small
import Canon.Lemmas.InfinityCat.CatInftyTimes.NextUniverse
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.CoherentFullFaithful
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.RelativeLocalization.Lifting
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.FurtherNotions.AccessibleNerve.EmbeddingColimits

/-!
# Small colimits of infinity-categories in the next universe

The infinity-categories of a universe are a full part of those of the next.  The colimit of a small
diagram there is a localisation of its elements, which are small, so it lies in the part.  So small
colimits of infinity-categories are colimits in the next universe as well.

## Main results

* `InfinityCat.CatInfty.isFullEmbedding_raise`
* `InfinityCat.CatInfty.isColimitCocone_raise`
-/

universe v u w

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace CatObj

/-- Lifts have the same simplices of functors. -/
def uliftEquiv (X Y : CatObj.{u}) (d : SimplexCategoryᵒᵖ) :
    (sHom X Y).obj d ≃ (sHom (uliftObj.{v} X) (uliftObj.{v} Y)).obj d where
  toFun s := ulift.{v}.map s
  invFun t := ⟨((uliftHomIso.{v} X.carrier Y.carrier).inv.app d t.1).down,
    (SSet.Ulift.mem_core_iff_of_iso (uliftHomIso.{v} _ _) _).1 t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The lifts of the infinity-categories of a universe to the next. -/
abbrev lifts : SimplicialSubcategory CatObj.{w + 1} (ULift.{w + 2} CatObj.{w}) :=
  CoherentNerve.FunctorAcross.full fun X => uliftObj.{w + 1} X.down

/-- The functor to the lifts. -/
def toLifts : CoherentNerve.FunctorAcross CatObj.{w} lifts.{w}.Obj where
  obj := ULift.up
  map s := ⟨ulift.{w + 1}.map s, trivial⟩
  map_map _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ := rfl

/-- The functor from the lifts. -/
def ofLifts : CoherentNerve.FunctorAcross lifts.{w}.Obj CatObj.{w} where
  obj := ULift.down
  map {X Y d} s := (uliftEquiv.{w + 1} X.down Y.down d).symm s.1
  map_map _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ := rfl

end CatObj

namespace CatInfty

/-- The infinity-categories of a universe are their lifts. -/
def liftsIso : SSet.uliftFunctor.{w + 2}.obj CatInfty.{w} ≅ SimplicialNerve CatObj.lifts.{w}.Obj :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun S => CatObj.toLifts.onSimplex S.down
      invFun := fun S => ⟨CatObj.ofLifts.onSimplex S⟩
      left_inv := fun S => ULift.ext _ _
        (CatObj.toLifts.onSimplex_onSimplex _ (fun _ => rfl) S.down)
      right_inv := CatObj.ofLifts.onSimplex_onSimplex _ fun _ => rfl })
    fun f => by
      ext S
      exact CatObj.toLifts.onSimplex_map f.unop S.down

theorem liftsIso_hom_inclusion :
    liftsIso.hom ≫ CoherentNerve.mapOfEnriched CatObj.lifts.{w}.inclusion = raise := by
  ext d S
  exact CoherentNerve.enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- The infinity-categories of a universe are a full part of those of the next. -/
theorem isFullEmbedding_raise : IsFullEmbedding raise.{w} := by
  have : Quasicategory CatInfty.{w} :=
    simplicialNerve_isQuasicategory CatObj.{w} CatObj.kanComplex_sHom
  have : Quasicategory CatInfty.{w + 1} :=
    simplicialNerve_isQuasicategory CatObj.{w + 1} CatObj.kanComplex_sHom
  have : Quasicategory (SimplicialNerve CatObj.{w + 1}) := this
  have : Quasicategory (SimplicialNerve CatObj.lifts.{w}.Obj) := quasicategory_of_iso liftsIso
  have hG : ∀ X Y, IsIso (CatObj.lifts.{w}.inclusion.map X Y) := fun X Y =>
    inferInstanceAs (IsIso (⊤ : (sHom _ _ : SSet.{w + 1}).Subcomplex).ι)
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_lift
    (CoherentNerve.isFullyFaithful_mapOfEnriched_of_isIso CatObj.lifts.{w}.inclusion hG)
  rw [← liftsIso_hom_inclusion]
  refine (isEquivalence_of_isIso _).isFullEmbedding.1.comp
    (isFullEmbedding_of_lift (fun a b ⟨m⟩ ⟨c, e, he⟩ => ?_) hg hge).1
  obtain ⟨e', he'⟩ := exists_isInvertibleEdge_of_iso m
  exact ⟨c, exists_invertible_composite_edge he he'⟩

/-- A small diagram of lifts has a colimit that is a lift. -/
theorem exists_isColimitCocone_lift {K : SSet.{w + 1}} (hK : ∀ d, Small.{w} (K.obj d))
    (p : K ⟶ CatInfty.{w}) :
    ∃ (L : CatObj.{w}) (c : SSet.uliftFunctor.{w + 2}.obj K ⊗ Δ[1] ⟶ CatInfty.{w + 1}),
      ι₀ ≫ c = SSet.uliftFunctor.{w + 2}.map p ≫ raise ∧
        IsColimitCocone c (CoherentNerve.vertexOf (CatObj.uliftObj.{w + 1} L)) := by
  let q := SSet.uliftFunctor.{w + 2}.map p ≫ raise
  have : ∀ d, Small.{w} ((catElements q).obj d) := small_elements_obj CatObj.forget q hK
    fun d s j e => small_ulift ((EnrichedFunctor.obj (p.app d s) ⟨⟨j.as.down⟩⟩).carrier.obj e)
  obtain ⟨B, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{w + 1, w} (catElements q)
  obtain ⟨L, i, hL, hS, hi, -⟩ := CatTransfer.exists_isLocalization_uliftMap.{w, w + 1}
    fun b : B _⦋1⦌ => IsTransportEdge CatObj.forget q (e.hom.app _ ⟨b⟩)
  let T : CatObj.{w} := (⟨L, hL⟩ : SSet.QCat.{w})
  let j : catElements q ⟶ (CatObj.uliftObj.{w + 1} T).carrier :=
    e.inv ≫ SSet.uliftFunctor.{w + 1}.map i
  have he (c : (catElements q) _⦋1⦌) : e.hom.app _ ⟨(e.inv.app _ c).down⟩ = c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) c
  have hj : InvertsTransport q j := fun c hc => by
    obtain ⟨I⟩ := hS (e.inv.app _ c).down
      ((congrArg (IsTransportEdge CatObj.forget q) (he c)).mpr hc)
    exact (SSet.Ulift.isInvertibleEdge_edgeUp.{w + 1}
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩).nonempty_invStruct
  have hloc : LocalizationExistence.LiftsInverting (IsTransportEdge CatObj.forget q) j :=
    fun E _ n u v huv hv => (CatTransfer.liftsInverting_uliftMap.{w, w + 1} hi).of_isIso
      e.hom (𝟙 (SSet.uliftFunctor.{w + 1}.obj L)) (i' := e.inv ≫ SSet.uliftFunctor.{w + 1}.map i)
      (by simp) E n u v huv fun k _ ⟨c, hc, hca⟩ => hv k _ (hca ▸ hc)
  exact ⟨T, mapCocone q j hj, ι₀_mapCocone q j hj, isColimitCocone_mapCocone q j hj hloc⟩

/-- **Small colimits of infinity-categories are colimits in the next universe.** -/
theorem isColimitCocone_raise {K : SSet.{w + 1}} (hK : ∀ d, Small.{w} (K.obj d))
    {h : K ⊗ Δ[1] ⟶ CatInfty.{w}} {x : CatInfty.{w} _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (uliftCylinder.{w + 2} h ≫ raise) (raise.app _ ⟨x⟩) := by
  have : Quasicategory CatInfty.{w + 1} :=
    simplicialNerve_isQuasicategory CatObj.{w + 1} CatObj.kanComplex_sHom
  obtain ⟨L, c, h₀, hc⟩ := exists_isColimitCocone_lift hK (ι₀ ≫ h)
  refine FurtherNotions.AccessibleNerve.isColimitCocone_comp_of_isFullEmbedding isFullEmbedding_raise
    ((isColimitCocone_ulift_iff h x).2 hh) hc ?_ ?_
  · rw [h₀, ι₀_uliftCylinder_assoc]
  · exact app_mem_imageClosure raise ⟨CoherentNerve.vertexOf L⟩

end CatInfty

end InfinityCat

end
