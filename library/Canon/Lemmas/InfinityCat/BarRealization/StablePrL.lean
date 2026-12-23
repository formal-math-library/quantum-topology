import Canon.Lemmas.InfinityCat.BarRealization.CocontinuousEdges
import Canon.Lemmas.InfinityCat.PrLLimits.DiagramLift

/-!
# The infinity-category of presentable stable infinity-categories

Presentable stable infinity-categories and the functors between them that preserve small colimits,
as a full subcategory of `InfinityCat.PrL`.

## Main definitions and results

* `InfinityCat.BarRealization.stablePrL`: this infinity-category.
* `InfinityCat.BarRealization.stableInclusion`: its inclusion in all infinity-categories.
* `InfinityCat.BarRealization.exists_iso_stablePrL`: it is the subcategory of the infinity-category
  of infinity-categories on these objects and functors.
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory CoherentNerve

namespace InfinityCat.BarRealization

/-- The presentable stable infinity-categories. -/
def IsPresentableStable (C : SSet.{u}) : Prop :=
  (∃ _ : C.Quasicategory, IsPresentable.{w} C) ∧ SSet.IsStableCategory C

/-- `PrL` is a simplicial subset of the infinity-category of infinity-categories. -/
instance mono_inclusion : Mono PrL.inclusion.{w, u} := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n => (mono_iff_injective _).2 fun S T h => ?_
  refine enrichedFunctor_ext_of_sigma fun i j d v => ?_
  have hinj : Function.Injective fun z : Σ A B : PresentableObj.{w, u}, (sHom A B).obj d =>
      (⟨PresentableObj.forget.obj z.1, PresentableObj.forget.obj z.2.1,
        (PresentableObj.forget.map z.1 z.2.1).app d z.2.2⟩ :
          Σ A B : CatObj.{u}, (sHom A B).obj d) := by
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩, f, hf⟩ ⟨⟨A', hA'⟩, ⟨B', hB'⟩, f', hf'⟩ h
    cases h
    rfl
  exact hinj (congrArg (fun R : EnrichedFunctor SSet.{u} _ CatObj.{u} =>
    (⟨R.obj i, R.obj j, (R.map i j).app d v⟩ : Σ A B : CatObj.{u}, (sHom A B).obj d)) h)

/-- The infinity-category of *presentable stable infinity-categories* and of the functors between
them that preserve small colimits, a full subcategory of `PrL`. -/
noncomputable def stablePrL : (PrL.{w, u}).Subcomplex :=
  fullSubcomplex _ {x | SSet.IsStableCategory (CatInfty.obj (PrL.inclusion.app _ x)).obj}

/-- The inclusion of presentable stable infinity-categories in all infinity-categories. -/
noncomputable def stableInclusion : (stablePrL.{w, u} : SSet.{u + 1}) ⟶ CatInfty.{u} :=
  stablePrL.ι ≫ PrL.inclusion

instance mono_stableInclusion : Mono stableInclusion.{w, u} := mono_comp _ _

/-- Its objects are presentable and stable. -/
theorem isPresentableStable_obj (x : (stablePrL.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    IsPresentableStable.{w} (CatInfty.obj (stableInclusion.app _ x)).obj :=
  ⟨(show PresentableObj.{w, u} from EnrichedFunctor.obj x.1 ⟨⟨0⟩⟩).2,
    (vertex_mem_fullSubcomplex_iff _).1 x.2⟩

/-- The functor that an edge of `PrL` is preserves small colimits. -/
theorem preservesSmallColimits_mapOf (s : PrL.{w, u} _⦋1⦌) :
    SSet.PreservesSmallColimits.{w} (CatInfty.mapOf (PrL.inclusion.app _ s)).hom := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      PresentableObj.{w, u} := s
  let f := (CoherentNerve.underlying S).map
    (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have h : (CatInfty.mapOf (PrL.inclusion.app _ s)).hom = f.1 :=
    (CoherentNerve.underlying_comp_map S PresentableObj.forget _).trans
      ((CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2 rfl))
  exact h ▸ f.2

/-- Its edges are functors between presentable stable infinity-categories that preserve small
colimits. -/
theorem app_mem_cocontinuousEdges (s : (stablePrL.{w, u} : SSet.{u + 1}) _⦋1⦌) :
    stableInclusion.app _ s ∈ cocontinuousEdges.{w} IsPresentableStable.{w, u} :=
  ⟨isPresentableStable_obj ((stablePrL.{w, u} : SSet.{u + 1}).δ 1 s),
    isPresentableStable_obj ((stablePrL.{w, u} : SSet.{u + 1}).δ 0 s),
    preservesSmallColimits_mapOf s.1⟩

/-- **Presentable stable infinity-categories and cocontinuous functors** form the subcategory of the
infinity-category of infinity-categories on these objects and morphisms. -/
theorem exists_iso_stablePrL :
    ∃ e : (stablePrL.{w, u} : SSet.{u + 1}) ≅ (edgeSubcomplex CatInfty.{u}
        (cocontinuousEdges.{w} IsPresentableStable.{w}) : SSet.{u + 1}),
      e.hom ≫ (edgeSubcomplex _ _).ι = stableInclusion.{w, u} := by
  let D := edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} IsPresentableStable.{w})
  have hD : ∀ v : (D : SSet.{u + 1}) _⦋0⦌,
      IsPresentableStable.{w} (CatInfty.obj (D.ι.app _ v)).obj :=
    fun v => mem_edgeSubcomplex_cocontinuousEdges_iff.1 v.2
  obtain ⟨p', hp'⟩ := exists_lift_prL_inclusion.{w} D.ι (fun v => (hD v).1) fun s =>
    (edge_mem_of_mem_edgeSubcomplex s.2).2.2
  have h₁ : Subcomplex.range stableInclusion.{w, u} ≤ D := range_le_edgeSubcomplex _ _
    app_mem_cocontinuousEdges
  have h₂ : Subcomplex.range p' ≤ stablePrL.{w, u} := range_le_fullSubcomplex _ fun v =>
    (congrArg (fun φ : (D : SSet.{u + 1}) ⟶ CatInfty.{u} =>
      SSet.IsStableCategory (CatInfty.obj (φ.app _ v)).obj) hp').mpr (hD v).2
  have h₃ : Subcomplex.lift p' h₂ ≫ stableInclusion.{w, u} = D.ι :=
    (congrArg (· ≫ PrL.inclusion) (Subcomplex.lift_ι p' h₂)).trans hp'
  refine ⟨⟨Subcomplex.lift stableInclusion h₁, Subcomplex.lift p' h₂, ?_, ?_⟩,
    Subcomplex.lift_ι _ h₁⟩
  · rw [← cancel_mono stableInclusion, Category.assoc, h₃, Subcomplex.lift_ι, Category.id_comp]
  · rw [← cancel_mono D.ι, Category.assoc, Subcomplex.lift_ι, h₃, Category.id_comp]

end InfinityCat.BarRealization
