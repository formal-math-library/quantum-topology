import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Canon.Lemmas.FoamCategories.Invariance.ImageComposite
import Canon.Lemmas.FurtherNotions.KFlatTuples.Skyscrapers
import Canon.Lemmas.FurtherNotions.KFlatTuples.TensorStalks

/-!
# K-flatness against all complexes of sheaves of modules

The stalks of the tensor product of complexes of sheaves of modules are the tensor products of the
stalks.  So a complex with quasi-coherent terms has K-flat sections over affine opens exactly if
tensoring with it preserves all acyclic complexes of sheaves of modules, quasi-coherent or not.

## Main results

* `FurtherNotions.KFlatTuples.isKFlatQuasicoherent_iff_forall_acyclic`
-/

universe u

open CategoryTheory Opposite TopologicalSpace MonoidalCategory HomologicalComplex Limits
  TensorProduct

noncomputable section

namespace FurtherNotions.KFlatTuples

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

section Bifunctor

variable {C₁ C₂ D E : Type*} [Category C₁] [Category C₂] [Category D] [Category E]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [Preadditive E]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive] (G : D ⥤ E) [G.Additive]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
  [HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [HasMapBifunctor K L (FoamCat.postBifunctor F G) (ComplexShape.up ℤ)]
  [PreservesColimitsOfSize.{0, 0} G]

/-- A functor that preserves coproducts carries the composite of two complexes along a bifunctor to
the composite along the bifunctor followed by the functor. -/
instance isIso_mapBifunctorPostHom : IsIso (FoamCat.mapBifunctorPostHom F G K L) := by
  have (j : ℤ) : IsIso ((FoamCat.mapBifunctorPostHom F G K L).f j) := by
    let f := fun i : ↥((ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)) ⁻¹' {j}) ↦ (F.obj (K.X i.1.1)).obj (L.X i.1.2)
    have : HasCoproduct f := (show HasMapBifunctor K L F (ComplexShape.up ℤ) from inferInstance) j
    let hc := isColimitOfHasCoproductOfPreservesColimit G f
    let g : G.obj (∐ f) ⟶
        (mapBifunctor K L (FoamCat.postBifunctor F G) (ComplexShape.up ℤ)).X j :=
      Cofan.IsColimit.desc hc fun i ↦
        ιMapBifunctor K L (FoamCat.postBifunctor F G) (ComplexShape.up ℤ) i.1.1 i.1.2 j i.2
    refine ⟨g, mapBifunctor.hom_ext fun p q h ↦ ?_, Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_⟩
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
        (FoamCat.ι_mapBifunctorPostDesc F G K L p q j h)).trans ?_)
      exact (Cofan.IsColimit.fac hc _ ⟨(p, q), h⟩).trans (Category.comp_id _).symm
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (Cofan.IsColimit.fac hc _ i)).trans ?_)
      exact (FoamCat.ι_mapBifunctorPostDesc F G K L i.1.1 i.1.2 j i.2).trans
        (Category.comp_id _).symm
  exact HomologicalComplex.Hom.isIso_of_components _

end Bifunctor

variable {X : Scheme.{u}} (x : X)

/-- The tensor product of the stalks, as a bifunctor. -/
abbrev stalkTensor : X.Modules ⥤ X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  stalkModule x ⋙ curriedTensor _ ⋙ (Functor.whiskeringLeft _ _ _).obj (stalkModule x)

instance : (stalkTensor x).Additive where
  map_add {_ _ f g} := by ext Z; simp [stalkTensor]

instance (M : X.Modules) : ((stalkTensor x).obj M).Additive where
  map_add {_ _ f g} := by simp [stalkTensor]

theorem stalkMap_id (M : X.Modules) (a : stalkObj M x) : stalkMap (𝟙 M) x a = a :=
  congr($((stalkModule x).map_id M) a)

/-- The stalks of tensor products are the tensor products of the stalks, naturally. -/
def stalkTensorIso : stalkTensor x ≅ FoamCat.postBifunctor (tensorFunctor X) (stalkModule x) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun N => (LinearEquiv.ofBijective (stalkTensorMap M N x)
        (bijective_stalkTensorMap M N x)).toModuleIso)
      fun ψ => ModuleCat.MonoidalCategory.tensor_ext fun a b =>
        Eq.trans (congrArg (fun c => stalkTensorMap M _ x (c ⊗ₜ stalkMap ψ x b))
          (stalkMap_id x M a).symm) (stalkMap_stalkTensorMap (𝟙 M) ψ a b).symm)
    fun φ => NatTrans.ext <| funext fun N => ModuleCat.MonoidalCategory.tensor_ext fun a b =>
      Eq.trans (congrArg (fun c => stalkTensorMap _ N x (stalkMap φ x a ⊗ₜ c))
        (stalkMap_id x N b).symm) (stalkMap_stalkTensorMap φ (𝟙 N) a b).symm

instance : PreservesColimitsOfSize.{0, 0} (stalkModule x) :=
  (stalkSkyscraperAdjunction x).leftAdjoint_preservesColimits

/-- **The stalks of a tensor product of complexes are the tensor products of the stalks.** -/
def stalkTensorComplexIso (K L : CochainComplex X.Modules ℤ) :
    HomologicalComplex.tensorObj (((stalkModule x).mapHomologicalComplex _).obj K)
        (((stalkModule x).mapHomologicalComplex _).obj L) ≅
      ((stalkModule x).mapHomologicalComplex _).obj (tensorComplex K L) :=
  FoamCat.mapBifunctorIsoOfNatIso (ComplexShape.up ℤ) (stalkTensorIso x) K L ≪≫
    asIso (FoamCat.mapBifunctorPostHom (tensorFunctor X) (stalkModule x) K L)

/-- The stalks of a complex of skyscraper sheaves are the complex of modules. -/
def stalkSkyscraperComplexIso (L : CochainComplex (ModuleCat.{u} (X.presheaf.stalk x)) ℤ) :
    ((stalkModule x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((skyscraperFunctor x).mapHomologicalComplex _).obj L) ≅ L :=
  HomologicalComplex.Hom.isoOfComponents (fun n => asIso (stalkSkyscraperMap (L.X n)))
    fun i j _ => ((stalkSkyscraperAdjunction x).counit.naturality (L.d i j)).symm

/-- A complex of sheaves of modules is acyclic exactly if its stalks are. -/
theorem acyclic_iff_stalks (L : CochainComplex X.Modules ℤ) :
    L.Acyclic ↔ ∀ x, (((stalkModule x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic :=
  ⟨fun h x n => (exact_iff_stalkModule (L.sc n)).1 (h n) x,
    fun h n => (exact_iff_stalkModule (L.sc n)).2 fun x => h x n⟩

/-- Skyscraper sheaves of an acyclic complex form an acyclic complex. -/
theorem acyclic_skyscrapers {L : CochainComplex (ModuleCat.{u} (X.presheaf.stalk x)) ℤ}
    (hL : L.Acyclic) :
    (((skyscraperFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic :=
  fun n => exact_map_skyscraperFunctor (S := L.sc n) (hL n)

/-- **K-flatness against all sheaves of modules.**  A complex with quasi-coherent terms is K-flat
exactly if tensoring with it preserves all acyclic complexes of sheaves of modules. -/
theorem isKFlatQuasicoherent_iff_forall_acyclic {K : CochainComplex X.Modules ℤ}
    (hK : ∀ n, (K.X n).IsQuasicoherent) :
    isKFlatQuasicoherent X K ↔
      ∀ L : CochainComplex X.Modules ℤ, L.Acyclic → (tensorComplex K L).Acyclic := by
  rw [isKFlatQuasicoherent_iff_stalks hK]
  refine ⟨fun h L hL => (acyclic_iff_stalks _).2 fun x n => ?_, fun h x L _ hL n => ?_⟩
  · exact (h x _ ((acyclic_iff_stalks L).1 hL x) n).of_iso (stalkTensorComplexIso x K L)
  · let L' := ((skyscraperFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    have e := (acyclic_iff_stalks _).1 (h L' (acyclic_skyscrapers x hL)) x n
    refine (e.of_iso (stalkTensorComplexIso x K L').symm).of_iso ?_
    let F := (curriedTensor (ModuleCat.{u} (X.presheaf.stalk x))).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    exact HomologicalComplex₂.total.mapIso ((F.obj _).mapIso (stalkSkyscraperComplexIso x L)) _

end FurtherNotions.KFlatTuples

end
