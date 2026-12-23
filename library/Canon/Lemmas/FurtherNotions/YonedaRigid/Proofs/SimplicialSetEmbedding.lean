import Canon.Lemmas.FurtherNotions.YonedaRigid.ProductCategory
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.RigidificationAgreement

/-!
# The Yoneda embedding of a simplicial set

For a small simplicial set `K`, the Kan complexes `Sing |Map(X, Y)|` of maps in `ℭ[K]` give a
simplicial functor `ℭ[Kᵒᵖ × K] ⟶ ℭ[K]ᵒᵖ × ℭ[K] ⟶ Kan`.  It is adjoint to a map from `Kᵒᵖ × K` to
spaces, hence gives a map from `K` to its presheaves.  The maps naturally equivalent to this one are
exactly the Yoneda embeddings of `K`, those that come from an inner anodyne map to a small
infinity-category.

See more: Lurie, *Higher topos theory*, Section 5.1.3.

## Main definitions and results

* `FurtherNotions.YonedaRigid.singularMaps`: the simplicial functor `(X, Y) ↦ Sing |Map(X, Y)|`.
* `FurtherNotions.YonedaRigid.toOpProd`: the simplicial functor `ℭ[Kᵒᵖ × K] ⟶ ℭ[K]ᵒᵖ × ℭ[K]`.
* `FurtherNotions.YonedaRigid.rigidMaps`: the map `Kᵒᵖ × K ⟶ Spaces` that they give.
* `FurtherNotions.YonedaRigid.isSimplicialSetYonedaEmbedding_iff`
-/

universe v u w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve SSet
open MonoidalClosed (curry pre)
open InfinityCat hiding Kan
open InfinityFoundations

noncomputable section

namespace FurtherNotions.YonedaRigid

attribute [local instance] prodSimplicialCategory

section

variable {C D : Type (w + 1)} [Category.{w} C] [SimplicialCategory C] [Category.{w} D]
  [SimplicialCategory D] [∀ X Y : D, KanComplex (sHom X Y)] {S : SSet.{w + 1}}

/-- The spaces of maps between the values of a composite are the restricted ones. -/
theorem comp_curry_homOn_comp_pre {K : SSet.{w + 1}} (f : S ⟶ K) (v : K ⟶ SimplicialNerve D) :
    f ≫ curry (homOn v) ≫ (pre (opFunctor.map f)).app kanComplexNerve.{w} =
      curry (homOn (f ≫ v)) := by
  rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left, homOn, homOn,
    whisker_exchange_assoc, Functor.map_comp, comp_whiskerRight_assoc, whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The Yoneda embeddings of a small simplicial set are the maps equivalent to the one through a
free simplicial category. -/
theorem isSimplicialSetYonedaEmbedding_iff_of_isFree (hS : ∀ n, Small.{w} (S.obj n))
    {u : S ⟶ SimplicialNerve C} (hu : IsFree u) (φ : EnrichedFunctor SSet.{w} C D)
    (hφ : ∀ x y, HigherCat.IsWeakEquivalence (φ.map x y)) {y : S ⟶ presheaves.{w} S} :
    IsSimplicialSetYonedaEmbedding y ↔
      AreNaturallyEquivalent y (curry (homOn (u ≫ mapOfEnriched φ))) := by
  have : Quasicategory (SimplicialNerve D) := CoherentNerve.quasicategory_simplicialNerve
  have key {K : SSet.{w + 1}} [Quasicategory K] (hK : ∀ n, Small.{w} (K.obj n)) {f : S ⟶ K}
      (hf : innerAnodyneExtensions f) : ∃ F : K.op ⊗ K ⟶ kanComplexNerve.{w},
      IsClassifiedBySpaces K.twistedDiagonal F ∧
        f ≫ curry F ≫ (pre (opFunctor.map f)).app kanComplexNerve.{w} =
          curry (homOn (u ≫ mapOfEnriched φ)) := by
    have := hf _ (mem_innerFibrations (Limits.terminal.from (SimplicialNerve D)))
    have sq : CommSq (u ≫ mapOfEnriched φ) f (Limits.terminal.from (SimplicialNerve D))
      (Limits.terminal.from K) := ⟨Subsingleton.elim _ _⟩
    refine ⟨homOn sq.lift, isClassifiedBySpaces_of_isFree_of_innerAnodyne hf
      (fun _ _ => inferInstance) hu φ hφ sq.fac_left, ?_⟩
    rw [comp_curry_homOn_comp_pre, sq.fac_left]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨K, f, j, _, hK, hf, hj, hy⟩
    obtain ⟨F, hF, e⟩ := key hK hf
    exact e ▸ hy.trans ((((isYonedaEmbedding_iff hF).1 hj).comp_right _).comp_left f)
  · obtain ⟨K, f, _, hK, hf⟩ := FurtherTheory.exists_small_innerAnodyne_quasicategory S hS
    obtain ⟨F, hF, e⟩ := key hK hf
    exact ⟨K, f, curry F, ‹_›, hK, hf, isYonedaEmbedding_curry_iff.2 hF, e ▸ h⟩

end

/-- The simplicial functor that sends `(X, Y)` to the singular complex of the realisation of the
maps from `X` to `Y`. -/
def singularMaps (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    EnrichedFunctor SSet.{v} (Cᵒᵖ × C)
      (ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y) :=
  (opProdMap (toRealised C)).comp SSet.{v} (kanMaps (Realised C))

variable {K : SSet.{w}} (R : Rigidification K) (R' : Rigidification (K.op ⊗ K))

/-- The natural simplicial functor from `ℭ[Kᵒᵖ × K]` to `ℭ[K]ᵒᵖ × ℭ[K]`. -/
def toOpProd : EnrichedFunctor SSet.{w} R'.carrier (R.carrierᵒᵖ × R.carrier) :=
  R'.desc (((opFunctor.map R.unit ≫ (opNerveIso R.carrier).inv) ⊗ₘ R.unit) ≫
    nerveProd R.carrierᵒᵖ R.carrier)

/-- The map from `Kᵒᵖ × K` to spaces that is adjoint to the composite
`ℭ[Kᵒᵖ × K] ⟶ ℭ[K]ᵒᵖ × ℭ[K] ⟶ Kan`, where the second functor is `(X, Y) ↦ Sing |Map(X, Y)|`. -/
def rigidMaps : (uliftFunctor.{w + 1, w}.obj K).op ⊗ uliftFunctor.{w + 1, w}.obj K ⟶
    infinityCategoryOfSpaces.{w} :=
  (Ulift.tensorIso.{w + 1} K.op K).inv ≫
    toNerve R' ((toOpProd R R').comp SSet.{w} (singularMaps R.carrier))

/-- It is the map that gives the embedding through `ℭ[K]`. -/
theorem curry_rigidMaps : curry (rigidMaps R R') = rigidEmbedding R := by
  refine congrArg curry ?_
  ext d ⟨x, y⟩
  refine (congrArg (fun F : EnrichedFunctor SSet.{w} _ (R.carrierᵒᵖ × R.carrier) =>
    F.comp SSet.{w} (singularMaps R.carrier)) (R'.fac _ d (x.down, y.down))).trans ?_
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- **The Yoneda embedding of a small simplicial set.**  A map from `K` to its presheaves is a
Yoneda embedding if and only if it is naturally equivalent to the adjoint of the map
`Kᵒᵖ × K ⟶ Spaces` given by `ℭ[Kᵒᵖ × K] ⟶ ℭ[K]ᵒᵖ × ℭ[K] ⟶ Kan`. -/
theorem isSimplicialSetYonedaEmbedding_iff
    {y : uliftFunctor.{w + 1, w}.obj K ⟶ presheaves.{w} (uliftFunctor.{w + 1, w}.obj K)} :
    IsSimplicialSetYonedaEmbedding y ↔ AreNaturallyEquivalent y (curry (rigidMaps R R')) := by
  rw [curry_rigidMaps]
  exact isSimplicialSetYonedaEmbedding_iff_of_isFree
    (fun n => (Ulift.small_obj_iff.{w, w + 1, w} K n).2 inferInstance) (isFree_largeUnit R)
    (toRealised (Large R.carrier)) (isWeakEquivalence_toRealised_map _)

end FurtherNotions.YonedaRigid
