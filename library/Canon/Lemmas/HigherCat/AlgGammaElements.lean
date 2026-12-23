import Canon.HigherCat.AlgGamma
import Canon.Lemmas.HigherCat.AlgUpleElements
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.DeltaPowerNatural

/-!
# The `Γ`-object of composite algebras of a category of elements

Let `G` be a functor from pointed finite sets to sets.  The powers of the nerve of its category
of elements are the nerves of the categories of elements of the functors
`I ↦ G(⟨m⟩ ∧ cells of I)` on the opposite of `Δⁿ`.  So the `Γ`-object of composite algebras
has the discrete levels `(⟨m⟩, I, [j]) ↦ G(⟨m⟩ ∧ cells of I)`, whenever these nerves are
infinity-categories with `n` compatible tensor products and good relative tensor products.

## Main definitions and results

* `HigherCat.elementsGamma G n`: the functor `⟨m⟩ ↦ ((I, [j]) ↦ G(⟨m⟩ ∧ cells of I))`, with
  discrete spaces.
* `HigherCat.isAlgGamma_elementsGamma`: it is the `Γ`-object of composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

/-- The embeddings of the levels are natural in the functor: a natural transformation from `F`
to `F'` carries the constant chain at the algebra of an element to the constant chain at the
algebra of its image. -/
theorem elementsEmbedding_naturality {n : ℕ} {F F' : (DeltaN.{u} n)ᵒᵖ ⥤ Type u} (α : F ⟶ F') :
    elementsEmbedding F ≫ (algAmbient n).map (nerveMap (NatTrans.mapElements α)) =
      Functor.whiskerRight (elementsLevelsMap α) discrete ≫ elementsEmbedding F' := by
  ext K : 2
  refine discrete_source_hom_ext fun c => ?_
  have h1 : (((algAmbient n).map (nerveMap (NatTrans.mapElements α))).app K).app (op ⦋0⦌)
      (elementsVertex F K.unop c) = elementsVertex F' K.unop (α.app _ c) := by
    have h0 : (((algAmbient n).map (nerveMap (NatTrans.mapElements α))).app K).app (op ⦋0⦌)
        (elementsVertex F K.unop c) =
        homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
            (elementsAlg F ((initFunctor n).obj K.unop) c)) ≫
          (ihom (NDelta.over.{u} ((initFunctor n).obj K.unop))).map
            (nerveMap (NatTrans.mapElements α))) := rfl
    refine h0.trans (congrArg (homVertexEquiv _ _) ?_)
    rw [const_comp]
    exact congrArg SSet.const ((homVertexEquiv_comp _ _).symm.trans
      (congrArg (homVertexEquiv _ _) (elementsAlg_comp_mapElements F _ c α)))
  exact (congrArg ((((algAmbient n).map (nerveMap (NatTrans.mapElements α))).app K).app
      (op ⦋0⦌)) (discreteVertexMap_app_zero _ _)).trans
    (h1.trans (discreteVertexMap_app_zero _ _).symm)

variable (G : FinPtd.{u} ⥤ Type u) (n : ℕ)

/-- The functor from Segal's category `Γ` to `(n + 1)`-uple simplicial spaces that sends `⟨m⟩`
to the levels `(I, [j]) ↦ G(⟨m⟩ ∧ cells of I)`, with discrete spaces, and a map of `Γ` to the
map induced by `G`. -/
def elementsGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  FinPtd.ofGamma.{u} ⋙ Functor.curry.obj FinPtd.smash.{u} ⋙
    (Functor.whiskeringLeft _ _ _).obj (DeltaN.cut.{u} n) ⋙
    (Functor.whiskeringRight _ _ _).obj G ⋙
    (Functor.whiskeringLeft _ _ _).obj (initFunctor n ⋙ DeltaN.lift.{u} n).op ⋙
    (Functor.whiskeringRight _ _ _).obj discrete

/-- The value at `⟨m⟩` consists of the levels of the functor `I ↦ G(⟨m⟩ ∧ cells of I)`. -/
theorem elementsGamma_obj (m : SegalGamma) :
    (elementsGamma G n).obj m =
      elementsLevels (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)) ⋙ discrete := rfl

/-- The map induced by a map of `Γ` is given, level by level, by the maps of `G`. -/
theorem elementsGamma_map {m m' : SegalGamma} (f : m ⟶ m') :
    (elementsGamma G n).map f =
      Functor.whiskerRight (elementsLevelsMap (powerFunctorMap G n f)) discrete := rfl

/-- The embeddings of the levels into the spaces of all maps to the simplicial sets containing
the powers commute with the maps induced by a map of `Γ`. -/
theorem elementsGammaEmbedding_aux {m m' : SegalGamma} (f : m ⟶ m') :
    Functor.whiskerRight (elementsLevelsMap (powerFunctorMap G n f)) discrete ≫
      elementsEmbedding (powerFunctor G n (FinPtd.ofGamma.{u}.obj m')) ≫
        (algAmbient n).map (toPower G n m' ≫ (deltaPower (elementsProj G) n m').ι) =
    (elementsEmbedding (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)) ≫
        (algAmbient n).map (toPower G n m ≫ (deltaPower (elementsProj G) n m).ι)) ≫
      (algAmbient n).map
        ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (nerve G.Elements) ▷
          NDelta.{u} n) := by
  have h2 : nerveMap (NatTrans.mapElements (powerFunctorMap G n f)) ≫ toPower G n m' ≫
      (deltaPower (elementsProj G) n m').ι = (toPower G n m ≫
        (deltaPower (elementsProj G) n m).ι) ≫
      (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (nerve G.Elements) ▷ NDelta.{u} n := by
    rw [← Category.assoc, ← toPower_deltaPowerMap, Category.assoc, deltaPowerMap_ι,
      Category.assoc]
  rw [← Category.assoc, ← elementsEmbedding_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, h2]

/-- The natural map from the levels `(⟨m⟩, I, [j]) ↦ G(⟨m⟩ ∧ cells of I)` to the `Γ`-object of
all maps into the simplicial sets containing the powers of the nerve of the category of
elements of `G`: an element goes to the constant chain at its algebra, regarded in the
power. -/
noncomputable def elementsGammaEmbedding :
    elementsGamma G n ⟶ gammaAmbient (nerve G.Elements) n where
  app m := elementsEmbedding (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)) ≫
    (algAmbient n).map (toPower G n m ≫ (deltaPower (elementsProj G) n m).ι)
  naturality _ _ f := elementsGammaEmbedding_aux G n f

/-- Let `G` be a functor from pointed finite sets to sets such that, for every `m`, the nerve
of the category of elements of `I ↦ G(⟨m⟩ ∧ cells of I)` is an infinity-category with `n`
compatible tensor products and good relative tensor products.  Then the functor
`⟨m⟩ ↦ ((I, [j]) ↦ G(⟨m⟩ ∧ cells of I))`, with discrete spaces, is the `Γ`-object of composite
algebras of the nerve of the category of elements of `G`. -/
theorem isAlgGamma_elementsGamma
    (hF : ∀ m : SegalGamma, IsDeltaMonoidal n
      (elementsDeltaProj (powerFunctor G n (FinPtd.ofGamma.{u}.obj m))))
    (hg : ∀ (m : SegalGamma) (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (elementsDeltaProj (powerFunctor G n (FinPtd.ofGamma.{u}.obj m))) k r →
        HasGoodRelativeTensorProducts r) :
    IsAlgGamma (elementsProj G) n (elementsGamma G n) := by
  refine ⟨elementsGammaEmbedding G n, fun m K => ?_⟩
  have h3 : IsAlgEmbedding (deltaPower.proj (elementsProj G) n m)
      (elementsEmbedding (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)) ≫
        (algAmbient n).map (toPower G n m)) :=
    (isAlgEmbedding_elementsEmbedding _ (hF m) (hg m)).comp_iso_over
      (deltaPowerElementsIso G n m).symm (toPower_proj G n m)
  obtain ⟨hm, hr⟩ := h3 K
  have hmono := mono_algAmbient_map_app (deltaPower (elementsProj G) n m).ι (op K)
  have h1K : ((elementsGammaEmbedding G n).app m).app (op K) =
      (elementsEmbedding (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)) ≫
        (algAmbient n).map (toPower G n m)).app (op K) ≫
      ((algAmbient n).map (deltaPower (elementsProj G) n m).ι).app (op K) := by
    change (elementsEmbedding (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)) ≫
      (algAmbient n).map (toPower G n m ≫ (deltaPower (elementsProj G) n m).ι)).app (op K) = _
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  rw [h1K]
  exact ⟨@mono_comp _ _ _ _ _ _ hm _ hmono, (Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S
      (((algAmbient n).map (deltaPower (elementsProj G) n m).ι).app (op K))) hr)⟩

end HigherCat
