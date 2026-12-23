import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Lemmas.Links3.Proofs.InfinityCat.NerveSections
import Canon.Lemmas.Links3.Proofs.InfinityCat.RelativeNerve
import Canon.Lemmas.Links3.Proofs.InfinityCat.UnderlyingTensors
import Canon.Lemmas.SatakeTheory.NerveCartesian
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.ChiralHomology
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Published3.InfinityCat.TensorDiagram
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The discs diagram of an algebra over the little discs

The proofs write a symmetric monoidal quasicategory as a diagram on Segal's category and an algebra
over the little discs as a section of its relative nerve. The discs diagram of the algebra on a
framed manifold pushes the values of the section forward along the folds. The folds form a natural
transformation on the maps that send only the base point to the base point, so the discs diagram
is officially the diagram of the tensor products of the families of values.

## Main definitions

* `Published3.Links.DiscsDiagram.pushAlong`: pushing the simplices of a relative nerve along a
  natural transformation.
* `Published3.Links.DiscsDiagram.underlyingIso`: the underlying quasicategory.

## Main results

* `Published3.Links.DiscsDiagram.isCoCartesianEdge_gammaBase_iff`
* `Published3.Links.DiscsDiagram.isTensorDiagram_discsDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open Canon (SegalGamma relativeNerve)
open Canon.RelativeNerve (Simplex fibreIncl fibreIncl_toFibre IsCocartesianEdge sectionEquiv)

namespace Published3.Links.DiscsDiagram

section Push

variable {I J : Type} [SmallCategory I] [SmallCategory J] {G G' : J ⥤ I} (β : G ⟶ G')
  (F : I ⥤ SSet.{u})

/-- A natural transformation as a functor on the product with the interval. -/
abbrev path : Fin 2 × J ⥤ I := Functor.uncurry.obj (ComposableArrows.mk₁ β)

/-- The arrow along the interval at an object. -/
abbrev step (t : Fin 2) (x : J) : ((0 : Fin 2), x) ⟶ (t, x) := (homOfLE (Fin.zero_le t), 𝟙 x)

theorem step_naturality {t t' : Fin 2} (h : t ⟶ t') {x y : J} (f : x ⟶ y) :
    (path β).map (step t x) ≫ (path β).map ((h, f) : (t, x) ⟶ (t', y)) =
      G.map f ≫ (path β).map (step t' y) :=
  calc
    _ = (path β).map (step t x ≫ (h, f)) := ((path β).map_comp _ _).symm
    _ = (path β).map (((𝟙 0, f) : ((0 : Fin 2), x) ⟶ (0, y)) ≫ step t' y) :=
      congrArg _ (Prod.ext (Subsingleton.elim _ _)
        ((Category.id_comp f).trans (Category.comp_id f).symm))
    _ = _ := ((path β).map_comp _ _).trans (congrArg (· ≫ _) (Category.id_comp (G.map f)))

/-- Pushing the simplices of a relative nerve along a natural transformation of the chains. -/
def pushAlong : relativeNerve (G ⋙ F) ⊗ Δ[1] ⟶ relativeNerve F where
  app m := ↾fun z =>
    { base := (stdSimplex.asOrderHom z.2).monotone.functor.prod' z.1.base ⋙ path β
      fibre := fun j => (F.map ((path β).map (step (stdSimplex.asOrderHom z.2 j)
        (z.1.base.obj j)))).app _ (z.1.fibre j)
      compat := fun i j h => by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _).symm.trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg F.map
          (step_naturality β _ _)) _) _).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _).trans ?_
        refine (congrArg _ (z.1.compat i j h)).trans ?_
        exact NatTrans.naturality_apply (F.map _) (Canon.RelativeNerve.initialIncl h).op _ }
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z => by
    refine Simplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun j => ?_)
      exact NatTrans.naturality_apply (F.map _) (Canon.RelativeNerve.initialRestrict g.unop j).op _

end Push

section Wide

variable {I : Type} [SmallCategory I] {W : MorphismProperty I} [W.IsMultiplicative]
  {F : I ⥤ SSet.{u}}

/-- A simplex of a relative nerve over a chain in a wide subcategory. -/
def wideSimplex {m : ℕ} (s : Simplex F m) (h : ∀ i j (f : i ⟶ j), W (s.base.map f)) :
    Simplex (wideSubcategoryInclusion W ⋙ F) m where
  base :=
    { obj := fun i => ⟨s.base.obj i⟩
      map := fun f => ⟨s.base.map f, h _ _ f⟩
      map_id := fun i => WideSubcategory.hom_ext _ (s.base.map_id i)
      map_comp := fun f g => WideSubcategory.hom_ext _ (s.base.map_comp f g) }
  fibre := s.fibre
  compat := s.compat

variable {K : SSet.{u}} (σ : K ⟶ relativeNerve F)
  (h : ∀ m (x : K.obj m) i j (f : i ⟶ j), W ((σ.app m x).base.map f))

/-- A map to a relative nerve over chains in a wide subcategory. -/
def toWide : K ⟶ relativeNerve (wideSubcategoryInclusion W ⋙ F) where
  app m := ↾fun x => wideSimplex (σ.app m x) (h m x)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x => by
    have key : ∀ (s t : Simplex F m'.unop.len) (_ : s = t)
        (hs : ∀ i j (f : i ⟶ j), W (s.base.map f)) (ht : ∀ i j (f : i ⟶ j), W (t.base.map f)),
        wideSimplex s hs = wideSimplex t ht := by
      rintro s _ rfl _ _
      rfl
    exact key _ _ (NatTrans.naturality_apply σ g x) (h m' _) fun i j f => h m x _ _ _

variable {c : I} (β : wideSubcategoryInclusion W ⟶ (Functor.const _).obj c)

/-- Pushing a map to a relative nerve along a natural transformation starts at the map. -/
theorem ι₀_pushAlong : ι₀ ≫ toWide σ h ▷ Δ[1] ≫ pushAlong β F = σ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Simplex.ext (CategoryTheory.Functor.hext (fun _ => rfl) fun i j f =>
    heq_of_eq (Category.id_comp _)) (heq_of_eq (funext fun j => ?_))
  show (F.map (𝟙 _ ≫ 𝟙 _)).app _ ((σ.app m x).fibre j) = _
  rw [Category.comp_id, F.map_id]
  rfl

/-- It ends at the map of the last values, pushed forward. -/
theorem ι₁_pushAlong (D : K ⟶ F.obj c) (hD : ∀ m (x : K.obj m), D.app m x =
    (F.map (β.app ⟨(σ.app m x).base.obj (Fin.last _)⟩)).app m
      ((σ.app m x).fibre (Fin.last _))) :
    ι₁ ≫ toWide σ h ▷ Δ[1] ≫ pushAlong β F = D ≫ fibreIncl F c := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have hb : Simplex.base ((ι₁ ≫ toWide σ h ▷ Δ[1] ≫ pushAlong β F).app m x) =
      (Functor.const _).obj c :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (Category.comp_id (𝟙 c))
  refine (fibreIncl_toFibre c _ hb).symm.trans (congrArg ((fibreIncl F c).app m) ?_)
  show (F.map (𝟙 c)).app _ ((F.map (β.app _ ≫ 𝟙 c)).app _
    ((σ.app m x).fibre (Fin.last _))) = D.app m x
  rw [F.map_id]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg F.map
    (Category.comp_id (β.app _))) _) _).trans (hD m x).symm

/-- Its components are coCartesian. -/
theorem isCocartesianEdge_pushAlong (k : K _⦋0⦌) : IsCocartesianEdge
    ((toWide σ h ▷ Δ[1] ≫ pushAlong β F).app _ (K.σ 0 k, Rectification.unitEdge)) := by
  have key : ∀ s : Simplex F 1, s = (σ.app _ k : Simplex F 0).pull (SimplexCategory.σ 0) →
      IsEquivalenceEdge_o (Edge.mk' (show (F.obj (s.base.obj 1)) _⦋1⦌ from s.fibre 1)) := by
    rintro _ rfl
    refine isEquivalenceEdge_of_edge_eq (e := Edge.id ((σ.app _ k : Simplex F 0).fibre 0))
      ?_ ⟨Edge.InvStruct.invStructId _⟩
    exact congrArg (fun φ => (F.obj _).map (Quiver.Hom.op φ) _)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact isEquivalenceEdge_mk'_app (key _ (NatTrans.naturality_apply σ _ k)) (F.map _)

end Wide

/-- The last component of the simplex of the relative nerve that a section gives. -/
theorem fibre_last {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I}
    {F : I ⥤ SSet.{u}} (s : Canon.NerveSection p F) {m : SimplexCategoryᵒᵖ} (y : X.obj m) :
    Simplex.fibre ((sectionEquiv s).1.app m ⟨y⟩) (Fin.last m.unop.len) = s.app y := by
  refine (Canon.RelativeNerve.transport_app s (X.map_id_apply m y) _ rfl).trans ?_
  rw [eqToHom_refl, F.map_id]
  rfl

section Official

open UnderlyingTensors (gammaBase)
open Canon (SymmetricMonoidalQuasicategory DiscAlgebra FramedSubmanifold)
open Canon.SegalGamma (sumMap comp_sumMap)

/-- The maps of finite pointed sets that send only the base point to the base point. -/
def active : MorphismProperty SegalGamma := fun X _ f => ∀ i : Fin X.card, f.toFun i ≠ none

instance : active.IsMultiplicative where
  id_mem _ i := Option.some_ne_none i
  comp_mem f g hf hg i := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    show (f.toFun i).bind g.toFun ≠ none
    rw [hj]
    exact hg j

/-- The maps onto one point form a natural transformation on these maps. -/
def fold : wideSubcategoryInclusion active ⟶ (Functor.const _).obj (SegalGamma.mk 1) where
  app X := sumMap X.obj.card
  naturality _ _ f := comp_sumMap f.hom f.property

/-- The chains of pointed maps in the two forms of the category of finite pointed sets. -/
def chainIso : NFin.{u} ≅ nerve (AsSmall.{u} SegalGamma) where
  hom := { app := fun _ => ↾fun c : ComposableArrows FinPtd.{u} _ =>
    (c ⋙ FinPtd.toSegal ⋙ AsSmall.up : ComposableArrows _ _) }
  inv := { app := fun _ => ↾fun c : ComposableArrows (AsSmall.{u} SegalGamma) _ =>
    (c ⋙ AsSmall.down ⋙ FinPtd.ofSegal : ComposableArrows FinPtd.{u} _) }

/-- The coCartesian edges of the proofs are the official ones. -/
theorem isCoCartesianEdge_gammaBase_iff {F : SegalGamma ⥤ SSet.{u}}
    (hF : ∀ X, Quasicategory (F.obj X)) (e : (relativeNerve F) _⦋1⦌) :
    IsCoCartesianEdge (gammaBase F) e ↔ IsCocartesianEdge e :=
  (SatakeTheory.isCoCartesianEdge_iff_of_iso (q := gammaBase F)
    (p := Export.relativeNerve.proj (NerveSection.smallDiagram F))
    (NerveSection.smallIso F ≪≫ RelativeNerves.relativeNerveIso (NerveSection.smallDiagram F))
      chainIso rfl e).symm.trans
    (RelativeNerves.isCocartesianEdge_iff (fun _ => hF _)
      ((NerveSection.smallIso F).hom.app _ e)).symm

/-- The simplices of the official underlying quasicategory lie over the set with one point. -/
theorem base_underlying {F : SegalGamma ⥤ SSet.{u}} {m : SimplexCategoryᵒᵖ}
    (x : (underlying (gammaBase F) : SSet.{u}).obj m) :
    Simplex.base x.1 = (Functor.const _).obj (SegalGamma.mk 1) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibre_ι_comp (gammaBase F) (NFin.pt 1)) m) x
  exact congrArg (fun c : ComposableArrows FinPtd.{u} m.unop.len => c ⋙ FinPtd.toSegal) h

/-- The underlying quasicategory is the official one. -/
def underlyingIso (S : SymmetricMonoidalQuasicategory.{u}) :
    S.underlying ≅ (underlying (gammaBase S.diagram) : SSet.{u}) where
  hom := Subcomplex.lift (fibreIncl S.diagram (SegalGamma.mk 1)) (range_le_fibre _ _ _ rfl)
  inv := Canon.RelativeNerve.valueMap (underlying (gammaBase S.diagram)).ι _ fun _ =>
    base_underlying
  hom_inv_id := NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => by
    show (S.diagram.map (𝟙 _)).app m ((S.diagram.obj _).map (𝟙 m) x) = x
    simp)
  inv_hom_id := NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (fibreIncl_toFibre _ x.1 (base_underlying x)))

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : SymmetricMonoidalQuasicategory.{u}}

/-- **The discs diagram.** The diagram on the discs in a framed manifold that the proofs form from
an algebra over the little discs is officially the diagram of the tensor products of the families
that the algebra attaches to the families of discs. -/
theorem isTensorDiagram_discsDiagram (A : DiscAlgebra n S) (M : FramedSubmanifold n E) :
    IsTensorDiagram (gammaBase S.diagram)
      (SSet.uliftFunctor.{u, 0}.map (Canon.DiscCone.forgetToLittleDiscs M) ≫
        (sectionEquiv A.toSection).1)
      (A.discsDiagram M ≫ (underlyingIso S).hom) := by
  have h := fun m (x : (SSet.uliftFunctor.{u, 0}.obj (Canon.discsOver M)).obj m) i j (f : i ⟶ j) =>
    Canon.DiscCone.chain_map_ne_none x.down f
  refine ⟨toWide (W := active) _ h ▷ Δ[1] ≫ pushAlong fold S.diagram, ι₀_pushAlong _ h fold,
    ι₁_pushAlong _ h fold _ fun m x => ?_, fun k => ⟨?_, ?_⟩⟩
  · exact congrArg ((S.diagram.map _).app m) (fibre_last A.toSection _).symm
  · rw [Rectification.component_eq]
    exact (isCoCartesianEdge_gammaBase_iff S.isQuasicategory _).2
      (isCocartesianEdge_pushAlong _ h fold k)
  · rw [Rectification.component_eq]
    exact ⟨_, ComposableArrows.ext₁ rfl rfl (funext fun i => rfl)⟩

end Official

end Published3.Links.DiscsDiagram
