import Canon.Lemmas.CategoryTheory.FiberedCategory.CartesianAlong
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal

/-!
# Right adjoints of transport in the homotopy category

Let `p : X ⟶ N(P)` be an inner fibration and `t` a transport along `f : i ⟶ j`.  If the functor of
`t` has a right adjoint, its component followed by the counit is cartesian over `f` in the homotopy
category of `X`; if a square of fibres is right adjointable, the square of `P` preserves cartesian
arrows (compare Lurie, *Higher algebra*, Definition 4.7.4.13).

## Main results

* `InfinityCat.Transport.isCartesian_counit`: counits give cartesian arrows.
* `InfinityCat.IsRightAdjointableAlong.preservesCartesianAlong`: Beck–Chevalley squares preserve
  cartesian arrows.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]

namespace Transport

variable {i j : P} {f : i ⟶ j} (t : Transport p f)

/-- The component followed by the counit of a right adjoint is cartesian over the morphism. -/
theorem isCartesian_counit {H : fibreQCat p j ⟶ fibreQCat p i}
    (adj : Bicategory.Adjunction t.functor H) (x : (fibreQCat p j).obj _⦋0⦌) :
    (indexFunctor p).IsCartesian f
      (t.arrow (H.hom.app _ x) ≫ (fibreHo p j).map (TwoCells.app adj.counit x)) :=
  Functor.isCartesian_counit (G := HoCat.functor t.functor) (H := HoCat.functor H)
    (isFibreModel_fibreHo i) (isFibreModel_fibreHo j) t.arrowAt t.isStronglyCocartesian_arrowAt
    t.map_comp_arrowAt (TwoCells.homotopyAdjunction adj) (HomotopyCategory.mk x)

/-- If a transport has a right adjoint then every object over the target is the target of a
cartesian arrow. -/
theorem hasCartesianAlong {H : fibreQCat p j ⟶ fibreQCat p i}
    (adj : Bicategory.Adjunction t.functor H) : (indexFunctor p).HasCartesianAlong f :=
  fun c hc => by
  obtain ⟨x, rfl⟩ := exists_fibre_vertex_mk c hc
  exact ⟨_, _, t.isCartesian_counit adj x⟩

end Transport

/-- The components of the transpose along the counit. -/
theorem app_homEquiv₁ {A B E : SSet.QCat.{w}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) {g : A ⟶ E} {h : B ⟶ E} (γ : g ⟶ L ≫ h)
    (x : B.obj _⦋0⦌) :
    TwoCells.app (adj.homEquiv₁ γ) x =
      TwoCells.app γ (R.hom.app _ x) ≫ (HoCat.functor h).map (TwoCells.app adj.counit x) := by
  refine (congrArg (TwoCells.app · x) (adj.homEquiv₁_apply γ)).trans ?_
  refine (TwoCells.app_comp _ _ x).trans ((congrArg₂ (· ≫ ·) (TwoCells.app_whiskerLeft R γ x)
    ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·) (TwoCells.app_associator_inv R L h x)
      ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·)
        (TwoCells.app_whiskerRight adj.counit h x) (TwoCells.app_leftUnitor_hom h x)))))).trans ?_)
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))

/-- The components of the transpose along the unit. -/
theorem app_homEquiv₂ {A B E : SSet.QCat.{w}} {L : A ⟶ B} {R : B ⟶ A}
    (adj : Bicategory.Adjunction L R) {g : E ⟶ A} {h : E ⟶ B} (β : g ≫ L ⟶ h)
    (x : E.obj _⦋0⦌) :
    TwoCells.app (adj.homEquiv₂ β) x =
      TwoCells.app adj.unit (g.hom.app _ x) ≫ (HoCat.functor R).map (TwoCells.app β x) := by
  refine (congrArg (TwoCells.app · x) (adj.homEquiv₂_apply β)).trans ?_
  refine (TwoCells.app_comp _ _ x).trans ((congrArg₂ (· ≫ ·) (TwoCells.app_rightUnitor_inv g x)
    ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·) (TwoCells.app_whiskerLeft g adj.unit x)
      ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·) (TwoCells.app_associator_inv g L R x)
        (TwoCells.app_whiskerRight β R x)))))).trans ?_)
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The mate of a 2-cell towards right adjoints, read at a vertex: its transpose. -/
theorem app_mate_counit {A B A' B' : SSet.QCat.{w}} {G : A ⟶ B} {H : B ⟶ A} {G' : A' ⟶ B'}
    {H' : B' ⟶ A'} {U : A ⟶ A'} {V : B ⟶ B'} (adj : Bicategory.Adjunction G H)
    (adj' : Bicategory.Adjunction G' H') (β : U ≫ G' ⟶ G ≫ V) (x : B.obj _⦋0⦌) :
    (HoCat.functor G').map (TwoCells.app (Bicategory.mateEquiv adj adj' β) x) ≫
        TwoCells.app adj'.counit (V.hom.app _ x) =
      TwoCells.app β (H.hom.app _ x) ≫ (HoCat.functor V).map (TwoCells.app adj.counit x) := by
  let θ : U ⟶ G ≫ V ≫ H' := adj'.homEquiv₂ β ≫ (Bicategory.associator _ _ _).hom
  have hθ : ∀ y, TwoCells.app θ y =
      TwoCells.app adj'.unit (U.hom.app _ y) ≫ (HoCat.functor H').map (TwoCells.app β y) :=
    fun y => (TwoCells.app_comp _ _ y).trans ((congrArg₂ (· ≫ ·) (app_homEquiv₂ adj' β y)
      (TwoCells.app_associator_hom G V H' y)).trans (Category.comp_id _))
  have hm : TwoCells.app (Bicategory.mateEquiv adj adj' β) x =
      TwoCells.app θ (H.hom.app _ x) ≫
        (HoCat.functor H').map ((HoCat.functor V).map (TwoCells.app adj.counit x)) := by
    rw [(Bicategory.mateEquiv_eq_iff adj adj' β (adj.homEquiv₁ θ)).2 (Equiv.symm_apply_apply _ _)]
    exact (app_homEquiv₁ adj θ x).trans (congrArg (_ ≫ ·) (TwoCells.functor_comp_map V H' _))
  let A' := TwoCells.homotopyAdjunction adj'
  have key : TwoCells.app (Bicategory.mateEquiv adj adj' β) x =
      A'.homEquiv (HomotopyCategory.mk (U.hom.app _ (H.hom.app _ x))) _
        (TwoCells.app β (H.hom.app _ x) ≫ (HoCat.functor V).map (TwoCells.app adj.counit x)) := by
    refine Eq.trans ?_ (TwoCells.homotopyAdjunction_homEquiv adj' _ _ _).symm
    refine (hm.trans (congrArg (· ≫ _) (hθ _))).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) ((HoCat.functor H').map_comp _ _).symm
  refine Eq.trans ?_ ((A'.homEquiv _ _).symm_apply_apply _)
  exact (congrArg (fun z => (HoCat.functor G').map z ≫ _) key).trans (A'.homEquiv_counit _ _ _).symm

variable {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}

/-- An invertible mate towards right adjoints, read at an object. -/
theorem exists_mate_iso_counit {G : Transport p top} {U : Transport p left} {V : Transport p right}
    {G' : Transport p bottom} (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor)
    {H : fibreQCat p j ⟶ fibreQCat p i} {H' : fibreQCat p l ⟶ fibreQCat p k}
    (adj : Bicategory.Adjunction G.functor H) (adj' : Bicategory.Adjunction G'.functor H')
    (h : IsIso (Bicategory.mateEquiv adj adj' α.inv))
    (x : ((truncation 2).obj (fibreQCat p j).obj).HomotopyCategory) :
    ∃ m : (HoCat.functor U.functor).obj ((HoCat.functor H).obj x) ≅
        (HoCat.functor H').obj ((HoCat.functor V.functor).obj x),
      (HoCat.functor G'.functor).map m.hom ≫
          (TwoCells.homotopyAdjunction adj').counit.app ((HoCat.functor V.functor).obj x) =
        (squareIsoAt α ((HoCat.functor H).obj x)).inv ≫
          (HoCat.functor V.functor).map ((TwoCells.homotopyAdjunction adj).counit.app x) := by
  have := @TwoCells.isIso_app _ _ _ _ (Bicategory.mateEquiv adj adj' α.inv) h x.as.as
  refine ⟨@asIso _ _ _ _ (TwoCells.app (Bicategory.mateEquiv adj adj' α.inv) x.as.as) this,
    (app_mate_counit adj adj' α.inv x.as.as).trans (congrArg (· ≫ _) ?_)⟩
  refine (Iso.hom_comp_eq_id _).1 ?_
  exact (TwoCells.app_comp α.hom α.inv _).symm.trans
    ((congrArg (TwoCells.app · _) α.hom_inv_id).trans (TwoCells.app_id _ _))

/-- A right adjointable square of fibres comes from a square of the base that preserves cartesian
arrows. -/
theorem IsRightAdjointableAlong.preservesCartesianAlong
    (h : IsRightAdjointableAlong p top left right bottom) :
    (indexFunctor p).PreservesCartesianAlong top left right bottom := by
  obtain ⟨G, U, V, G', α, hα, H, H', adj, adj', hiso⟩ := h
  exact Functor.preservesCartesianAlong_of_mate
    (isFibreModel_fibreHo i) (isFibreModel_fibreHo j) (isFibreModel_fibreHo k)
    (isFibreModel_fibreHo l) G.arrowAt G.isStronglyCocartesian_arrowAt G.map_comp_arrowAt
    G'.arrowAt G'.isStronglyCocartesian_arrowAt G'.map_comp_arrowAt
    U.arrowAt U.isStronglyCocartesian_arrowAt V.arrowAt V.isStronglyCocartesian_arrowAt
    V.map_comp_arrowAt (squareIsoAt α) hα.arrowAt_comp (TwoCells.homotopyAdjunction adj)
    (TwoCells.homotopyAdjunction adj') (exists_mate_iso_counit α adj adj' hiso)

/-- Right adjointability along a square gives cartesian arrows along its top. -/
theorem IsRightAdjointableAlong.hasCartesianAlong
    (h : IsRightAdjointableAlong p top left right bottom) :
    (indexFunctor p).HasCartesianAlong top := by
  obtain ⟨G, U, V, G', α, -, H, H', adj, -, -⟩ := h
  exact G.hasCartesianAlong adj

end InfinityCat
