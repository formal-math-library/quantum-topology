import Canon.InfinityCat.AdjointableFamily
import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# Adjoints of transport in the homotopy category

Let `p : X ⟶ N(P)` be an inner fibration and `t` a transport along `f : i ⟶ j`.  In the homotopy
category of `X`, over `P`, the component of the transformation of `t` at a vertex is cocartesian
over `f`.  If the functor of `t` has a left adjoint, the unit and that component form pairs
universal along `f`; if a square of fibres is left adjointable, the square of `P` preserves
universal pairs (compare Lurie, *Higher algebra*, Definition 4.7.4.13).

## Main results

* `InfinityCat.Transport.isUniversalAlong_unit`: the units are universal.
* `InfinityCat.IsLeftAdjointableAlong.preservesUniversalAlong`: Beck–Chevalley squares preserve
  universal pairs.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} (p : X ⟶ nerve P) [InnerFibration p]

/-- A coCartesian fibration over a nerve gives an opfibration of homotopy categories. -/
theorem hasCocartesianLifts_indexFunctor (hp : IsCoCartesianFibration p) :
    (indexFunctor p).HasCocartesianLifts :=
  have := quasicategory_of_innerFibration p
  fun a _ f => hp.exists_isStronglyCocartesian a f

/-- The functor from the homotopy category of a fibre to that of the total simplicial set. -/
noncomputable abbrev fibreHo (a : P) :
    ((truncation 2).obj (fibreQCat p a).obj).HomotopyCategory ⥤
      ((truncation 2).obj (totalQCat p).obj).HomotopyCategory :=
  HoCat.functor (fibreInclusion p a)

variable {p}

/-- A morphism of the homotopy category of a fibre lies over the identity. -/
theorem isHomLift_fibreHo_map {a : P} {x y : (fibreQCat p a).obj _⦋0⦌}
    (m : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat p a).obj) x ⟶
      HomotopyCategory.mk y) :
    (indexFunctor p).IsHomLift (𝟙 a) ((fibreHo p a).map m) := by
  have : Quasicategory (fibreQCat p a).obj := (fibreQCat p a).property
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine isHomLift_of_arrowMk_eq ?_
  erw [Truncated.mapHomotopyCategory_homMk]
  refine (arrowMk_map_fibre_edge p (nerveEquiv.symm a) e).trans ?_
  rw [Equiv.apply_symm_apply]

/-- A morphism over an identity between vertices of a fibre comes from the fibre. -/
theorem exists_fibreHo_map_eq {a : P} {x y : (fibreQCat p a).obj _⦋0⦌}
    (ψ : HomotopyCategory.mk (V := (truncation 2).obj X) x.1 ⟶ HomotopyCategory.mk y.1)
    [(indexFunctor p).IsHomLift (𝟙 a) ψ] :
    ∃ m, (fibreHo p a).map (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) m = ψ := by
  have := quasicategory_of_innerFibration p
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ψ
  have : (indexFunctor p).IsHomLift (𝟙 (nerveEquiv (nerveEquiv.symm a)))
      (HomotopyCategory.homMk e.toTruncated) := by
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨e', he'⟩ := exists_fibre_edge p (nerveEquiv.symm a) (x := x) (y := y) e
  refine ⟨HomotopyCategory.homMk e'.toTruncated, ?_⟩
  erw [Truncated.mapHomotopyCategory_homMk]
  exact congrArg (fun z => HomotopyCategory.homMk (Edge.toTruncated z)) he'

/-- The homotopy category of a fibre is faithful in that of the total simplicial set. -/
theorem fibreHo_map_injective {a : P} {x y : (fibreQCat p a).obj _⦋0⦌}
    {m m' : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat p a).obj) x ⟶
      HomotopyCategory.mk y} (h : (fibreHo p a).map m = (fibreHo p a).map m') : m = m' := by
  have := quasicategory_of_innerFibration p
  have : Quasicategory (fibreQCat p a).obj := (fibreQCat p a).property
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
  erw [Truncated.mapHomotopyCategory_homMk, Truncated.mapHomotopyCategory_homMk] at h
  exact homMk_eq_of_map_fibre_ι p (nerveEquiv.symm a) e e' h

/-- Every object over `a` is a vertex of the fibre. -/
theorem exists_fibre_vertex_mk {a : P} (c : ((truncation 2).obj X).HomotopyCategory)
    (hc : (indexFunctor p).obj c = a) :
    ∃ x : (fibreQCat p a).obj _⦋0⦌, c = HomotopyCategory.mk x.1 := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective c
  exact ⟨⟨x, (vertex_mem_fibre_iff p _ x).2
    (nerveEquiv.injective (hc.trans (Equiv.apply_symm_apply _ _).symm))⟩, rfl⟩

/-- The homotopy category of a fibre is a fibre of the homotopy category. -/
theorem isFibreModel_fibreHo (a : P) :
    (indexFunctor p).IsFibreModel a (fibreHo p a) where
  isHomLift {x y} m := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    exact isHomLift_fibreHo_map m
  exists_map_eq {x y} ψ hψ := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    exact @exists_fibreHo_map_eq _ _ _ p _ a x y ψ hψ
  map_injective {x y m m'} h := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    exact fibreHo_map_injective h
  exists_obj_eq c hc := by
    obtain ⟨x, hx⟩ := exists_fibre_vertex_mk c hc
    exact ⟨HomotopyCategory.mk x, hx⟩

namespace Transport

variable {i j : P} {f : i ⟶ j} (t : Transport p f)

/-- The component of the transformation of a transport at a vertex of the fibre. -/
noncomputable def arrow (x : (fibreQCat p i).obj _⦋0⦌) :
    HomotopyCategory.mk (V := (truncation 2).obj X) x.1 ⟶
      HomotopyCategory.mk (t.functor.hom.app _ x).1 :=
  TwoCells.app t.cell x

/-- The component is cocartesian over the morphism. -/
theorem isStronglyCocartesian_arrow (x : (fibreQCat p i).obj _⦋0⦌) :
    (indexFunctor p).IsStronglyCocartesian f (t.arrow x) := by
  have := quasicategory_of_innerFibration p
  refine (congrArg ((indexFunctor p).IsStronglyCocartesian f)
    (TwoCells.app_twoCell t.homotopy t.ι₀_homotopy t.ι₁_homotopy x)).mpr
      (IsCoCartesianEdge.isStronglyCocartesian_homMk (X := X) (t.isCoCartesian.2 x) f ?_)
  change p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ t.homotopy)) = _
  rw [← SSet.yonedaEquiv_comp]
  exact (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
    ((congrArg (lift (SSet.const x) (𝟙 Δ[1]) ≫ ·) t.isCoCartesian.1).trans
      ((lift_snd_assoc _ _ _).trans (Category.id_comp _))))).trans (Equiv.apply_symm_apply _ _)

/-- The components are natural. -/
theorem map_comp_arrow {x y : (fibreQCat p i).obj _⦋0⦌}
    (m : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat p i).obj) x ⟶
      HomotopyCategory.mk y) :
    (fibreHo p i).map m ≫ t.arrow y =
      t.arrow x ≫ (fibreHo p j).map ((HoCat.functor t.functor).map m) :=
  (TwoCells.app_natural t.cell m).trans
    (congrArg (t.arrow x ≫ ·) (TwoCells.functor_comp_map t.functor (fibreInclusion p j) m))

/-- The components, at the objects of the homotopy category of the fibre. -/
noncomputable def arrowAt (y : ((truncation 2).obj (fibreQCat p i).obj).HomotopyCategory) :
    (fibreHo p i).obj y ⟶ (fibreHo p j).obj ((HoCat.functor t.functor).obj y) :=
  t.arrow y.as.as

theorem isStronglyCocartesian_arrowAt
    (y : ((truncation 2).obj (fibreQCat p i).obj).HomotopyCategory) :
    (indexFunctor p).IsStronglyCocartesian f (t.arrowAt y) :=
  t.isStronglyCocartesian_arrow y.as.as

theorem map_comp_arrowAt {x y : ((truncation 2).obj (fibreQCat p i).obj).HomotopyCategory}
    (m : x ⟶ y) : (fibreHo p i).map m ≫ t.arrowAt y =
      t.arrowAt x ≫ (fibreHo p j).map ((HoCat.functor t.functor).map m) := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  exact t.map_comp_arrow m

/-- The unit of a left adjoint of a transport is universal along its morphism. -/
theorem isUniversalAlong_unit {L : fibreQCat p j ⟶ fibreQCat p i}
    (adj : Bicategory.Adjunction L t.functor) (x : (fibreQCat p j).obj _⦋0⦌) :
    (indexFunctor p).IsUniversalAlong f (t.arrow (L.hom.app _ x))
      ((fibreHo p j).map (TwoCells.app adj.unit x)) :=
  Functor.isUniversalAlong_unit (G := HoCat.functor t.functor) (L := HoCat.functor L)
    (isFibreModel_fibreHo i) (isFibreModel_fibreHo j) t.arrowAt t.isStronglyCocartesian_arrowAt
    t.map_comp_arrowAt (TwoCells.homotopyAdjunction adj) (HomotopyCategory.mk x)

/-- If a transport has a left adjoint then every object has a pair universal along its morphism. -/
theorem hasUniversalAlong {L : fibreQCat p j ⟶ fibreQCat p i}
    (adj : Bicategory.Adjunction L t.functor) : (indexFunctor p).HasUniversalAlong f :=
  fun c hc => by
  obtain ⟨x, rfl⟩ := exists_fibre_vertex_mk c hc
  exact ⟨_, _, _, _, t.isUniversalAlong_unit adj x⟩

end Transport

/-- The mate of a 2-cell, read at a vertex: its transpose. -/
theorem app_mate {A B A' B' : SSet.QCat.{w}} {G : A ⟶ B} {F : B ⟶ A} {G' : A' ⟶ B'}
    {F' : B' ⟶ A'} {U : A ⟶ A'} {V : B ⟶ B'} (adj : Bicategory.Adjunction F G)
    (adj' : Bicategory.Adjunction F' G') (β : G ≫ V ⟶ U ≫ G') (x : B.obj _⦋0⦌) :
    TwoCells.app adj'.unit (V.hom.app _ x) ≫
        (HoCat.functor G').map (TwoCells.app ((Bicategory.mateEquiv adj adj').symm β) x) =
      (HoCat.functor V).map (TwoCells.app adj.unit x) ≫ TwoCells.app β (F.hom.app _ x) := by
  have h := congrArg (TwoCells.app · x) ((Bicategory.mateEquiv_eq_iff adj adj' _ β).1
    (Equiv.apply_symm_apply _ β))
  let m := (Bicategory.mateEquiv adj adj').symm β
  have el : TwoCells.app (adj.homEquiv₁.symm β) x =
      (HoCat.functor V).map (TwoCells.app adj.unit x) ≫ TwoCells.app β (F.hom.app _ x) := by
    refine (congrArg (TwoCells.app · x) (adj.homEquiv₁_symm_apply β)).trans ?_
    refine (TwoCells.app_comp _ _ x).trans ((congrArg₂ (· ≫ ·) (TwoCells.app_leftUnitor_inv V x)
      ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·) (TwoCells.app_whiskerRight adj.unit V x)
        ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·) (TwoCells.app_associator_hom F G V x)
          (TwoCells.app_whiskerLeft F β x)))))).trans ?_)
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  have er : TwoCells.app (adj'.homEquiv₂ m ≫ (Bicategory.associator _ _ _).hom) x =
      TwoCells.app adj'.unit (V.hom.app _ x) ≫ (HoCat.functor G').map (TwoCells.app m x) := by
    refine (TwoCells.app_comp _ _ x).trans ((congrArg₂ (· ≫ ·)
      ((congrArg (TwoCells.app · x) (adj'.homEquiv₂_apply m)).trans ((TwoCells.app_comp _ _ x).trans
        (congrArg₂ (· ≫ ·) (TwoCells.app_rightUnitor_inv V x) ((TwoCells.app_comp _ _ x).trans
          (congrArg₂ (· ≫ ·) (TwoCells.app_whiskerLeft V adj'.unit x)
            ((TwoCells.app_comp _ _ x).trans (congrArg₂ (· ≫ ·)
              (TwoCells.app_associator_inv V F' G' x)
              (TwoCells.app_whiskerRight m G' x))))))))
      (TwoCells.app_associator_hom F U G' x)).trans ?_)
    exact (Category.comp_id _).trans ((Category.id_comp _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _)))
  exact (el.symm.trans (h.trans er)).symm

variable {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}

/-- A compatible transformation, read at a vertex. -/
theorem IsCompatibleTransformation.arrow_comp {G : Transport p top} {U : Transport p left}
    {V : Transport p right} {G' : Transport p bottom}
    {α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor}
    (h : IsCompatibleTransformation G U V G' α) (a : (fibreQCat p i).obj _⦋0⦌) :
    G.arrow a ≫ V.arrow (G.functor.hom.app _ a) ≫ (fibreHo p l).map (TwoCells.app α.hom a) =
      U.arrow a ≫ G'.arrow (U.functor.hom.app _ a) := by
  have hl := (TwoCells.app_comp G.cell _ a).trans (congrArg (G.arrow a ≫ ·)
    ((TwoCells.app_comp _ _ a).trans (congrArg₂ (· ≫ ·)
      (TwoCells.app_whiskerLeft G.functor V.cell a)
      ((TwoCells.app_comp _ _ a).trans (congrArg₂ (· ≫ ·)
        (TwoCells.app_associator_inv G.functor V.functor (fibreInclusion p l) a)
        (TwoCells.app_whiskerRight α.hom (fibreInclusion p l) a))))))
  have hr := (TwoCells.app_comp U.cell _ a).trans (congrArg (U.arrow a ≫ ·)
    ((TwoCells.app_comp _ _ a).trans (congrArg₂ (· ≫ ·)
      (TwoCells.app_whiskerLeft U.functor G'.cell a)
      (TwoCells.app_associator_inv U.functor G'.functor (fibreInclusion p l) a))))
  have h' := (hl.symm.trans (congrArg (TwoCells.app · a) h)).trans hr
  refine Eq.trans ?_ (h'.trans (congrArg (U.arrow a ≫ ·) (Category.comp_id _)))
  exact congrArg (fun z => G.arrow a ≫ V.arrow (G.functor.hom.app _ a) ≫ z)
    (Category.id_comp _).symm

/-- The transformation between the composites around a square, at an object. -/
noncomputable def squareIsoAt {G : Transport p top} {U : Transport p left} {V : Transport p right}
    {G' : Transport p bottom} (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor)
    (y : ((truncation 2).obj (fibreQCat p i).obj).HomotopyCategory) :
    (HoCat.functor V.functor).obj ((HoCat.functor G.functor).obj y) ≅
      (HoCat.functor G'.functor).obj ((HoCat.functor U.functor).obj y) :=
  @asIso _ _ _ _ (TwoCells.app α.hom y.as.as)
    (@TwoCells.isIso_app _ _ _ _ α.hom ⟨α.inv, α.hom_inv_id, α.inv_hom_id⟩ y.as.as)

theorem IsCompatibleTransformation.arrowAt_comp {G : Transport p top} {U : Transport p left}
    {V : Transport p right} {G' : Transport p bottom}
    {α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor}
    (h : IsCompatibleTransformation G U V G' α)
    (y : ((truncation 2).obj (fibreQCat p i).obj).HomotopyCategory) :
    G.arrowAt y ≫ V.arrowAt ((HoCat.functor G.functor).obj y) ≫
        (fibreHo p l).map (squareIsoAt α y).hom =
      U.arrowAt y ≫ G'.arrowAt ((HoCat.functor U.functor).obj y) :=
  h.arrow_comp y.as.as

/-- An invertible mate, read at an object. -/
theorem exists_mate_iso {G : Transport p top} {U : Transport p left} {V : Transport p right}
    {G' : Transport p bottom} (α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor)
    {F : fibreQCat p j ⟶ fibreQCat p i} {F' : fibreQCat p l ⟶ fibreQCat p k}
    (adj : Bicategory.Adjunction F G.functor) (adj' : Bicategory.Adjunction F' G'.functor)
    (h : IsIso ((Bicategory.mateEquiv adj adj').symm α.hom))
    (x : ((truncation 2).obj (fibreQCat p j).obj).HomotopyCategory) :
    ∃ m : (HoCat.functor F').obj ((HoCat.functor V.functor).obj x) ≅
        (HoCat.functor U.functor).obj ((HoCat.functor F).obj x),
      (TwoCells.homotopyAdjunction adj').unit.app ((HoCat.functor V.functor).obj x) ≫
          (HoCat.functor G'.functor).map m.hom =
        (HoCat.functor V.functor).map ((TwoCells.homotopyAdjunction adj).unit.app x) ≫
          (squareIsoAt α ((HoCat.functor F).obj x)).hom := by
  have := @TwoCells.isIso_app _ _ _ _ ((Bicategory.mateEquiv adj adj').symm α.hom) h x.as.as
  refine ⟨@asIso _ _ _ _ (TwoCells.app ((Bicategory.mateEquiv adj adj').symm α.hom) x.as.as) this,
    ?_⟩
  exact app_mate adj adj' α.hom x.as.as

/-- A left adjointable square of fibres comes from a square of the base that preserves universal
pairs. -/
theorem IsLeftAdjointableAlong.preservesUniversalAlong
    (h : IsLeftAdjointableAlong p top left right bottom) :
    (indexFunctor p).PreservesUniversalAlong top left right bottom := by
  obtain ⟨G, U, V, G', α, hα, F, F', adj, adj', hiso⟩ := h
  exact Functor.preservesUniversalAlong_of_mate
    (isFibreModel_fibreHo i) (isFibreModel_fibreHo j) (isFibreModel_fibreHo k)
    (isFibreModel_fibreHo l) G.arrowAt G.isStronglyCocartesian_arrowAt G.map_comp_arrowAt
    G'.arrowAt G'.isStronglyCocartesian_arrowAt G'.map_comp_arrowAt
    U.arrowAt U.isStronglyCocartesian_arrowAt V.arrowAt V.isStronglyCocartesian_arrowAt
    V.map_comp_arrowAt (squareIsoAt α) hα.arrowAt_comp (TwoCells.homotopyAdjunction adj)
    (TwoCells.homotopyAdjunction adj') (exists_mate_iso α adj adj' hiso)

/-- Left adjointability along a square gives universal pairs along its top. -/
theorem IsLeftAdjointableAlong.hasUniversalAlong
    (h : IsLeftAdjointableAlong p top left right bottom) :
    (indexFunctor p).HasUniversalAlong top := by
  obtain ⟨G, U, V, G', α, -, F, F', adj, -, -⟩ := h
  exact G.hasUniversalAlong adj

end InfinityCat
