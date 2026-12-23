import Canon.Lemmas.InfinityCat.CatColimits.CoconeGlue
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Strict cocones from natural families of points

Let `G : A ⥤ C` be a functor to a simplicial category and `S` an object of `C`. A labelling of a
shape gives every simplex a chain of `A` and a simplex of maps from the image of the first object
of the chain to `S`, naturally in the simplicial operators. The chains give a diagram in the
coherent nerve of `C`, and the simplices of maps a strict cocone under it: a chain of paths to the
apex acts by the label of the face cut out by its last elements before the apex.

## Main definitions and results

* `CoherentNerve.PointsLabelling G S K`: the labellings.
* `CoherentNerve.PointsLabelling.diagram`: the diagram of the chains.
* `CoherentNerve.PointsLabelling.toStrictCocone`: the strict cocone.
-/

universe v u v' u'

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {A : Type u'} [Category.{v'} A] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Chains of `A` and simplices of maps to `S`, labelling the simplices of `K` naturally. -/
structure PointsLabelling (G : A ⥤ C) (S : C) (K : SSet.{v}) where
  /-- The chain of a simplex. -/
  chain {d : SimplexCategoryᵒᵖ} (x : K.obj d) : ComposableArrows A d.unop.len
  chain_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : K.obj d) :
    chain (K.map θ x) = θ.unop.toOrderHom.monotone.functor ⋙ chain x
  /-- The maps to `S` from the first object of the chain of a simplex. -/
  point {d : SimplexCategoryᵒᵖ} (x : K.obj d) : (sHom (G.obj ((chain x).obj 0)) S).obj d
  map_point {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : K.obj d)
    (h : (chain x).obj (θ.unop.toOrderHom 0) = (chain (K.map θ x)).obj 0) :
    (sHom (G.obj ((chain x).obj 0)) S).map θ (point x) =
      sComp (constSimplex (G.map ((chain x).map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫
        eqToHom h)) d') (point (K.map θ x))

namespace PointsLabelling

variable {G : A ⥤ C} {S : C} {K : SSet.{v}} (P : PointsLabelling G S K)

/-- The chains, as a diagram in the coherent nerve. -/
noncomputable def diagram : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d (P.chain x.down ⋙ G)
  naturality d d' θ := by
    ext x
    change (ofNerve C).app d' (P.chain (K.map θ x.down) ⋙ G) =
      (SimplicialNerve C).map θ ((ofNerve C).app d (P.chain x.down ⋙ G))
    rw [P.chain_map]
    exact NatTrans.naturality_apply (ofNerve C) θ (P.chain x.down ⋙ G)

theorem chain_left {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : K.obj d) :
    (P.chain x).obj (θ.unop.toOrderHom 0) = (P.chain (K.map θ x)).obj 0 :=
  (Functor.congr_obj (P.chain_map θ x) 0).symm

theorem chain_map_obj {d d₀ : SimplexCategoryᵒᵖ} (x : K.obj d) (φ : d ⟶ d₀)
    (i : Fin (d₀.unop.len + 1)) :
    (P.chain (K.map φ x)).obj i = (P.chain x).obj (φ.unop.toOrderHom i) :=
  Functor.congr_obj (P.chain_map φ x) i

/-- The map to `S` from the object at `i` of the chain of `x`, through the label of the face of
`x` by an operator that starts at or after `i`. -/
noncomputable def pointAt {d d' : SimplexCategoryᵒᵖ} (x : K.obj d) (θ : d ⟶ d')
    (i : Fin (d.unop.len + 1)) (h : i ≤ θ.unop.toOrderHom 0) :
    (sHom (G.obj ((P.chain x).obj i)) S).obj d' :=
  sComp (constSimplex (G.map ((P.chain x).map (homOfLE h) ≫
    eqToHom (P.chain_left θ x))) d') (P.point (K.map θ x))

theorem sComp_const_point_congr {d' : SimplexCategoryᵒᵖ} {X : A} {y y' : K.obj d'}
    (hy : y = y') {f : X ⟶ (P.chain y).obj 0} {f' : X ⟶ (P.chain y').obj 0}
    (hf : f ≫ eqToHom (congrArg (fun z => (P.chain z).obj 0) hy) = f') :
    sComp (constSimplex (G.map f) d') (P.point y) =
      sComp (constSimplex (G.map f') d') (P.point y') := by
  subst hy
  subst hf
  simp

theorem pointAt_congr {d d' : SimplexCategoryᵒᵖ} (x : K.obj d) {θ θ' : d ⟶ d'} (e : θ = θ')
    (i : Fin (d.unop.len + 1)) (h : i ≤ θ.unop.toOrderHom 0) (h' : i ≤ θ'.unop.toOrderHom 0) :
    P.pointAt x θ i h = P.pointAt x θ' i h' := by
  subst e
  rfl

/-- The maps to `S` are compatible with the maps of the chain. -/
theorem sComp_pointAt {d d' : SimplexCategoryᵒᵖ} (x : K.obj d) (θ : d ⟶ d')
    {i j : Fin (d.unop.len + 1)} (hij : i ≤ j) (h : j ≤ θ.unop.toOrderHom 0) :
    sComp (constSimplex (G.map ((P.chain x).map (homOfLE hij))) d') (P.pointAt x θ j h) =
      P.pointAt x θ i (hij.trans h) := by
  rw [pointAt, pointAt, ← sComp_assoc, sComp_constSimplex, ← G.map_comp, ← Category.assoc,
    ← Functor.map_comp]
  rfl

/-- The maps to `S` are compatible with the simplicial operators of the mapping objects. -/
theorem map_pointAt {d d' d'' : SimplexCategoryᵒᵖ} (x : K.obj d) (θ : d ⟶ d') (g : d' ⟶ d'')
    (i : Fin (d.unop.len + 1)) (h : i ≤ θ.unop.toOrderHom 0) :
    (sHom (G.obj ((P.chain x).obj i)) S).map g (P.pointAt x θ i h) =
      P.pointAt x (θ ≫ g) i (h.trans (θ.unop.toOrderHom.monotone (Fin.zero_le _))) := by
  rw [pointAt, sComp_map, map_constSimplex, P.map_point g (K.map θ x) (P.chain_left g _)]
  refine (sComp_assoc _ _ _).symm.trans ?_
  rw [sComp_constSimplex, ← G.map_comp]
  refine P.sComp_const_point_congr (Functor.map_comp_apply K θ g x).symm ?_
  simp only [Functor.congr_hom (P.chain_map θ x), Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  refine (congrArg ((P.chain x).map (homOfLE h) ≫ ·) (Category.id_comp _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ _) ((P.chain x).map_comp _ _).symm

/-- The maps to `S` are compatible with the simplicial operators of the shape. -/
theorem pointAt_map {d d₀ d' : SimplexCategoryᵒᵖ} (x : K.obj d) (φ : d ⟶ d₀) (θ : d₀ ⟶ d')
    (i : Fin (d₀.unop.len + 1)) (h : i ≤ θ.unop.toOrderHom 0) :
    P.pointAt (K.map φ x) θ i h =
      sComp (constSimplex (G.map (eqToHom (P.chain_map_obj x φ i))) d')
        (P.pointAt x (φ ≫ θ) (φ.unop.toOrderHom i) (φ.unop.toOrderHom.monotone h)) := by
  unfold pointAt
  refine Eq.trans ?_ (sComp_assoc _ _ _)
  rw [sComp_constSimplex, ← G.map_comp]
  refine P.sComp_const_point_congr (Functor.map_comp_apply K φ θ x).symm ?_
  simp only [Functor.congr_hom (P.chain_map φ x), Category.assoc, eqToHom_trans]
  rfl

theorem sigma_sComp_eqToHom {X Y : A} (h : X = Y) {d : SimplexCategoryᵒᵖ}
    (w : (sHom (G.obj Y) S).obj d) :
    (⟨_, sComp (constSimplex (G.map (eqToHom h)) d) w⟩ : Σ b : C, (sHom b S).obj d) = ⟨_, w⟩ := by
  subst h
  rw [eqToHom_refl, G.map_id, constSimplex_id, sId_comp]

/-- The operator of the last elements before the apex of a chain. -/
noncomputable def lastOperator {e : SimplexCategoryᵒᵖ} {j : ULift.{v} (Fin (e.unop.len + 1))}
    {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) : e ⟶ d :=
  Quiver.Hom.op (show d.unop ⟶ e.unop from SimplexCategory.Hom.mk
    (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩ (Chains.lastIndex s)))

theorem le_lastOperator {e : SimplexCategoryᵒᵖ} {j : ULift.{v} (Fin (e.unop.len + 1))}
    {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    j.down ≤ (lastOperator s).unop.toOrderHom 0 :=
  ULift.down_le.2 ((Chains.isGreatest_lastIndex s 0).2 (s.obj 0).left)

/-- The strict cocone of a labelling. -/
noncomputable def toStrictCocone : StrictCocone P.diagram S where
  app σ j _ s := P.pointAt σ (lastOperator s) j.down (le_lastOperator s)
  app_map σ j _ _ θ s := by
    refine Eq.trans ?_ (P.map_pointAt σ (lastOperator s) θ j.down (le_lastOperator s)).symm
    refine P.pointAt_congr σ (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ ?_)) _ _ _
    exact congrArg (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩) (Chains.lastIndex_map θ s)
  app_comp σ i j _ w s := by
    refine Eq.trans ?_ (P.sComp_pointAt σ (lastOperator s)
      (ULift.down_le.2 (SimplicialThickening.Path.le (w.obj 0))) (le_lastOperator s)).symm
    refine P.pointAt_congr σ (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ ?_)) _ _ _
    exact congrArg (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩) (Chains.lastIndex_comp w s)
  app_push {e e'} φ σ j {d} s := by
    refine (congrArg (fun w => (⟨_, w⟩ : Σ b : C, (sHom b S).obj d))
      (P.pointAt_map σ φ _ j.down (le_lastOperator s))).trans ?_
    refine (sigma_sComp_eqToHom _ _).trans
      (congrArg (fun w => (⟨_, w⟩ : Σ b : C, (sHom b S).obj d)) ?_)
    refine P.pointAt_congr σ (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ ?_)) _ _ _
    exact (congrArg (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩)
      (Chains.lastIndex_push φ.unop.toOrderHom.uliftMap s)).symm

/-- The value of the strict cocone of a labelling. -/
theorem toStrictCocone_app {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{v} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    P.toStrictCocone.app σ j s = P.pointAt σ (lastOperator s) j.down (le_lastOperator s) :=
  rfl

/-- The restriction of a labelling along a map of shapes. -/
def comap {L : SSet.{v}} (f : L ⟶ K) : PointsLabelling G S L where
  chain x := P.chain (f.app _ x)
  chain_map θ x := (congrArg P.chain (NatTrans.naturality_apply f θ x)).trans (P.chain_map θ _)
  point x := P.point (f.app _ x)
  map_point θ x h := by
    refine (P.map_point θ _ (h.trans (congrArg (fun y => (P.chain y).obj 0)
      (NatTrans.naturality_apply f θ x)))).trans ?_
    refine P.sComp_const_point_congr (NatTrans.naturality_apply f θ x).symm ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- The strict cocone of a labelling commutes with restriction of the shape. -/
theorem comap_toStrictCocone {L : SSet.{v}} (f : L ⟶ K) :
    P.toStrictCocone.comap f = (P.comap f).toStrictCocone := by
  refine StrictCocone.ext ?_
  funext e σ j d s
  refine P.sComp_const_point_congr (NatTrans.naturality_apply f _ σ).symm ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

end PointsLabelling

end CoherentNerve
