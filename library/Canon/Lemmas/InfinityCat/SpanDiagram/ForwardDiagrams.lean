import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionShape
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges
import Canon.Lemmas.InfinityCat.SpanDiagram.LevelTuples

/-!
# Algebras and their maps from forward correspondences

A functor to tuples gives correspondences all of whose backward legs are identities.  So constant
tuples give an algebra for every object `Y`, and the tuples by levels a map to it from the algebra
of the units, as soon as pure projections go to coCartesian edges.

## Main definitions and results

* `InfinityCat.spanDiagramsOver.ofTuples`: the correspondences of a functor to tuples.
* `InfinityCat.spanDiagramsOver.isOperadMap_everywhere`: constant tuples give algebras.
* `InfinityCat.spanDiagramsOver.everywhereEdge`: the map from the units to constant tuples, with
  `InfinityCat.spanDiagramsOver.algebraEval_everywhereMap`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one) {X₀ Y : C}

/-- Over an inert map at one level the tuples by levels move entries by isomorphisms. -/
theorem isIso_levelMap (e : Y ⟶ X₀) {a b : MarkedPointed.{u + 1} × Fin (1 + 1)} (φ : a ⟶ b)
    (hl : a.2 = b.2) (hg : FinPtd.IsInert φ.1.right) (j : Fin a.1.right.card)
    (j' : Fin b.1.right.card) (h : φ.1.right j = some j') :
    IsIso (levelMap hone e φ j j' h) := by
  by_cases hb : b.2 = 0
  · rw [levelMap, dif_pos hb]
    have : IsIso (moveEntry hone X₀ φ.1 j j' h) :=
      isIso_insertMap_map hone (𝟙 (⟨FinPtd.of.{u + 1} 1, fun _ => X₀⟩ : PointedTuple C))
        (MarkedPointed.isSemiInert_hom a.1) (MarkedPointed.isSemiInert_hom b.1) φ.1.right
        ((Under.w φ.1).trans (Category.id_comp b.1.hom).symm)
        (fun i i' hi => isIso_map_eqToHom (Eq.refl _) i i' hi) (fun i' => ⟨i', rfl⟩) hg j j' h
    infer_instance
  · rw [levelMap, dif_neg hb, levelBack, dif_neg fun ha => hb (hl.symm.trans ha)]
    infer_instance

end InfinityCat.PointedTuple

namespace InfinityCat.spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}}
  (hfwd : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))

/-- The correspondences of a functor to tuples: the backward legs are identities. -/
def ofTuples {J : Type (u + 1)} [Category.{0} J] (G : J ⥤ PointedTuple C) :
    nerve J ⟶ spanDiagramsOver F toFinPtd where
  app n := ↾fun a =>
    ⟨(⟨SpanShape.lastFunctor n.unop.len ⋙ a ⋙ G, hfwd _ (a ⋙ G)⟩, a ⋙ G ⋙ toFinPtd), rfl⟩
  naturality _ _ _ := rfl

/-- The correspondences of a functor depend on its chains of tuples only. -/
theorem ofTuples_congr {J J' : Type (u + 1)} [Category.{0} J] [Category.{0} J']
    {G : J ⥤ PointedTuple C} {G' : J' ⥤ PointedTuple C} {n : SimplexCategoryᵒᵖ}
    {a : (nerve J).obj n} {a' : (nerve J').obj n}
    (h : (show ComposableArrows J n.unop.len from a) ⋙ G =
      (show ComposableArrows J' n.unop.len from a') ⋙ G') :
    (ofTuples hfwd G).app n a = (ofTuples hfwd G').app n a' :=
  Subtype.ext (Prod.ext (Subtype.ext (congrArg (SpanShape.lastFunctor n.unop.len ⋙ ·) h))
    (congrArg (· ⋙ toFinPtd) h))

/-- The correspondences between the units and constant tuples. -/
def algebraFamily (Y : C) : NFin.{u + 1} ⊗ Δ[1] ⟶ spanDiagramsOver F toFinPtd :=
  KanExtension.timesJoin FinPtd.{u + 1} 1 ≫ ofTuples hfwd (algebraTuples hone Y)

/-- They lie over their pointed sets. -/
theorem algebraFamily_proj (Y : C) :
    algebraFamily hone hfwd Y ≫ proj F toFinPtd = fst NFin.{u + 1} Δ[1] :=
  rfl

variable {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}} (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hpure : ∀ e : (spanDiagramsOver F toFinPtd) _⦋1⦌,
    NFin.IsInertEdge ((proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}).app _ e) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge q (Φ.app _ e))
  (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))

include hpure

/-- A forward edge over an inert map that moves entries by isomorphisms goes to a coCartesian
edge. -/
theorem isCoCartesianEdge_ofTuples {J : Type (u + 1)} [Category.{0} J] (G : J ⥤ PointedTuple C)
    (a : (nerve J) _⦋1⦌) (hi : NFin.IsInertEdge ((nerveMap (G ⋙ toFinPtd)).app _ a))
    (hm : ∀ {x y : Fin 2} (f : x ⟶ y) i j
      (h : (((show ComposableArrows J 1 from a) ⋙ G).map f).index i = some j),
      IsIso ((((show ComposableArrows J 1 from a) ⋙ G).map f).map i j h)) :
    IsCoCartesianEdge q (Φ.app _ ((ofTuples hfwd G).app _ a)) :=
  hpure _ hi (fun {x y} h hl => by
    have := SpanShape.isIso_lastFunctor_map h hl
    exact Functor.map_isIso ((show ComposableArrows J 1 from a) ⋙ G)
      ((SpanShape.lastFunctor 1).map (homOfLE h)))
    fun h => hm _

/-- Over an inert map at one level the tuples by levels give coCartesian edges. -/
theorem isCoCartesianEdge_levelTuples {X₀ Y : C} (e : Y ⟶ X₀)
    (a : (nerve (MarkedPointed.{u + 1} × Fin (1 + 1))) _⦋1⦌)
    (hl : ((a : ComposableArrows (MarkedPointed.{u + 1} × Fin (1 + 1)) 1).obj 0).2 =
      ((a : ComposableArrows (MarkedPointed.{u + 1} × Fin (1 + 1)) 1).obj 1).2)
    (hi : NFin.IsInertEdge (MarkedPointed.levelTarget.app _ a)) :
    IsCoCartesianEdge q (Φ.app _ ((ofTuples hfwd (levelTuples hone e)).app _ a)) :=
  isCoCartesianEdge_ofTuples hfwd Φ hpure _ a hi fun {x y} f i j h =>
    isIso_levelMap hone e _
      (by fin_cases x <;> fin_cases y; exacts [rfl, hl, hl.symm, rfl])
      (FinPtd.isInert_map_of_hom hi f) i j h

include hΦ in
/-- **Constant tuples are algebras.** -/
theorem isOperadMap_everywhere (Y : C) :
    IsOperadMap (𝟙 NFin.{u + 1}) q (ofTuples hfwd (everywhere Y) ≫ Φ) := by
  have hq : (ofTuples hfwd (everywhere Y) ≫ Φ) ≫ q = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (ofTuples hfwd (everywhere Y) ≫ ·) hΦ).trans rfl)
  refine ⟨hq, fun e he => ⟨?_, isCoCartesianEdge_ofTuples hfwd Φ hpure _ e he.1
    fun f i j h => (inferInstance : IsIso (𝟙 Y))⟩⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq _) e).symm ▸ he.1

include hΦ in
/-- The correspondences between the units and constant tuples are algebras at each level. -/
theorem isOperadMap_algebraFamily (Y : C) (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    IsOperadMap (𝟙 NFin.{u + 1}) q (lift (𝟙 _) (SSet.const t) ≫ algebraFamily hone hfwd Y ≫ Φ) := by
  have hq : (lift (𝟙 _) (SSet.const t) ≫ algebraFamily hone hfwd Y ≫ Φ) ≫ q = 𝟙 NFin.{u + 1} :=
    ((Category.assoc _ _ _).trans (congrArg (lift (𝟙 _) (SSet.const t) ≫ ·)
      (((Category.assoc _ _ _).trans (congrArg (algebraFamily hone hfwd Y ≫ ·) hΦ)).trans
        (algebraFamily_proj hone hfwd Y)))).trans (lift_fst _ _)
  refine ⟨hq, fun e he => ⟨?_, ?_⟩⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq _) e).symm ▸ he.1
  let a : (nerve (MarkedPointed.{u + 1} × Fin (1 + 1))) _⦋1⦌ :=
    (nerveMap (nullMarked.{u + 1}.prod (𝟭 (Fin (1 + 1))))).app _
      ((KanExtension.timesJoin FinPtd.{u + 1} 1).app _
        ((lift (𝟙 NFin.{u + 1}) (SSet.const t)).app _ e))
  exact isCoCartesianEdge_levelTuples hone hfwd Φ hpure (hone.from Y) a rfl he.1

/-- The map of algebras between the units and constant tuples, as a map from `Δ[1]`. -/
def everywhereMap (Y : C) :
    (Δ[1] : SSet.{u + 1}) ⟶ (operadAlgebras (𝟙 NFin.{u + 1}) q : SSet.{u + 1}) :=
  Subcomplex.lift (MonoidalClosed.curry (algebraFamily hone hfwd Y ≫ Φ)) (le_inf
    (range_le_fibre _ _ _ (by
      refine (MonoidalClosed.curry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.curry
        (((Category.assoc _ _ _).trans (congrArg (algebraFamily hone hfwd Y ≫ ·) hΦ)).trans
          (algebraFamily_proj hone hfwd Y))).trans ?_)
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_curry, ChainFactorization.JoinFam.uncurry_const,
        Category.comp_id]))
    (range_le_fullSubcomplex _ fun t => by
      change IsOperadMap _ _ ((homVertexEquiv _ _).symm _)
      rw [KanExtension.homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      exact isOperadMap_algebraFamily hone hfwd Φ hpure hΦ Y t))

/-- The values of the map of algebras are those of the correspondences. -/
theorem algebraEval_everywhereMap (Y : C) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u + 1}).obj d) (x : NFin.{u + 1}.obj d) :
    (algebraEval q).app d ((everywhereMap hone hfwd Φ hpure hΦ Y).app d t, x) =
      Φ.app d ((algebraFamily hone hfwd Y).app d (x, t)) :=
  congrArg (fun ψ : NFin.{u + 1} ⊗ Δ[1] ⟶ T => ψ.app d (x, t))
    ((MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry _))

variable (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
  SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ))

/-- The map of algebras starts at the units. -/
theorem everywhereMap_zero (Y : C) :
    (everywhereMap hone hfwd Φ hpure hΦ Y).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      algebraOfOperadMap hsec := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  change (homVertexEquiv _ _).symm
      ((MonoidalClosed.curry (algebraFamily hone hfwd Y ≫ Φ)).app (op ⦋0⦌) _) =
    (homVertexEquiv _ _).symm (homVertexEquiv _ _ _)
  rw [KanExtension.homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry, Equiv.symm_apply_apply]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => congrArg (Φ.app n) ?_
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg
    (fun G => SpanShape.lastFunctor n.unop.len ⋙ (show ComposableArrows _ n.unop.len from a) ⋙ G)
    (algebraTuples_zero hone Y))) rfl)

/-- The map of algebras ends at constant tuples. -/
theorem everywhereMap_one (Y : C) :
    (everywhereMap hone hfwd Φ hpure hΦ Y).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      algebraOfOperadMap (isOperadMap_everywhere hfwd Φ hpure hΦ Y) := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  change (homVertexEquiv _ _).symm
      ((MonoidalClosed.curry (algebraFamily hone hfwd Y ≫ Φ)).app (op ⦋0⦌) _) =
    (homVertexEquiv _ _).symm (homVertexEquiv _ _ _)
  rw [KanExtension.homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry, Equiv.symm_apply_apply]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => congrArg (Φ.app n) ?_
  exact ofTuples_congr hfwd (G := algebraTuples hone Y) (G' := everywhere Y) (congrArg
    (fun G => (show ComposableArrows _ n.unop.len from a) ⋙ G)
    (levelTuples_one hone (hone.from Y) nullMarked))

/-- **The map of algebras from the units to constant tuples.** -/
def everywhereEdge (Y : C) : Edge (algebraOfOperadMap hsec)
    (algebraOfOperadMap (isOperadMap_everywhere hfwd Φ hpure hΦ Y)) :=
  Edge.mk (SSet.yonedaEquiv (everywhereMap hone hfwd Φ hpure hΦ Y))
    ((SSet.δ_naturality_apply (everywhereMap hone hfwd Φ hpure hΦ Y) 1 _).symm.trans
      ((congrArg _ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)).trans
        (everywhereMap_zero hone hfwd Φ hpure hΦ hunits hsec Y)))
    ((SSet.δ_naturality_apply (everywhereMap hone hfwd Φ hpure hΦ Y) 0 _).symm.trans
      ((congrArg _ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)).trans
        (everywhereMap_one hone hfwd Φ hpure hΦ Y)))

end InfinityCat.spanDiagramsOver
