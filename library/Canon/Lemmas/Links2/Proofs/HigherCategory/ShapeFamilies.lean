/-
Families of maps from a shape, as sections over smash products.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Algebras
import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSectionSpace
import Canon.Lemmas.Links2.Proofs.InfinityCat.Good

/-!
# Families of maps from a shape

The proofs record the algebras of a shape in a symmetric monoidal quasicategory `S` by their values
at the last vertices, one diagram value for every pointed finite set.  We compare the simplices of
their relative nerve with maps from the product of the shape and a simplex to the relative nerve of
`S`.

## Main definitions

* `Published2.Links.ShapeFamilies.familyMap`: the map of a section over the smash products.
* `Published2.Links.ShapeFamilies.familySection`: the section that a simplex of the relative nerve
  of algebras gives.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityCat
open Canon (NerveSection SegalGamma MultiSimplex)

noncomputable section

namespace Published2.Links.ShapeFamilies

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {n : SimplexCategory}

/-- A chain of pointed finite sets, as a map from a simplex. -/
def chainMap (c : ComposableArrows FinPtd.{u} n.len) :
    (stdSimplex.{0}.obj n : SSet.{0}) ⟶ nerve SegalGamma where
  app _ := ↾fun θ =>
    c.whiskerLeft (stdSimplex.objEquiv θ).toOrderHom.monotone.functor ⋙ FinPtd.toSegal
  naturality _ _ _ := rfl

/-- A simplex of the relative nerve, as a section over the simplex. -/
def simplexSection (t : Export.RelativeNerveSimplex (GoodMonoidal.diagram S) n) :
    NerveSection (chainMap (t.chain ⋙ ULiftHom.down)) S.diagram where
  app {m} θ := t.family m.unop (stdSimplex.objEquiv θ)
  compat {m m'} g θ := by
    refine Eq.trans ?_ (t.compat m.unop m'.unop g.unop (stdSimplex.objEquiv θ))
    exact congrArg (fun f => (S.diagram.map f).app m' (t.family _ _)) (Category.id_comp _)

/-- A section over a simplex, as a simplex of the relative nerve. -/
def ofSection (c : ComposableArrows FinPtd.{u} n.len) (s : NerveSection (chainMap c) S.diagram) :
    Export.RelativeNerveSimplex (GoodMonoidal.diagram S) n where
  chain := c ⋙ ULiftHom.up
  family k θ := s.app (m := op k) (stdSimplex.objEquiv.symm θ)
  compat k l ψ θ := by
    refine Eq.symm ((s.compat (m := op k) (m' := op l) ψ.op
      (stdSimplex.objEquiv.symm θ)).symm.trans ?_)
    exact congrArg (fun f => (S.diagram.map f).app (op l) (s.app _)) (Category.id_comp _)

/-- Simplices of the relative nerve are sections over simplices. -/
theorem ofSection_simplexSection (t : Export.RelativeNerveSimplex (GoodMonoidal.diagram S) n) :
    ofSection _ (simplexSection t) = t :=
  rfl

variable {r : ℕ} {K : SSet.{0}}

/-- The smash product of a pointed finite set with the set of the edges of a multi-simplex. -/
abbrev smashCells (r : ℕ) : SegalGamma × (MultiSimplex r)ᵒᵖ ⥤ SegalGamma :=
  (𝟭 SegalGamma).prod (SegalGamma.ofSimplices r) ⋙ SegalGamma.smash

/-- The grids are the values at the smash products. -/
theorem uncurry_gridDiagram_map {a b : SegalGamma × (MultiSimplex r)ᵒᵖ} (f : a ⟶ b) :
    (Functor.uncurry.obj (S.gridDiagram r)).map f = S.diagram.map ((smashCells r).map f) := by
  have h : Functor.uncurry.obj (S.gridDiagram r) = smashCells r ⋙ S.diagram :=
    Functor.uncurry_obj_curry_obj _
  exact (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The last arrow over the nerve of a functor. -/
theorem lastHom_comp_nerveMap {I J : Type} [SmallCategory I] [SmallCategory J] (v : K ⟶ nerve I)
    (H : I ⥤ J) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : K.obj m) :
    NerveSection.lastHom (v ≫ nerveMap H) g x = H.map (NerveSection.lastHom v g x) :=
  ((H.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map H _))).symm

/-- A section of the grids, as a section over the smash products. -/
def ofGrid {v : K ⟶ nerve (SegalGamma × (MultiSimplex r)ᵒᵖ)}
    (s : NerveSection v (Functor.uncurry.obj (S.gridDiagram r))) :
    NerveSection (v ≫ nerveMap (smashCells r)) S.diagram where
  app x := s.app x
  compat {m m'} g x := by
    refine Eq.trans ?_ (s.compat g x)
    rw [uncurry_gridDiagram_map, lastHom_comp_nerveMap]
    rfl

/-- A section over the smash products, as a section of the grids. -/
def toGrid {v : K ⟶ nerve (SegalGamma × (MultiSimplex r)ᵒᵖ)}
    (s : NerveSection (v ≫ nerveMap (smashCells r)) S.diagram) :
    NerveSection v (Functor.uncurry.obj (S.gridDiagram r)) where
  app x := s.app x
  compat {m m'} g x := by
    refine Eq.trans ?_ (s.compat g x)
    rw [uncurry_gridDiagram_map, lastHom_comp_nerveMap]
    rfl

variable (S) in
/-- The relative nerve over Segal's category is the one over pointed finite sets. -/
def totalIso : Export.relativeNerve (HigherCategory.smallDiagram S.diagram) ≅
    Export.relativeNerve (GoodMonoidal.diagram S) where
  hom :=
    { app := fun _ => ↾fun s : Export.RelativeNerveSimplex _ _ =>
        { chain := s.chain ⋙ AsSmall.down ⋙ FinPtd.ofSegal ⋙ ULiftHom.up
          family := s.family
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun s : Export.RelativeNerveSimplex _ _ =>
        { chain := s.chain ⋙ ULiftHom.down ⋙ FinPtd.toSegal ⋙ AsSmall.up
          family := s.family
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {X X' : SSet.{0}} {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
  {v : (stdSimplex.{0}.obj n : SSet.{0}) ⟶ nerve SegalGamma}

/-- The map of a section over the smash products of a simplex of pointed finite sets and a shape. -/
def familyMap (s : NerveSection (NerveSection.pairMap v p ≫ nerveMap (smashCells r)) S.diagram) :
    SSet.uliftFunctor.{u, 0}.obj X ⊗ stdSimplex.obj n ⟶
      Export.relativeNerve (GoodMonoidal.diagram S) :=
  (HigherCategory.uliftProdIso X n).hom ≫ SSet.uliftFunctor.map (β_ _ _).hom ≫
    HigherCategory.sectionMap s ≫ (totalIso S).hom

/-- A section is determined by its map. -/
theorem familyMap_injective :
    Function.Injective (familyMap (S := S) (n := n) (p := p) (v := v)) := fun _ _ h =>
  HigherCategory.sectionMap_injective ((cancel_mono (totalIso S).hom).1
    ((cancel_epi (SSet.uliftFunctor.map (β_ _ _).hom)).1 ((cancel_epi _).1 h)))

/-- An edge of a family is coCartesian exactly when the value of the section is an equivalence. -/
theorem isCoCartesianEdge_familyMap_iff
    (s : NerveSection (NerveSection.pairMap v p ≫ nerveMap (smashCells r)) S.diagram)
    (e : X _⦋1⦌) (z : ⦋1⦌ ⟶ n) :
    IsCoCartesianEdge (GoodMonoidal.total S) ((familyMap s).app _ ((⟨e⟩, stdSimplex.objEquiv.symm z)
        : (SSet.uliftFunctor.{u, 0}.obj X ⊗ stdSimplex.obj n) _⦋1⦌)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌)
        ((stdSimplex.objEquiv.symm z, e) : (stdSimplex.{0}.obj n ⊗ X) _⦋1⦌))) := by
  have hS : ∀ i, SSet.Quasicategory ((GoodMonoidal.diagram S).obj i) := fun _ => S.isQuasicategory _
  rw [← HigherCategory.lastValue_sectionMap s
    ((stdSimplex.objEquiv.symm z, e) : (stdSimplex.{0}.obj n ⊗ X) _⦋1⦌)]
  constructor
  · intro he
    have he' := Monadicity.isCoCartesianEdge_comp_iso (inv GoodMonoidal.toNFin.{u}) he
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at he'
    exact Monadicity.isInvertibleEdge_lastValue hS he' rfl
  · intro he
    exact Monadicity.isCoCartesianEdge_comp_iso _ (Monadicity.isCoCartesianEdge_proj hS _ he)

/-- The section over the smash products that a simplex of algebras gives. -/
def familySection (t : Export.RelativeNerveSimplex (GoodMonoidal.diagram (S.shapeAlgebras p)) n) :
    NerveSection (NerveSection.pairMap (chainMap (t.chain ⋙ ULiftHom.down)) p ≫
      nerveMap (smashCells r)) S.diagram :=
  ofGrid (NerveSection.unpack (simplexSection t))

/-- Restriction along a map of simplices. -/
theorem familyMap_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (t : (Export.relativeNerve (GoodMonoidal.diagram (S.shapeAlgebras p))).obj n) :
    familyMap (familySection (n := n'.unop) ((Export.relativeNerve _).map θ t)) =
      SSet.uliftFunctor.{u, 0}.obj X ◁ SSet.stdSimplex.map θ.unop ≫
        familyMap (familySection (n := n.unop) t) := by
  have h := HigherCategory.uliftMap_sectionMap (familySection (n := n.unop) t)
    (SSet.stdSimplex.map θ.unop ▷ X)
  exact congrArg (fun f => (HigherCategory.uliftProdIso X n'.unop).hom ≫
    SSet.uliftFunctor.map (β_ _ _).hom ≫ f ≫ (totalIso S).hom) h.symm

variable (S p) in
/-- The families of maps from the shape, for all simplices of algebras. -/
def toFamilies : Export.relativeNerve (GoodMonoidal.diagram (S.shapeAlgebras p)) ⟶
    (ihom (SSet.uliftFunctor.{u, 0}.obj X)).obj
      (Export.relativeNerve (GoodMonoidal.diagram S)) where
  app n := ↾fun t => mapSimplex (k := n.unop.len) (familyMap (familySection (n := n.unop) t))
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    refine (congrArg mapSimplex (familyMap_map θ t)).trans ?_
    exact (map_mapSimplex (k := n.unop.len) (k' := n'.unop.len) θ.unop
      (familyMap (familySection t))).symm

end Published2.Links.ShapeFamilies
