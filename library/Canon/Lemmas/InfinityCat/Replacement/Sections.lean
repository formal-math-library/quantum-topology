import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.RelativeNerveSections
import Canon.Lemmas.InfinityCat.Replacement.Basic

/-!
# Sections over a replacement are sections of a relative nerve

Let `P` be a contravariant diagram over `K` and `q : X ⟶ S` a coCartesian fibration with a map
`v : K ⟶ S`.  The categories of coCartesian sections over the values of `P` form a diagram on the
index category, and the coCartesian sections over the replacement of `P` are exactly the
coCartesian sections of the nerve relative to this diagram: the limit of the categories of
sections over the values.

## Main definitions and results

* `InfinityCat.replacement.sectionsDiagram`, with `sectionsDiagramMap`.
* `InfinityCat.replacement.sectionsIso`: the isomorphism, natural in the diagram.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Monadicity (Family lastObj lastValue nerveMapNat)
open InfinityCat.RelativeNerve (OverSimplex overObj overSimplices sectionsEquiv)
open InfinityCat.MarkedPair (sectionsOver restriction familyOver)

noncomputable section

namespace InfinityCat.replacement

open Export (RelativeNerveSimplex relativeNerve)

variable {J : Type u} [SmallCategory J] {P P₀ : Jᵒᵖ ⥤ SSet.{u}} {K K₀ X S : SSet.{u}}
  {q : X ⟶ S} {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}

/-- The map to the base of a value. -/
abbrev levelBase (ε : P ⟶ (Functor.const Jᵒᵖ).obj K) (v : K ⟶ S) (j : J) :
    P.obj (op j) ⟶ S :=
  ε.app (op j) ≫ v

variable (ε v q) in
/-- The coCartesian sections over the values, as a diagram. -/
abbrev sectionsDiagram : J ⥤ SSet.{u} where
  obj j := sectionsOver q (levelBase ε v j)
  map {i j} e := restriction q (P.map e.op) (by
    rw [levelBase, ← Category.assoc]
    exact congrArg (· ≫ v) ((ε.naturality e.op).trans (Category.comp_id _)))
  map_id j := by
    refine MarkedPair.sectionsAt_hom_ext ((MarkedPair.restriction_family _ _).trans ?_)
    rw [op_id, P.map_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  map_comp {i j l} e e' := by
    rw [MarkedPair.restriction_comp]
    simp only [op_comp, P.map_comp]

/-- The map of diagrams of sections of a map of diagrams over the bases. -/
def sectionsDiagramMap {v₀ : K₀ ⟶ S} {ε₀ : P₀ ⟶ (Functor.const Jᵒᵖ).obj K₀} (α : P₀ ⟶ P)
    (hα : ∀ j, α.app (op j) ≫ levelBase ε v j = levelBase ε₀ v₀ j) :
    sectionsDiagram q v ε ⟶ sectionsDiagram q v₀ ε₀ where
  app j := restriction q (α.app (op j)) (hα j)
  naturality i j e := by
    simp only [sectionsDiagram, MarkedPair.restriction_comp, α.naturality]

variable (P) in
/-- A simplex over an index with a value there, as a simplex of the replacement. -/
def cell (T : SSet.{u}) (j : J) :
    P.obj (op j) ⊗ overObj (fst (nerve J) T) j ⟶ replacement P ⊗ T where
  app n := ↾fun y => (({ chain := y.2.simplex.1, value := (P.map y.2.hom.op).app n y.1 } :
    ReplacementSimplex P n.unop), y.2.simplex.2)
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine Prod.ext (ReplacementSimplex.ext rfl (heq_of_eq ?_)) rfl
    change (P.map (Monadicity.lastTransition (fst (nerve J) T) φ.unop y.2.simplex ≫
        y.2.hom).op).app m ((P.obj (op j)).map φ y.1) = _
    rw [op_comp, P.map_comp]
    refine (congrArg ((P.map _).app m)
      (NatTrans.naturality_apply (P.map y.2.hom.op) φ y.1)).trans ?_
    exact congrArg (fun g => (P.map g).app m ((P.obj _).map φ ((P.map y.2.hom.op).app n y.1)))
      (congrArg Quiver.Hom.op (Category.id_comp _))

/-- Maps out of the replacement are determined on the simplices over the indices. -/
theorem hom_ext_cell {T : SSet.{u}} {l l' : replacement P ⊗ T ⟶ X}
    (h : ∀ j, cell P T j ≫ l = cell P T j ≫ l') : l = l' := by
  ext n ⟨s, τ⟩
  let a : (nerve J ⊗ T : SSet.{u}).obj n :=
    ((show ReplacementSimplex P n.unop from s).chain, τ)
  have e : (cell P T (lastObj (fst (nerve J) T) a)).app n
      ((show ReplacementSimplex P n.unop from s).value, ⟨a, 𝟙 _⟩) = (s, τ) := by
    refine Prod.ext (ReplacementSimplex.ext rfl (heq_of_eq ?_)) rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id _) n) _
  rw [← e]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _) n) _

/-- The map of sections over an arrow of indices lies over the base. -/
theorem map_op_levelBase {i j : J} (e : i ⟶ j) :
    P.map e.op ≫ levelBase ε v i = levelBase ε v j := by
  rw [levelBase, ← Category.assoc]
  exact congrArg (· ≫ v) ((ε.naturality e.op).trans (Category.comp_id _))

/-- A component of a natural transformation into the diagram of sections. -/
abbrev component {T : SSet.{u}} (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε)
    (j : J) : overObj (fst (nerve J) T) j ⟶ (sectionsOver q (levelBase ε v j) : SSet.{u}) :=
  G.app j

/-- The components are restrictions of their values at identities. -/
theorem component_app {T : SSet.{u}} (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε)
    (j : J) (n : SimplexCategoryᵒᵖ) (x : (overObj (fst (nerve J) T) j).obj n) :
    (component G j).app n x = (restriction q (P.map x.hom.op) (map_op_levelBase x.hom)).app n
      ((component G _).app n ⟨x.simplex, 𝟙 _⟩) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality x.hom) n)
    ⟨x.simplex, 𝟙 _⟩)
  exact congrArg ((G.app j).app n) (OverSimplex.ext rfl
    ((Category.id_comp _).trans (Category.id_comp _)).symm)

/-- Naturality of a map of two variables at a value of a map. -/
theorem map_app_pair {A Γ O : SSet.{u}} (f : A ⊗ Γ ⟶ X) (g : O ⟶ Γ) {n m : SimplexCategoryᵒᵖ}
    (φ : n ⟶ m) (w : A.obj n) (x : O.obj n) :
    X.map φ (f.app n (w, g.app n x)) = f.app m (A.map φ w, g.app m (O.map φ x)) := by
  rw [NatTrans.naturality_apply g φ x]
  exact (NatTrans.naturality_apply f φ ((w, g.app n x) : (A ⊗ Γ : SSet.{u}).obj n)).symm

/-- A map of two variables at a restricted value. -/
theorem app_pair_of_whiskerLeft {A A' Γ Γ' : SSet.{u}} {f : A ⊗ Γ ⟶ X} {f' : A' ⊗ Γ' ⟶ X}
    {r : Γ' ⟶ Γ} {a : A ⟶ A'} (h : A ◁ r ≫ f = a ▷ Γ' ≫ f') (n : SimplexCategoryᵒᵖ)
    (w : A.obj n) (b : Γ'.obj n) : f.app n (w, r.app n b) = f'.app n (a.app n w, b) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) ((w, b) : (A ⊗ Γ' : SSet.{u}).obj n)

/-- The value of a natural transformation at a simplex of the replacement. -/
def glueValue {T : SSet.{u}} (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε)
    (n : SimplexCategoryᵒᵖ) (s : ReplacementSimplex P n.unop) (τ : T.obj n) : X.obj n :=
  (familyOver q (levelBase ε v (lastObj (fst (nerve J) T) (k := n.unop) (s.chain, τ)))).app n
    (s.value, (component G _).app n ⟨(s.chain, τ), 𝟙 _⟩)

/-- The components are values of the natural transformation. -/
theorem family_component {T : SSet.{u}}
    (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε) (j : J) (n : SimplexCategoryᵒᵖ)
    (w : (P.obj (op j)).obj n) (x : (overObj (fst (nerve J) T) j).obj n) :
    (familyOver q (levelBase ε v j)).app n (w, (component G j).app n x) =
      glueValue G n { chain := x.simplex.1, value := (P.map x.hom.op).app n w } x.simplex.2 := by
  rw [component_app G j n x]
  exact app_pair_of_whiskerLeft
    (MarkedPair.restriction_family (q := q) (P.map x.hom.op) (map_op_levelBase x.hom)) n w _

/-- The values are natural. -/
theorem map_glueValue {T : SSet.{u}}
    (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε) {n m : SimplexCategoryᵒᵖ}
    (φ : n ⟶ m) (s : ReplacementSimplex P n.unop) (τ : T.obj n) :
    X.map φ (glueValue G n s τ) = glueValue G m (s.face φ.unop) (T.map φ τ) := by
  let a : (nerve J ⊗ T : SSet.{u}).obj n := (s.chain, τ)
  let L := lastObj (fst (nerve J) T) a
  refine (map_app_pair (familyOver q (levelBase ε v L)) (component G L) φ s.value ⟨a, 𝟙 _⟩).trans ?_
  refine (family_component G L m _ _).trans ?_
  refine congrArg (fun t => glueValue G m t (T.map φ τ)) (ReplacementSimplex.ext rfl (heq_of_eq ?_))
  exact congrArg (fun g => (P.map (Quiver.Hom.op g)).app m ((P.obj (op L)).map φ s.value))
    ((Category.comp_id _).trans (Category.id_comp _))

/-- The map out of the replacement of a natural transformation into the sections. -/
def glue {T : SSet.{u}} (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε) :
    replacement P ⊗ T ⟶ X where
  app n := ↾fun y => glueValue G n y.1 y.2
  naturality {_ _} φ := ConcreteCategory.hom_ext _ _ fun y => (map_glueValue G φ y.1 y.2).symm

/-- The glued map on the simplices over an index. -/
theorem cell_glue {T : SSet.{u}} (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε)
    (j : J) :
    cell P T j ≫ glue G = P.obj (op j) ◁ component G j ≫ familyOver q (levelBase ε v j) := by
  ext n ⟨w, x⟩
  exact (family_component G j n w x).symm

/-- The glued map lies over the base. -/
theorem glue_comp {T : SSet.{u}} (G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε) :
    glue G ≫ q = fst _ _ ≫ desc ε ≫ v := by
  refine hom_ext_cell fun j => ?_
  rw [← Category.assoc, cell_glue, Category.assoc, MarkedPair.sectionFamily_comp,
    MarkedPair.baseAt_fst, whiskerLeft_fst_assoc]
  ext n ⟨w, x⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (· ≫ v) ((ε.naturality x.hom.op).trans (Category.comp_id _))) n) w).symm

variable [Quasicategory S] (hq : IsCoCartesianFibration q)

variable (ε v) in
omit [Quasicategory S] in
/-- Families over the replacement with coCartesian edges are given by natural transformations
whose sections of the relative nerve have coCartesian edges. -/
theorem exists_sectionsTransformation {T : SSet.{u}} (l : replacement P ⊗ T ⟶ X)
    (hl : l ≫ q = fst _ _ ≫ desc ε ≫ v)
    (he : ∀ (e : (replacement P) _⦋1⦌) (y : T _⦋0⦌),
      IsCoCartesianEdge q (l.app _ (e, T.σ 0 y))) :
    ∃ G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε,
      ∀ j, P.obj (op j) ◁ G.app j ≫ familyOver q (levelBase ε v j) = cell P T j ≫ l := by
  have h : ∀ j, ∃ g : overObj (fst (nerve J) T) j ⟶ sectionsOver q (levelBase ε v j),
      P.obj (op j) ◁ g ≫ familyOver q (levelBase ε v j) = cell P T j ≫ l := fun j => by
    refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => ?_
    · rw [Category.assoc, hl, MarkedPair.baseAt_fst]
      ext n ⟨w, x⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ v) ((ε.naturality x.hom.op).trans (Category.comp_id _))) n) w
    · exact he _ y.simplex.2
  choose g hg using h
  refine ⟨{ app := g, naturality := fun i j e => ?_ }, hg⟩
  refine MarkedPair.sectionsAt_hom_ext (q := q) ?_
  have hr := MarkedPair.restriction_family (q := q) (P.map e.op) (map_op_levelBase (ε := ε)
    (v := v) e)
  let m : overObj (fst (nerve J) T) i ⟶ overObj (fst (nerve J) T) j :=
    (overSimplices (fst (nerve J) T)).map e
  change P.obj (op j) ◁ (m ≫ g j) ≫ familyOver q (levelBase ε v j) =
    P.obj (op j) ◁ (g i ≫ restriction q (P.map e.op) (map_op_levelBase e)) ≫
      familyOver q (levelBase ε v j)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, hr, whisker_exchange_assoc, hg]
  ext n ⟨w, x⟩
  refine congrArg (l.app n) (Prod.ext (ReplacementSimplex.ext rfl (heq_of_eq ?_)) rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_comp e.op x.hom.op) n) w

/-- The transformation of a composite with a map of parameters. -/
def overMap {T' T : SSet.{u}} (h : T' ⟶ T) :
    overSimplices (fst (nerve J) T') ⟶ overSimplices (fst (nerve J) T) where
  app j :=
    { app := fun n => ↾fun x => ⟨(x.simplex.1, h.app n x.simplex.2), x.hom⟩
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        refine OverSimplex.ext (Prod.ext ?_ ?_) ?_
        · rfl
        · exact NatTrans.naturality_apply h φ x.simplex.2
        · exact (Category.id_comp _).symm }
  naturality _ _ _ := rfl

/-- The simplices over the indices move along maps of parameters. -/
theorem cell_whiskerLeft {T' T : SSet.{u}} (h : T' ⟶ T) (j : J) :
    cell P T' j ≫ replacement P ◁ h = P.obj (op j) ◁ (overMap h).app j ≫ cell P T j :=
  rfl

/-- Transformations of maps into relative nerves move along maps of parameters. -/
theorem sectionsEquiv_whiskerLeft {F : J ⥤ SSet.{u}} {T' T : SSet.{u}} (h : T' ⟶ T)
    (σ : nerve J ⊗ T ⟶ relativeNerve F)
    (hσ : σ ≫ Export.relativeNerve.proj F = fst _ _)
    (hσ' : (nerve J ◁ h ≫ σ) ≫ Export.relativeNerve.proj F = fst _ _) :
    sectionsEquiv (fst (nerve J) T') F ⟨_, hσ'⟩ =
      overMap h ≫ sectionsEquiv (fst (nerve J) T) F ⟨σ, hσ⟩ := by
  ext j n x
  exact congrArg ((F.map x.hom).app n)
    (Family.ofHom_comp σ hσ (nerve J ◁ h) n.unop x.simplex)

include hq in
/-- Natural transformations with sections that have coCartesian edges glue to maps with
coCartesian edges. -/
theorem isCoCartesianEdge_glue {T : SSet.{u}}
    (σ : nerve J ⊗ T ⟶ relativeNerve (sectionsDiagram q v ε))
    (hσ : σ ≫ Export.relativeNerve.proj _ = fst _ _)
    (hσe : ∀ (e : (nerve J) _⦋1⦌) (y : T _⦋0⦌),
      IsCoCartesianEdge (Export.relativeNerve.proj _) (σ.app _ (e, T.σ 0 y)))
    (e : (replacement P) _⦋1⦌) (y : T _⦋0⦌) :
    IsCoCartesianEdge q ((glue (sectionsEquiv _ _ ⟨σ, hσ⟩)).app _ (e, T.σ 0 y)) := by
  have := hq.1
  refine MarkedPair.isCoCartesianEdge_sectionFamily_of_isInvertibleEdge hq.1 _ _ ?_
  let a : (nerve J ⊗ T : SSet.{u}) _⦋1⦌ :=
    ((show ReplacementSimplex P ⦋1⦌ from e).chain, T.σ 0 y)
  have hF : ∀ i, Quasicategory ((sectionsDiagram q v ε).obj i) := fun i =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have h := Monadicity.isInvertibleEdge_lastValue hF (hσe a.1 y)
    (Y := lastObj (fst (nerve J) T) a)
    (congrArg (fun c : ComposableArrows J 1 => c.obj (Fin.last 1))
      (Monadicity.simplexAt_chain σ hσ a))
  refine Eq.mpr (congrArg (SSet.IsInvertibleEdge _) ?_) h
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((sectionsDiagram q v ε).map_id _) (op ⦋1⦌)) _

omit [Quasicategory S] in
/-- The last value of a simplex with invertible component is invertible. -/
theorem isInvertibleEdge_lastValue_rfl {F : J ⥤ SSet.{u}} {T : SSet.{u}}
    (σ : nerve J ⊗ T ⟶ relativeNerve F) (hσ : σ ≫ Export.relativeNerve.proj F = fst _ _)
    (a : (nerve J ⊗ T : SSet.{u}) _⦋1⦌)
    (h : (F.obj (lastObj (fst (nerve J) T) a)).IsInvertibleEdge
      (((sectionsEquiv (fst (nerve J) T) F ⟨σ, hσ⟩).app (lastObj (fst (nerve J) T) a)).app (op ⦋1⦌)
        ⟨a, 𝟙 _⟩)) :
    Nonempty (Edge.mk'
      (lastValue (show RelativeNerveSimplex F ⦋1⦌ from σ.app _ a) rfl)).InvStruct :=
  Monadicity.isInvertibleEdge_lastValue_congr
    (congrArg (fun c : ComposableArrows J 1 => c.obj (Fin.last 1))
      (Monadicity.simplexAt_chain σ hσ a)) rfl
    (Eq.mpr (congrArg (SSet.IsInvertibleEdge _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.map_id _) (op ⦋1⦌)) _).symm) h)

include hq in
/-- The components of families with coCartesian edges are invertible at degenerate parameters. -/
theorem isInvertibleEdge_component {T : SSet.{u}}
    {G : overSimplices (fst (nerve J) T) ⟶ sectionsDiagram q v ε} {l : replacement P ⊗ T ⟶ X}
    (hG : ∀ j, P.obj (op j) ◁ G.app j ≫ familyOver q (levelBase ε v j) = cell P T j ≫ l)
    (he : ∀ (e : (replacement P) _⦋1⦌) (y : T _⦋0⦌),
      IsCoCartesianEdge q (l.app _ (e, T.σ 0 y)))
    (j : J) (x : (overObj (fst (nerve J) T) j) _⦋1⦌) {y : T _⦋0⦌} (hy : x.simplex.2 = T.σ 0 y) :
    (sectionsOver q (levelBase ε v j) : SSet.{u}).IsInvertibleEdge ((component G j).app _ x) := by
  refine MarkedPair.isInvertibleEdge_sectionsOver_of_forall hq.1 _ fun w => ?_
  have h : (P.obj (op j) ◁ component G j ≫ familyOver q (levelBase ε v j)).app (op ⦋1⦌)
      ((P.obj (op j)).σ 0 w, x) = (cell P T j ≫ l).app (op ⦋1⦌) ((P.obj (op j)).σ 0 w, x) :=
    congrArg (fun f : P.obj (op j) ⊗ overObj (fst (nerve J) T) j ⟶ X =>
      f.app (op ⦋1⦌) ((P.obj (op j)).σ 0 w, x)) (hG j)
  refine Eq.mpr (congrArg (IsCoCartesianEdge q) h) ?_
  refine Eq.mpr (congrArg (fun t => IsCoCartesianEdge q (l.app _ (_, t))) hy) ?_
  exact he _ y

variable (ε v) in
include hq in
/-- Sections over the replacement are sections of the relative nerve. -/
theorem exists_sectionsIso :
    ∃ Θ : sectionsOver q (desc ε ≫ v) ≅
        sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)),
      ∃ (h : (nerve J ◁ Θ.hom ≫ familyOver _ (𝟙 (nerve J))) ≫
          Export.relativeNerve.proj (sectionsDiagram q v ε) = fst _ _),
        ∀ j, P.obj (op j) ◁ (sectionsEquiv _ _ ⟨_, h⟩).app j ≫ familyOver q (levelBase ε v j) =
          cell P _ j ≫ familyOver q (desc ε ≫ v) := by
  have := hq.1
  have hF : ∀ i, Quasicategory ((sectionsDiagram q v ε).obj i) := fun i =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have hbase : ∀ {T : SSet.{u}}, fst (nerve J) T ≫
      MarkedPair.baseAt (fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
        (stdSimplex.obj₀Equiv.symm 0) = fst _ _ := fun {T} => by
    rw [MarkedPair.baseAt_fst, Category.comp_id]
  let Γ : SSet.{u} := sectionsOver q (desc ε ≫ v)
  let p := Export.relativeNerve.proj (sectionsDiagram q v ε)
  let Γ' : SSet.{u} := sectionsOver p (𝟙 (nerve J))
  obtain ⟨G, hG⟩ := exists_sectionsTransformation v ε (familyOver q (desc ε ≫ v))
    ((MarkedPair.sectionFamily_comp).trans (by rw [MarkedPair.baseAt_fst]))
    fun e y => MarkedPair.isCoCartesianEdge_sectionFamily e y
  obtain ⟨σ, hσ⟩ : ∃ σ : { σ : nerve J ⊗ Γ ⟶ relativeNerve (sectionsDiagram q v ε) //
      σ ≫ p = fst _ _ }, sectionsEquiv _ _ σ = G :=
    ⟨(sectionsEquiv _ _).symm G, Equiv.apply_symm_apply _ _⟩
  obtain ⟨f, hf⟩ := MarkedPair.exists_hom_sectionsAt (q := p)
    (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _) (t := stdSimplex.obj₀Equiv.symm 0) σ.1
    (σ.2.trans hbase.symm) fun e y => by
      let a : (nerve J ⊗ Γ : SSet.{u}) _⦋1⦌ := (e, Γ.σ 0 y)
      refine Monadicity.isCoCartesianEdge_proj hF _ ?_
      have hval := congrArg (fun G => (G.app (lastObj (fst (nerve J) Γ) a)).app (op ⦋1⦌)
        (⟨a, 𝟙 _⟩ : OverSimplex _ _ _)) hσ
      have hinv := isInvertibleEdge_component hq hG
        (fun e y => MarkedPair.isCoCartesianEdge_sectionFamily e y)
        (lastObj (fst (nerve J) Γ) a) ⟨a, 𝟙 _⟩ (y := y) rfl
      have hinv' := Eq.mpr (congrArg (SSet.IsInvertibleEdge _) hval) hinv
      exact isInvertibleEdge_lastValue_rfl σ.1 σ.2 a hinv'
  obtain ⟨σ', hσ'⟩ : ∃ σ' : { σ : nerve J ⊗ Γ' ⟶ relativeNerve (sectionsDiagram q v ε) //
      σ ≫ p = fst _ _ }, σ'.1 = familyOver p (𝟙 (nerve J)) :=
    ⟨⟨_, MarkedPair.sectionFamily_comp.trans hbase⟩, rfl⟩
  let G' := sectionsEquiv _ _ σ'
  obtain ⟨g, hg⟩ := MarkedPair.exists_hom_sectionsAt (q := q)
    (g := fst (replacement P) (Δ[0] : SSet.{u}) ≫ desc ε ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (glue G')
    ((glue_comp G').trans (by rw [MarkedPair.baseAt_fst])) fun e y => by
      refine isCoCartesianEdge_glue hq σ'.1 σ'.2 (fun e y => ?_) e y
      rw [hσ']
      exact MarkedPair.isCoCartesianEdge_sectionFamily e y
  have hfG : overMap f ≫ G' = G := by
    rw [← hσ, ← sectionsEquiv_whiskerLeft f σ'.1 σ'.2 (by
      rw [Category.assoc, σ'.2, whiskerLeft_fst])]
    exact congrArg (sectionsEquiv _ _) (Subtype.ext (by
      dsimp only
      rw [hσ']
      exact hf))
  have hgG : overMap g ≫ G = G' := by
    ext1
    ext1 j
    refine MarkedPair.sectionsAt_hom_ext (q := q) ?_
    change P.obj (op j) ◁ ((overMap g).app j ≫ G.app j) ≫ familyOver q (levelBase ε v j) =
      P.obj (op j) ◁ G'.app j ≫ familyOver q (levelBase ε v j)
    refine Eq.trans (b := cell P Γ' j ≫ glue G') ?_ (cell_glue G' j)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hG]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cell_whiskerLeft g j).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (cell P Γ' j ≫ ·) hg)))
  refine ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }, ?_, ?_⟩
  · refine MarkedPair.sectionsAt_hom_ext (q := q) (hom_ext_cell fun j => ?_)
    change cell P Γ j ≫ replacement P ◁ (f ≫ g) ≫ familyOver q (desc ε ≫ v) =
      cell P Γ j ≫ replacement P ◁ 𝟙 _ ≫ familyOver q (desc ε ≫ v)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cell_whiskerLeft f j)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cell_glue G' j)).trans ?_)))
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _).symm).trans ?_)
    exact (congrArg (fun H => P.obj (op j) ◁ (NatTrans.app H j) ≫ _) hfG).trans (hG j)
  · refine MarkedPair.sectionsAt_hom_ext (q := p) ?_
    change nerve J ◁ (g ≫ f) ≫ familyOver p (𝟙 (nerve J)) =
      nerve J ◁ 𝟙 _ ≫ familyOver p (𝟙 (nerve J))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hf, ← hσ']
    have h₁ : (nerve J ◁ g ≫ σ.1) ≫ p = fst _ _ := by
      rw [Category.assoc, σ.2, whiskerLeft_fst]
    refine congrArg Subtype.val ((sectionsEquiv (fst (nerve J) Γ') _).injective
      (a₁ := ⟨_, h₁⟩) (a₂ := σ') ?_)
    rw [sectionsEquiv_whiskerLeft g σ.1 σ.2 h₁, hσ, hgG]
  · rw [hf]
    exact σ.2
  · intro j
    refine Eq.trans (congrArg (fun H => P.obj (op j) ◁ (NatTrans.app H j) ≫ _) ?_) (hG j)
    exact (congrArg (sectionsEquiv _ _) (Subtype.ext hf)).trans hσ

variable (ε v) in
/-- The sections over the replacement, as sections of the relative nerve. -/
def sectionsIso : sectionsOver q (desc ε ≫ v) ≅
    sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)) :=
  (exists_sectionsIso v ε hq).choose

/-- The image of sections over the replacement lies over the indices. -/
theorem sectionsIso_hom_proj :
    (nerve J ◁ (sectionsIso v ε hq).hom ≫ familyOver _ (𝟙 (nerve J))) ≫
      Export.relativeNerve.proj (sectionsDiagram q v ε) = fst _ _ :=
  (exists_sectionsIso v ε hq).choose_spec.choose

/-- The values of the image of sections are their restrictions to the values of the diagram. -/
theorem sectionsIso_hom_cell (j : J) :
    P.obj (op j) ◁ (sectionsEquiv _ _ ⟨_, sectionsIso_hom_proj hq⟩).app j ≫
        familyOver q (levelBase ε v j) =
      cell P _ j ≫ familyOver q (desc ε ≫ v) :=
  (exists_sectionsIso v ε hq).choose_spec.choose_spec j

/-- The isomorphism commutes with restriction along a map of diagrams. -/
theorem sectionsIso_hom_natural {v₀ : K₀ ⟶ S} {ε₀ : P₀ ⟶ (Functor.const Jᵒᵖ).obj K₀} (α : P₀ ⟶ P)
    (hα : ∀ j, α.app (op j) ≫ levelBase ε v j = levelBase ε₀ v₀ j)
    (r : replacement P₀ ⟶ replacement P) (hr : r = map (Q := P) (𝟭 J) α)
    (h : r ≫ desc ε ≫ v = desc ε₀ ≫ v₀) :
    nerve J ◁ (restriction q r h ≫ (sectionsIso v₀ ε₀ hq).hom) ≫ familyOver _ (𝟙 (nerve J)) =
      nerve J ◁ (sectionsIso v ε hq).hom ≫ familyOver _ (𝟙 (nerve J)) ≫
        nerveMapNat (sectionsDiagramMap α hα) := by
  subst hr
  have h₀ : (nerve J ◁ restriction q (map (Q := P) (𝟭 J) α) h ≫
      nerve J ◁ (sectionsIso v₀ ε₀ hq).hom ≫ familyOver _ (𝟙 (nerve J))) ≫
      Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀) = fst _ _ := by
    rw [Category.assoc, sectionsIso_hom_proj, whiskerLeft_fst]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h₁ : ((nerve J ◁ (sectionsIso v ε hq).hom ≫ familyOver _ (𝟙 (nerve J))) ≫
      nerveMapNat (sectionsDiagramMap α hα)) ≫
      Export.relativeNerve.proj (sectionsDiagram q v₀ ε₀) = fst _ _ := by
    rw [Category.assoc, Monadicity.nerveMapNat_proj, sectionsIso_hom_proj]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg Subtype.val ((sectionsEquiv _ _).injective (a₁ := ⟨_, h₀⟩) (a₂ := ⟨_, h₁⟩) ?_)
  refine (sectionsEquiv_whiskerLeft _ _ (sectionsIso_hom_proj hq) h₀).trans ?_
  refine Eq.trans ?_ (RelativeNerve.sectionsEquiv_nerveMapNat (sectionsDiagramMap α hα)
    ⟨_, sectionsIso_hom_proj hq⟩).symm
  ext1
  ext1 j
  refine MarkedPair.sectionsAt_hom_ext (q := q) ?_
  let m := (overMap (J := J) (restriction q (map (Q := P) (𝟭 J) α) h)).app j
  let G₀ := component (sectionsEquiv _ _ ⟨_, sectionsIso_hom_proj (v := v₀) (ε := ε₀) hq⟩) j
  let G := component (sectionsEquiv _ _ ⟨_, sectionsIso_hom_proj (v := v) (ε := ε) hq⟩) j
  change P₀.obj (op j) ◁ (m ≫ G₀) ≫ familyOver q (levelBase ε₀ v₀ j) =
    P₀.obj (op j) ◁ (G ≫ restriction q (α.app (op j)) (hα j)) ≫ familyOver q (levelBase ε₀ v₀ j)
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, MarkedPair.restriction_family, whisker_exchange_assoc]
  refine (congrArg (_ ≫ ·) (sectionsIso_hom_cell hq j)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (sectionsIso_hom_cell hq j)).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cell_whiskerLeft _ j).symm).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (MarkedPair.restriction_family (q := q) _ h)).trans ?_
  ext n ⟨w, x⟩
  refine congrArg ((familyOver q (desc ε ≫ v)).app n)
    (Prod.ext (ReplacementSimplex.ext rfl (heq_of_eq ?_)) rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality x.hom.op) n) w

end InfinityCat.replacement
