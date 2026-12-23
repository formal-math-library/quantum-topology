/-
Comparisons for the double loops in the double delooping of a bicharacter.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.ChainProjections
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# Comparisons for the double delooping of a bicharacter

The chains and grids of endomorphisms of the identity in the double delooping of a bicharacter `c`
are read in its configurations, and exhibit the braided category of the transposed bicharacter as
the category of double loops.

* `HigherFusion.BicharacterLoops.reading`: the reading of chains and grids.
* `HigherFusion.BicharacterLoops.comparisons`: the comparisons.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

namespace BicharacterLoops

open HigherCat.Bicharacter

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B}

/-- The map from the chains of cells in one column to the configurations. -/
def chainFst (a : SimplexCategory) :
    endChainSpace (loops c) (loop c) a ⟶
      ofSimplicial.obj (isoNerve (Grid c ⦋1⦌ a)) :=
  chainsFst (loop c) a ≫ rowFst c a

/-- The configuration of a chain of cells in one column. -/
def chainConfig (a : SimplexCategory) :
    hoCat (endChainSpace (loops c) (loop c) a) ⥤ Grid c ⦋1⦌ a :=
  hoCat.map (chainFst a) ⋙ isoNerveHoInv _

/-- The map from the grids to the configurations. -/
def gridFst (a b : SimplexCategory) :
    gridSpace (space c) (point c) a b ⟶ ofSimplicial.obj (isoNerve (Grid c a b)) :=
  chainsFst (idChain (space c) (point c) a) b ≫
    (curryMap (chainsFst (point c) a)).app (op b) ≫ (levelIso c a b).hom

/-- The configuration of a grid of cells. -/
def gridConfig (a b : SimplexCategory) :
    hoCat (gridSpace (space c) (point c) a b) ⥤ Grid c a b :=
  hoCat.map (gridFst a b) ⋙ isoNerveHoInv _

/-- Reading along an equation of maps. -/
theorem map_comp_isoNerveHoInv {Z Z' : NUpleSimplicialSpace.{u} 1} {C D : Type u}
    [Category.{u} C] [Category.{u} D] {p : Z ⟶ Z'} {q : Z' ⟶ ofSimplicial.obj (isoNerve D)}
    {r : Z ⟶ ofSimplicial.obj (isoNerve C)} (F : C ⥤ D)
    (h : p ≫ q = r ≫ ofSimplicial.map (isoNerveMap F)) :
    hoCat.map p ⋙ hoCat.map q ⋙ isoNerveHoInv D = (hoCat.map r ⋙ isoNerveHoInv C) ⋙ F := by
  rw [← Functor.assoc, ← hoCat.map_comp, h, hoCat.map_comp, Functor.assoc,
    hoCat_map_comp_isoNerveHoInv, Functor.assoc]

/-- An edge of a chain of cells, read in the configurations. -/
theorem chainEdge_comp_cellFst {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    chainEdge (Y := loops c) (loop c) f ≫ cellFst c =
      chainFst a ≫ ofSimplicial.map (isoNerveMap (gridRestrict (𝟙 ⦋1⦌) f)) := by
  refine Eq.trans ?_ ((congrArg (chainsFst _ a ≫ ·) (map_comp_rowFst c f)).trans
    (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ rowFst c ⦋1⦌) (chainEdge_comp_fst _ f)).trans (Category.assoc _ _ _))

/-- The value at an edge of a chain is the value at that edge of its configuration. -/
theorem edgeFunctor_eq (b : A →+ A →+ B) {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    edgeFunctor (loops c) (loop c) (realizeLoops (c := c) b) f =
      chainConfig a ⋙ gridRestrict (𝟙 ⦋1⦌) f ⋙ toLabelled c b := by
  have e := chainEdge_comp_cellFst (c := c) f
  have h := map_comp_isoNerveHoInv _ e
  unfold edgeFunctor realizeLoops chainConfig
  have h' := congrArg (· ⋙ toLabelled c b) h
  simp only [Functor.assoc] at h' ⊢
  exact h'

/-- A column of a grid, read in the configurations. -/
theorem gridColumn_comp_fst {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    gridColumn (space c) (point c) f (b := b) ≫ chainFst b =
      gridFst a b ≫ ofSimplicial.map (isoNerveMap (gridRestrict f (𝟙 b))) := by
  have h : (curryMap (chainEdge (Y := space c) (point c) f)).app (op b) ≫
      (curryMap (arrowFst c)).app (op b) =
        (curryMap (chainsFst (point c) a)).app (op b) ≫
          (curryMap ((space c).curry.map f.op)).app (op b) := by
    rw [← NatTrans.comp_app, ← curryMap_comp, ← NatTrans.comp_app, ← curryMap_comp]
    exact congrArg (fun t => (curryMap t).app (op b)) (chainEdge_comp_fst _ f)
  have e := levelIso_naturality c f (𝟙 b)
  simp only [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at e
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ rowFst c b) (endChainsPush_comp_chainsFst _
    (objMap_chainEdge_idChain (point c) f) b)).trans ?_
  simp only [rowFst, gridFst, Category.assoc]
  refine (congrArg (chainsFst (idChain (space c) (point c) a) b ≫ ·) (((reassoc_of% h) _).trans
    (congrArg ((curryMap (chainsFst (point c) a)).app (op b) ≫ ·) e))).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-- The configuration of a column of a grid. -/
theorem chainConfig_gridColumn {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    hoCat.map (gridColumn (space c) (point c) f (b := b)) ⋙ chainConfig b =
      gridConfig a b ⋙ gridRestrict f (𝟙 b) :=
  map_comp_isoNerveHoInv _ (gridColumn_comp_fst f)

/-- The value at a cell of a grid is the value at that cell of its configuration. -/
theorem cellFunctor_eq (b : A →+ A →+ B) {a a' : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') :
    cellFunctor (space c) (point c) (realizeLoops (c := c) b) f g =
      gridConfig a a' ⋙ gridRestrict f g ⋙ toLabelled c b := by
  rw [cellFunctor, edgeFunctor_eq, ← Functor.assoc, chainConfig_gridColumn]
  rfl

/-- The configuration of the image of a chain. -/
theorem chainConfig_endChainsMap {a a' : SimplexCategory} (φ : a' ⟶ a) :
    hoCat.map (endChainsMap (Y := loops c) (loop c) φ) ⋙ chainConfig a' =
      chainConfig a ⋙ gridRestrict (𝟙 ⦋1⦌) φ :=
  map_comp_isoNerveHoInv _ <| by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ rowFst c a') (endChainsMap_comp_chainsFst _ φ)).trans ?_
    simp only [chainFst, Category.assoc, map_comp_rowFst]

/-- The configuration of the image of a grid. -/
theorem gridConfig_gridMap {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    hoCat.map (gridMap (space c) (point c) φ ψ) ⋙ gridConfig a' b' =
      gridConfig a b ⋙ gridRestrict φ ψ :=
  map_comp_isoNerveHoInv _ <| by
    have h : (curryMap (endChainsMap (Y := space c) (point c) φ)).app (op b) ≫
        (curryMap (chainsFst (point c) a')).app (op b) =
          (curryMap (chainsFst (point c) a)).app (op b) ≫
            (curryMap ((space c).curry.map φ.op)).app (op b) := by
      rw [← NatTrans.comp_app, ← curryMap_comp, ← NatTrans.comp_app, ← curryMap_comp,
        endChainsMap_comp_chainsFst]
    have h₁ : gridMap (space c) (point c) φ ψ ≫
        chainsFst (idChain (space c) (point c) a') b' =
          chainsFst (idChain (space c) (point c) a) b ≫
            (curryMap (endChainsMap (Y := space c) (point c) φ)).app (op b) ≫
              (endChainSpace (space c) (point c) a').curry.map ψ.op :=
      (Category.assoc _ _ _).trans ((congrArg (endChainsPush (endChainsMap (point c) φ) _ b ≫ ·)
        (endChainsMap_comp_chainsFst _ ψ)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (endChainsPush_comp_chainsFst _ _ b)).trans (Category.assoc _ _ _))))
    have h₂ := (curryMap (chainsFst (Y := space c) (point c) a')).naturality ψ.op
    have key := (congrArg ((curryMap (endChainsMap (Y := space c) (point c) φ)).app (op b) ≫ ·)
      ((reassoc_of% h₂) (levelIso c a' b').hom)).trans (((reassoc_of% h) _).trans
        (congrArg ((curryMap (chainsFst (point c) a)).app (op b) ≫ ·)
          (levelIso_naturality c φ ψ)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans key)).trans ?_)))
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-- A grid with one cell first along the object and composed first and one second along it and
composed last. -/
def diagonalGrid (g h : A) : Grid c ⦋2⦌ ⦋2⦌ :=
  ⟨Config.ofPotential ![1, Twisted.ofPotential ![0, g, g],
    Twisted.ofPotential ![0, g, g] * Twisted.ofPotential ![0, 0, h]]
    fun p i => by fin_cases p <;> simp, Config.φ_self _⟩

/-- The two steps of the diagonal grid along the object. -/
theorem diagonalGrid_steps (g h : A) :
    (diagonalGrid (c := c) g h).obj.g 0 1 = Twisted.ofPotential ![0, g, g] ∧
      (diagonalGrid (c := c) g h).obj.g 1 2 = Twisted.ofPotential ![0, 0, h] :=
  ⟨(congrArg (· * _) inv_one).trans (one_mul _), inv_mul_cancel_left _ _⟩

/-- A chain of three cells in one column, with values `r`, `q`, `p` from the first to the
last. -/
def tripleChain (p q r : A) : Grid c ⦋1⦌ ⦋3⦌ :=
  ⟨Config.ofPotential ![1, Twisted.ofPotential ![0, r, r + q, r + q + p]]
    fun i k => by fin_cases i <;> simp, Config.φ_self _⟩

/-- The edges of the chain of three cells. -/
theorem tripleChain_edges (p q r : A) :
    ((tripleChain (c := c) p q r).obj.g 0 1).x 1 2 = q ∧
      ((tripleChain (c := c) p q r).obj.g 0 1).x 1 3 = p + q ∧
        ((tripleChain (c := c) p q r).obj.g 0 1).x 0 1 = r ∧
          ((tripleChain (c := c) p q r).obj.g 0 1).x 2 3 = p ∧
            ((tripleChain (c := c) p q r).obj.g 0 1).x 0 2 = q + r := by
  have h : (tripleChain (c := c) p q r).obj.g 0 1 =
      Twisted.ofPotential ![0, r, r + q, r + q + p] :=
    (congrArg (· * _) inv_one).trans (one_mul _)
  rw [h]
  simp only [Twisted.ofPotential]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> abel

/-- A single cell with a given value. -/
def cellGrid (g : A) : Grid c ⦋1⦌ ⦋1⦌ :=
  ⟨Config.ofPotential ![1, Twisted.ofPotential ![0, g]] fun p i => by fin_cases p <;> simp,
    Config.φ_self _⟩

/-- The value of a single cell. -/
theorem degree_cellGrid (g : A) : degree (cellGrid (c := c) g) = g := by
  show -(0 : A) + _ = g
  simp

/-- Equal functors send a morphism to morphisms with the same element. -/
theorem label_map_congr {b : A →+ A →+ B} {D : Type w} [Category.{v} D] {F G : D ⥤ Labelled b}
    (h : F = G) {X Y : D} (u : X ⟶ Y) :
    Labelled.label (F.map u) = Labelled.label (G.map u) := by
  subst h
  rfl

variable {n : ℕ}

/-- A reading of the chains and grids of endomorphisms of the identity of an object `x` in the
configurations of `c`: it commutes with the structure maps, and the value at a cell is the value
of the configuration at that cell, as an object labelled for `b`. -/
structure Reading (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj) (c b : A →+ A →+ B) where
  /-- The comparison with the labelled objects. -/
  realize : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ Labelled b
  /-- The configurations of chains. -/
  chain : ∀ a, hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a) ⥤ Grid c ⦋1⦌ a
  /-- The configurations of grids. -/
  grid : ∀ a a', hoCat (gridSpace X x a a') ⥤ Grid c a a'
  edge_eq : ∀ {a : SimplexCategory} (f : ⦋1⦌ ⟶ a),
    edgeFunctor (X.homSpace x x) (X.idHom x) realize f =
      chain a ⋙ gridRestrict (𝟙 ⦋1⦌) f ⋙ toLabelled c b
  cell_eq : ∀ {a a' : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a'),
    cellFunctor X x realize f g = grid a a' ⋙ gridRestrict f g ⋙ toLabelled c b
  chain_map : ∀ {a a' : SimplexCategory} (φ : a' ⟶ a),
    hoCat.map (endChainsMap (X.idHom x) φ) ⋙ chain a' = chain a ⋙ gridRestrict (𝟙 ⦋1⦌) φ
  grid_map : ∀ {a a' d d' : SimplexCategory} (φ : a' ⟶ a) (ψ : d' ⟶ d),
    hoCat.map (gridMap X x φ ψ) ⋙ grid a' d' = grid a d ⋙ gridRestrict φ ψ
  column_eq : ∀ {a a' : SimplexCategory} (f : ⦋1⦌ ⟶ a),
    hoCat.map (gridColumn X x f (b := a')) ⋙ chain a' = grid a a' ⋙ gridRestrict f (𝟙 a')

namespace Reading

variable {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj} {b : A →+ A →+ B}
  (R : Reading X x c b)

theorem deg_edge {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    ((edgeFunctor (X.homSpace x x) (X.idHom x) R.realize f).obj T).deg =
      (((R.chain a).obj T).obj.g 0 1).x (f.toOrderHom 0) (f.toOrderHom 1) := by
  rw [R.edge_eq]
  rfl

theorem label_edge {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    {T T' : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)} (u : T ⟶ T') :
    Labelled.label ((edgeFunctor (X.homSpace x x) (X.idHom x) R.realize f).map u) =
      ((R.chain a).map u).hom.1 0 1 (f.toOrderHom 0) (f.toOrderHom 1) := by
  rw [label_map_congr (R.edge_eq f) u]
  rfl

theorem deg_cell {a a' : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a')
    (T : hoCat (gridSpace X x a a')) :
    ((cellFunctor X x R.realize f g).obj T).deg =
      (((R.grid a a').obj T).obj.g (f.toOrderHom 0) (f.toOrderHom 1)).x
        (g.toOrderHom 0) (g.toOrderHom 1) := by
  rw [R.cell_eq]
  rfl

theorem label_cell {a a' : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a')
    {T T' : hoCat (gridSpace X x a a')} (u : T ⟶ T') :
    Labelled.label ((cellFunctor X x R.realize f g).map u) =
      ((R.grid a a').map u).hom.1 (f.toOrderHom 0) (f.toOrderHom 1)
        (g.toOrderHom 0) (g.toOrderHom 1) := by
  rw [label_map_congr (R.cell_eq f g) u]
  rfl

/-- The cocycle of a chain of two cells in one column. -/
def columnValue (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋2⦌)) : B :=
  -(((R.chain ⦋2⦌).obj T).obj.g 0 1).φ 0 1 2

/-- The bicharacter at two cells next to each other along the object. -/
def rowValue (T : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) : B :=
  -c ((((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 0 1).x 0 1)
    ((((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 1 2).x 0 1)

theorem columnValue_map {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    R.columnValue ((hoCat.map (endChainsMap (X.idHom x) φ)).obj T) =
      -(((R.chain a).obj T).obj.g 0 1).φ (φ.toOrderHom 0) (φ.toOrderHom 1)
        (φ.toOrderHom 2) := by
  rw [columnValue, ← Functor.comp_obj, R.chain_map]
  rfl

theorem rowValue_map {a a' : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ a')
    (T : hoCat (gridSpace X x a a')) :
    R.rowValue ((hoCat.map (gridMap X x φ g)).obj T) =
      -c ((((R.grid a a').obj T).obj.g (φ.toOrderHom 0) (φ.toOrderHom 1)).x
          (g.toOrderHom 0) (g.toOrderHom 1))
        ((((R.grid a a').obj T).obj.g (φ.toOrderHom 1) (φ.toOrderHom 2)).x
          (g.toOrderHom 0) (g.toOrderHom 1)) := by
  rw [rowValue, ← Functor.comp_obj, R.grid_map]
  rfl

/-- The comparison of composition along the identity. -/
def compositionIso :
    (edgeFunctor (X.homSpace x x) (X.idHom x) R.realize (SimplexCategory.δ (0 : Fin 3))).prod'
      (edgeFunctor (X.homSpace x x) (X.idHom x) R.realize (SimplexCategory.δ (2 : Fin 3))) ⋙
        tensor (Labelled b) ≅
    edgeFunctor (X.homSpace x x) (X.idHom x) R.realize (SimplexCategory.δ (1 : Fin 3)) :=
  NatIso.ofComponents
    (fun T => Labelled.isoMk (R.columnValue T) (by
      simp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj, Labelled.deg_tensor, R.deg_edge]
      rw [add_comm]
      exact (((R.chain ⦋2⦌).obj T).obj.g 0 1).x_add 0 1 2))
    fun {T T'} u => by
      refine Labelled.hom_ext ?_
      simp only [Labelled.label_comp, Functor.comp_map, Labelled.label_isoMk_hom,
        Functor.prod'_map, tensor_map, Labelled.label_tensorHom, R.label_edge]
      show _ + _ + -_ = -_ + _
      rw [cocycle_hom ((R.chain ⦋2⦌).map u) 0 1 0 1 2]
      show ((R.chain ⦋2⦌).map u).hom.1 0 1 1 2 + ((R.chain ⦋2⦌).map u).hom.1 0 1 0 1 + _ =
        _ + ((R.chain ⦋2⦌).map u).hom.1 0 1 0 2
      abel

/-- The comparison of the unit with the identity. -/
def identityIso :
    (Functor.const (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌))).obj
        (𝟙_ (Labelled b)) ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) R.realize (SimplexCategory.σ (0 : Fin 1)) :=
  NatIso.ofComponents
    (fun T => Labelled.isoMk 0 (by
      rw [R.deg_edge]
      exact (Twisted.x_self _ _).symm))
    fun {T T'} u => by
      refine Labelled.hom_ext ?_
      simp only [Labelled.label_comp, Labelled.label_isoMk_hom, Functor.const_obj_map,
        R.label_edge, zero_add]
      show (0 : B) + 0 = ((R.chain ⦋0⦌).map u).hom.1 0 1 0 0
      rw [add_zero, hom_vertex ((R.chain ⦋0⦌).map u) 0 1 0]

/-- The comparison of composition along the object. -/
def alongIso :
    (cellFunctor X x R.realize (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x R.realize (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor (Labelled b) ≅
    cellFunctor X x R.realize (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) :=
  NatIso.ofComponents
    (fun T => Labelled.isoMk (R.rowValue T) (by
      simp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj, Labelled.deg_tensor, R.deg_cell]
      have h := congrArg (fun z => Twisted.x z 0 1)
        (((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.isPairFun 0 1 2)
      exact (by simpa using h : (((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 0 1).x 0 1 +
        (((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 1 2).x 0 1 =
          (((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 0 2).x 0 1)))
    fun {T T'} u => by
      refine Labelled.hom_ext ?_
      simp only [Labelled.label_comp, Functor.comp_map, Labelled.label_isoMk_hom,
        Functor.prod'_map, tensor_map, Labelled.label_tensorHom, R.label_cell]
      rw [rowValue, rowValue, x_hom ((R.grid ⦋2⦌ ⦋1⦌).map u), x_hom ((R.grid ⦋2⦌ ⦋1⦌).map u)]
      have h := congrFun (congrFun (((R.grid ⦋2⦌ ⦋1⦌).map u).hom.2.1 0 1 2) 0) 1
      show ((R.grid ⦋2⦌ ⦋1⦌).map u).hom.1 0 1 0 1 +
        ((R.grid ⦋2⦌ ⦋1⦌).map u).hom.1 1 2 0 1 + _ =
          _ + ((R.grid ⦋2⦌ ⦋1⦌).map u).hom.1 0 2 0 1
      rw [← h, Pi.add_apply, Pi.add_apply]
      abel

/-- The comparison of the unit with the identity along the object. -/
def alongUnitIso :
    (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ (Labelled b)) ≅
      cellFunctor X x R.realize (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) :=
  NatIso.ofComponents
    (fun T => Labelled.isoMk 0 (by
      rw [R.deg_cell]
      show (0 : A) = (((R.grid ⦋0⦌ ⦋1⦌).obj T).obj.g 0 0).x 0 1
      rw [IsPairFun.apply_self ((R.grid ⦋0⦌ ⦋1⦌).obj T).obj.isPairFun]
      rfl))
    fun {T T'} u => by
      refine Labelled.hom_ext ?_
      simp only [Labelled.label_comp, Labelled.label_isoMk_hom, Functor.const_obj_map,
        R.label_cell, zero_add, add_zero]
      show (0 : B) = ((R.grid ⦋0⦌ ⦋1⦌).map u).hom.1 0 0 0 1
      rw [((R.grid ⦋0⦌ ⦋1⦌).map u).hom.2.1.apply_self]
      rfl

/-- The element of the unit comparison vanishes. -/
theorem label_identityIso (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌)) :
    Labelled.label (R.identityIso.hom.app T) = 0 :=
  rfl

/-- The element of the unit comparison along the object vanishes. -/
theorem label_alongUnitIso (T : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)) :
    Labelled.label (R.alongUnitIso.hom.app T) = 0 :=
  rfl

theorem label_edgeCompIso {a a' : SimplexCategory} (φ : a' ⟶ a) {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ a}
    (h : f ≫ φ = g) (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    Labelled.label (edgeCompIso (X.homSpace x x) (X.idHom x) R.realize φ h T).hom = 0 := by
  simp [edgeCompIso]

theorem label_cellCompIso {a a' b₀ b₁ : SimplexCategory} (φ : a' ⟶ a)
    (ψ : b₁ ⟶ b₀) {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ b₁} {f' : ⦋1⦌ ⟶ a} {g' : ⦋1⦌ ⟶ b₀}
    (hf : f ≫ φ = f') (hg : g ≫ ψ = g') (T : hoCat (gridSpace X x a b₀)) :
    Labelled.label (cellCompIso X x R.realize φ ψ hf hg T).hom = 0 := by
  simp [cellCompIso]

/-- A comparison through the cocycle compares every composite of two cells in a column through
it. -/
theorem label_compositeIsoAt
    {τ : (edgeFunctor (X.homSpace x x) (X.idHom x) R.realize
          (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor (X.homSpace x x) (X.idHom x) R.realize
          (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor (Labelled b) ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) R.realize (SimplexCategory.δ (1 : Fin 3))}
    (hτ : ∀ T, Labelled.label (τ.hom.app T) = R.columnValue T) {a : SimplexCategory}
    (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    Labelled.label
        (compositeIsoAt (X.homSpace x x) (X.idHom x) R.realize τ φ hp hq hr T).hom =
      -(((R.chain a).obj T).obj.g 0 1).φ (φ.toOrderHom 0) (φ.toOrderHom 1)
        (φ.toOrderHom 2) := by
  simp [compositeIsoAt, R.label_edgeCompIso, hτ, R.columnValue_map]

/-- A comparison through the bicharacter compares every composite of two cells along the object
through it. -/
theorem label_horizontalIsoAt
    {η : (cellFunctor X x R.realize (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x R.realize (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙
          tensor (Labelled b) ≅
      cellFunctor X x R.realize (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)}
    (hη : ∀ T, Labelled.label (η.hom.app T) = R.rowValue T) {a a' : SimplexCategory}
    (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (gridSpace X x a a')) :
    Labelled.label (horizontalIsoAt X x R.realize η φ g hp hq hr T).hom =
      -c ((((R.grid a a').obj T).obj.g (φ.toOrderHom 0) (φ.toOrderHom 1)).x
          (g.toOrderHom 0) (g.toOrderHom 1))
        ((((R.grid a a').obj T).obj.g (φ.toOrderHom 1) (φ.toOrderHom 2)).x
          (g.toOrderHom 0) (g.toOrderHom 1)) := by
  simp [horizontalIsoAt, R.label_cellCompIso, hη, R.rowValue_map]

/-- A reading with the transposed bicharacter as labels gives the comparisons. -/
def comparisons {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj} (R : Reading X x c c.flip)
    (hR : R.realize.IsEquivalence) : GridComparisons X x (Labelled c.flip) :=
  FurtherNotions.LoopUnits.ofInterchange
    { realize := R.realize
      isEquivalence := hR
      tensorIso := R.compositionIso
      unitIso := R.identityIso
      associator_eq := fun T => by
        refine Labelled.associator_ext (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ T)
          (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ T)
          (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ T)
          (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ T) ?_
        generalize (R.chain ⦋3⦌).obj T = s
        show -(s.obj.g 0 1).φ 0 1 2 + -(s.obj.g 0 1).φ 0 2 3 =
          -(s.obj.g 0 1).φ 1 2 3 + -(s.obj.g 0 1).φ 0 1 3
        rw [← neg_add, ← neg_add, (s.obj.g 0 1).cocycle]
      leftUnitor_eq := fun T => by
        refine Labelled.leftUnitor_ext (R.label_identityIso _) (R.label_edgeCompIso _ _ T)
          ((R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ T).trans ?_)
        generalize (R.chain ⦋1⦌).obj T = s
        exact (congrArg Neg.neg (cocycle_right s 0 1 0 1)).trans neg_zero
      rightUnitor_eq := fun T => by
        refine Labelled.rightUnitor_ext (R.label_identityIso _) (R.label_edgeCompIso _ _ T)
          ((R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ T).trans ?_)
        generalize (R.chain ⦋1⦌).obj T = s
        exact (congrArg Neg.neg (cocycle_left s 0 1 0 1)).trans neg_zero }
    R.alongIso R.alongUnitIso
    (horizontalLeftUnitor_eq := fun T => by
      refine Labelled.leftUnitor_ext (R.label_alongUnitIso _) (R.label_cellCompIso _ _ _ _ T)
        ((R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T).trans ?_)
      generalize (R.grid ⦋1⦌ ⦋1⦌).obj T = s
      show -c ((s.obj.g 0 0).x 0 1) ((s.obj.g 0 1).x 0 1) = 0
      rw [IsPairFun.apply_self s.obj.isPairFun]
      simp)
    (horizontalRightUnitor_eq := fun T => by
      refine Labelled.rightUnitor_ext (R.label_alongUnitIso _) (R.label_cellCompIso _ _ _ _ T)
        ((R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T).trans ?_)
      generalize (R.grid ⦋1⦌ ⦋1⦌).obj T = s
      show -c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 1).x 0 1) = 0
      rw [IsPairFun.apply_self s.obj.isPairFun 1]
      simp)
    (horizontalAssociator_eq := fun T => by
      refine Labelled.associator_ext (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T)
        (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T)
        (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T)
        (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T) ?_
      generalize (R.grid ⦋3⦌ ⦋1⦌).obj T = s
      show -c ((s.obj.g 1 2).x 0 1) ((s.obj.g 2 3).x 0 1) +
            -c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 3).x 0 1) =
          -c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 2).x 0 1) +
            -c ((s.obj.g 0 2).x 0 1) ((s.obj.g 2 3).x 0 1)
      rw [← s.obj.isPairFun 0 1 2, ← s.obj.isPairFun 1 2 3, Twisted.mul_x, Twisted.mul_x]
      simp only [Pi.add_apply, map_add, AddMonoidHom.add_apply]
      abel)
    (interchange_eq := fun T => by
      have hc := fun f : ⦋1⦌ ⟶ ⦋2⦌ => Functor.congr_obj (R.column_eq f) T
      simp only [Functor.comp_obj] at hc
      simp only [← compositeIsoAt_id]
      refine Labelled.interchange_ext (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T)
        (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T)
        (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ _)
        (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ _)
        (R.label_compositeIsoAt (fun _ => rfl) _ _ _ _ _)
        (R.label_horizontalIsoAt (fun _ => rfl) _ _ _ _ _ T) (R.deg_cell _ _ T)
        (R.deg_cell _ _ T) ?_
      rw [hc, hc, hc, AddMonoidHom.flip_apply]
      generalize (R.grid ⦋2⦌ ⦋2⦌).obj T = s
      show -c ((s.obj.g 0 1).x 1 2) ((s.obj.g 1 2).x 1 2) +
            -c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 2).x 0 1) + -(s.obj.g 0 2).φ 0 1 2 =
          c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 2).x 1 2) +
            (-(s.obj.g 0 1).φ 0 1 2 + -(s.obj.g 1 2).φ 0 1 2 +
              -c ((s.obj.g 0 1).x 0 2) ((s.obj.g 1 2).x 0 2))
      rw [← (s.obj.g 0 1).x_add 0 1 2, ← (s.obj.g 1 2).x_add 0 1 2, ← s.obj.isPairFun 0 1 2,
        Twisted.mul_φ]
      simp only [map_add, AddMonoidHom.add_apply]
      abel)

/-- When the diagonal grids are read, comparisons with the values of the reading force the
transposed bicharacter. -/
theorem eq_flip (C : GridComparisons X x (Labelled b)) (hr : C.realize = R.realize)
    (hτ : ∀ T, Labelled.label (C.tensorIso.hom.app T) = R.columnValue T)
    (hη : ∀ T, Labelled.label (C.horizontalIso.hom.app T) = R.rowValue T)
    (hdiag : ∀ g h : A, ∃ T, (R.grid ⦋2⦌ ⦋2⦌).obj T = diagonalGrid g h) :
    b = c.flip := by
  obtain ⟨⟨r, _, τ, _, _, _, _⟩, η, _, _, _, _, _, _, _, hI⟩ := C
  obtain rfl : r = R.realize := hr
  ext h g
  obtain ⟨T, hT⟩ := hdiag g h
  have hc := fun f : ⦋1⦌ ⟶ ⦋2⦌ => Functor.congr_obj (R.column_eq f) T
  simp only [Functor.comp_obj] at hc
  have hI' := hI T
  simp only [← compositeIsoAt_id] at hI'
  have hT' := Labelled.interchange_labels hI' (R.label_horizontalIsoAt hη _ _ _ _ _ T)
    (R.label_horizontalIsoAt hη _ _ _ _ _ T) (R.label_compositeIsoAt hτ _ _ _ _ _)
    (R.label_compositeIsoAt hτ _ _ _ _ _) (R.label_compositeIsoAt hτ _ _ _ _ _)
    (R.label_horizontalIsoAt hη _ _ _ _ _ T) (R.deg_cell _ _ T) (R.deg_cell _ _ T)
  rw [hc, hc, hc, hT] at hT'
  obtain ⟨h₁, h₂⟩ := diagonalGrid_steps (c := c) g h
  generalize diagonalGrid (c := c) g h = s at h₁ h₂ hT'
  change -c ((s.obj.g 0 1).x 1 2) ((s.obj.g 1 2).x 1 2) +
        -c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 2).x 0 1) + -(s.obj.g 0 2).φ 0 1 2 =
      b ((s.obj.g 1 2).x 1 2) ((s.obj.g 0 1).x 0 1) +
        (-(s.obj.g 0 1).φ 0 1 2 + -(s.obj.g 1 2).φ 0 1 2 +
          -c ((s.obj.g 0 1).x 0 2) ((s.obj.g 1 2).x 0 2)) at hT'
  rw [← s.obj.isPairFun 0 1 2, Twisted.mul_φ, h₁, h₂] at hT'
  simp at hT'
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hT'.symm)

/-- A comparison through a corrected cocycle compares every composite of two cells in a column
through it. -/
theorem label_compositeIsoAt_add
    {τ : (edgeFunctor (X.homSpace x x) (X.idHom x) R.realize
          (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor (X.homSpace x x) (X.idHom x) R.realize
          (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor (Labelled b) ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) R.realize (SimplexCategory.δ (1 : Fin 3))}
    (f : A → A → B)
    (hτ : ∀ T, Labelled.label (τ.hom.app T) = R.columnValue T +
      f ((((R.chain ⦋2⦌).obj T).obj.g 0 1).x 1 2) ((((R.chain ⦋2⦌).obj T).obj.g 0 1).x 0 1))
    {a : SimplexCategory}
    (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    Labelled.label
        (compositeIsoAt (X.homSpace x x) (X.idHom x) R.realize τ φ hp hq hr T).hom =
      -(((R.chain a).obj T).obj.g 0 1).φ (φ.toOrderHom 0) (φ.toOrderHom 1) (φ.toOrderHom 2) +
        f ((((R.chain a).obj T).obj.g 0 1).x (φ.toOrderHom 1) (φ.toOrderHom 2))
          ((((R.chain a).obj T).obj.g 0 1).x (φ.toOrderHom 0) (φ.toOrderHom 1)) := by
  have e := Functor.congr_obj (R.chain_map φ) T
  simp only [Functor.comp_obj] at e
  simp [compositeIsoAt, R.label_edgeCompIso, hτ, R.columnValue_map, e]
  rfl

/-- A comparison through a corrected bicharacter compares every composite of two cells along the
object through it. -/
theorem label_horizontalIsoAt_add
    {η : (cellFunctor X x R.realize (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x R.realize (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙
          tensor (Labelled b) ≅
      cellFunctor X x R.realize (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)}
    (φ ψ : A →+ B)
    (hη : ∀ T, Labelled.label (η.hom.app T) = R.rowValue T +
      (φ ((((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 0 1).x 0 1) +
        ψ ((((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 1 2).x 0 1)))
    {a a' : SimplexCategory}
    (θ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ θ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ θ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ θ = r) (T : hoCat (gridSpace X x a a')) :
    Labelled.label (horizontalIsoAt X x R.realize η θ g hp hq hr T).hom =
      -c ((((R.grid a a').obj T).obj.g (θ.toOrderHom 0) (θ.toOrderHom 1)).x
          (g.toOrderHom 0) (g.toOrderHom 1))
        ((((R.grid a a').obj T).obj.g (θ.toOrderHom 1) (θ.toOrderHom 2)).x
          (g.toOrderHom 0) (g.toOrderHom 1)) +
      (φ ((((R.grid a a').obj T).obj.g (θ.toOrderHom 0) (θ.toOrderHom 1)).x
          (g.toOrderHom 0) (g.toOrderHom 1)) +
        ψ ((((R.grid a a').obj T).obj.g (θ.toOrderHom 1) (θ.toOrderHom 2)).x
          (g.toOrderHom 0) (g.toOrderHom 1))) := by
  have e := Functor.congr_obj (R.grid_map θ g) T
  simp only [Functor.comp_obj] at e
  simp [horizontalIsoAt, R.label_cellCompIso, hη, R.rowValue_map, e]
  rfl

/-- A correction of the cocycle in the comparison of composition is a cocycle. -/
theorem isCocycle_of_endComparisons
    (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b)) (hr : C.realize = R.realize)
    (f : A → A → B)
    (hτ : ∀ T, Labelled.label (C.tensorIso.hom.app T) = R.columnValue T +
      f ((((R.chain ⦋2⦌).obj T).obj.g 0 1).x 1 2) ((((R.chain ⦋2⦌).obj T).obj.g 0 1).x 0 1))
    (hchain : ∀ s, ∃ T, (R.chain ⦋3⦌).obj T = s) (p q r : A) :
    f q r + f p (q + r) = f p q + f (p + q) r := by
  obtain ⟨G, _, τ, _, hassoc, _, _⟩ := C
  obtain rfl : G = R.realize := hr
  obtain ⟨T, hT⟩ := hchain (tripleChain (c := c) p q r)
  have h := Labelled.associator_labels (hassoc T)
    (R.label_compositeIsoAt_add f hτ _ _ _ _ T) (R.label_compositeIsoAt_add f hτ _ _ _ _ T)
    (R.label_compositeIsoAt_add f hτ _ _ _ _ T) (R.label_compositeIsoAt_add f hτ _ _ _ _ T)
  rw [hT] at h
  obtain ⟨h₁₂, h₁₃, h₀₁, h₂₃, h₀₂⟩ := tripleChain_edges (c := c) p q r
  generalize tripleChain (c := c) p q r = s at h h₁₂ h₁₃ h₀₁ h₂₃ h₀₂
  change -(s.obj.g 0 1).φ 0 1 2 + f ((s.obj.g 0 1).x 1 2) ((s.obj.g 0 1).x 0 1) +
        (-(s.obj.g 0 1).φ 0 2 3 + f ((s.obj.g 0 1).x 2 3) ((s.obj.g 0 1).x 0 2)) =
      -(s.obj.g 0 1).φ 1 2 3 + f ((s.obj.g 0 1).x 2 3) ((s.obj.g 0 1).x 1 2) +
        (-(s.obj.g 0 1).φ 0 1 3 + f ((s.obj.g 0 1).x 1 3) ((s.obj.g 0 1).x 0 1)) at h
  rw [add_add_add_comm, ← neg_add, add_add_add_comm (-(s.obj.g 0 1).φ 1 2 3), ← neg_add,
    (s.obj.g 0 1).cocycle, add_right_inj, h₁₂, h₁₃, h₀₁, h₂₃, h₀₂] at h
  exact h

/-- A correction of the comparison of composition along the object by a homomorphism in either
cell vanishes. -/
theorem eq_zero_of_loopComparisons (C : GridComparisons X x (Labelled b))
    (hr : C.realize = R.realize) (φ ψ : A →+ B)
    (hη : ∀ T, Labelled.label (C.horizontalIso.hom.app T) = R.rowValue T +
      (φ ((((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 0 1).x 0 1) +
        ψ ((((R.grid ⦋2⦌ ⦋1⦌).obj T).obj.g 1 2).x 0 1)))
    (hgrid : ∀ s, ∃ T, (R.grid ⦋1⦌ ⦋1⦌).obj T = s)
    (hpoint : Subsingleton (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))) :
    φ = 0 ∧ ψ = 0 := by
  obtain ⟨⟨G, _, _, _, _, _, _⟩, η, υ, hl, hr', _, _, _⟩ := C
  obtain rfl : G = R.realize := hr
  have left : ∀ T, ∃ T', Labelled.label (υ.hom.app T') +
      ψ (degree ((R.grid ⦋1⦌ ⦋1⦌).obj T)) = 0 := fun T => by
    refine ⟨(hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T, ?_⟩
    have h := Labelled.leftUnitor_labels (hl T) (R.label_cellCompIso _ _ _ _ T)
      (R.label_horizontalIsoAt_add φ ψ hη _ _ _ _ _ T)
    generalize (R.grid ⦋1⦌ ⦋1⦌).obj T = s at h ⊢
    change _ + (-c ((s.obj.g 0 0).x 0 1) ((s.obj.g 0 1).x 0 1) +
      (φ ((s.obj.g 0 0).x 0 1) + ψ ((s.obj.g 0 1).x 0 1))) = 0 at h
    rw [IsPairFun.apply_self s.obj.isPairFun] at h
    simpa [degree] using h
  have right : ∀ T, ∃ T', Labelled.label (υ.hom.app T') +
      φ (degree ((R.grid ⦋1⦌ ⦋1⦌).obj T)) = 0 := fun T => by
    refine ⟨(hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T, ?_⟩
    have h := Labelled.rightUnitor_labels (hr' T) (R.label_cellCompIso _ _ _ _ T)
      (R.label_horizontalIsoAt_add φ ψ hη _ _ _ _ _ T)
    generalize (R.grid ⦋1⦌ ⦋1⦌).obj T = s at h ⊢
    change _ + (-c ((s.obj.g 0 1).x 0 1) ((s.obj.g 1 1).x 0 1) +
      (φ ((s.obj.g 0 1).x 0 1) + ψ ((s.obj.g 1 1).x 0 1))) = 0 at h
    rw [IsPairFun.apply_self s.obj.isPairFun 1] at h
    simpa [degree] using h
  obtain ⟨T₀, hT₀⟩ := hgrid (cellGrid (c := c) 0)
  obtain ⟨T', h₀⟩ := left T₀
  rw [hT₀, degree_cellGrid, map_zero, add_zero] at h₀
  refine ⟨AddMonoidHom.ext fun g => ?_, AddMonoidHom.ext fun g => ?_⟩ <;>
    obtain ⟨T, hT⟩ := hgrid (cellGrid (c := c) g)
  · obtain ⟨T'', h⟩ := right T
    rw [hT, degree_cellGrid, hpoint.elim T'' T', h₀, zero_add] at h
    exact h
  · obtain ⟨T'', h⟩ := left T
    rw [hT, degree_cellGrid, hpoint.elim T'' T', h₀, zero_add] at h
    exact h

end Reading

/-- The configurations of the double delooping read its chains and grids. -/
def reading (c b : A →+ A →+ B) : Reading (space c) (point c) c b where
  realize := realizeLoops b
  chain := chainConfig
  grid := gridConfig
  edge_eq f := edgeFunctor_eq b f
  cell_eq f g := cellFunctor_eq b f g
  chain_map φ := chainConfig_endChainsMap φ
  grid_map φ ψ := gridConfig_gridMap φ ψ
  column_eq f := chainConfig_gridColumn f

/-- The comparisons for the double delooping of a bicharacter `c`: the endomorphisms of the
identity of its object form the braided category of the transposed bicharacter. -/
def comparisons (c : A →+ A →+ B) :
    GridComparisons (space c) (point c) (Labelled c.flip) :=
  (reading c c.flip).comparisons (isEquivalence_realizeLoops c.flip)

/-- The map from the grids to the configurations is an isomorphism. -/
theorem isIso_gridFst (a b : SimplexCategory) : IsIso (gridFst (c := c) a b) := by
  have h : ∀ a : SimplexCategory, IsIso (chainsFst (Y := space c) (point c) a) := fun a =>
    isIso_hoPullbackFunctor_fst
      (fun j => IsTerminal.isTerminalObj ((evaluation _ SSet.{u}).obj j) _
        (isTerminalPi _ fun _ => isTerminalOfLevels (isTerminalFirst c))) _ _
  have h' : IsIso ((curryMap (chainsFst (Y := space c) (point c) a)).app (op b)) :=
    have := h a
    isIso_curryMap_app _ b
  have h₂ : IsIso (chainsFst (idChain (space c) (point c) a) b) := by
    refine isIso_hoPullbackFunctor_fst (fun j => IsTerminal.isTerminalObj
      ((evaluation _ SSet.{u}).obj j) _ (isTerminalPi _ fun _ =>
        isTerminalOfLevels fun k => ?_)) _ _
    have := h a
    have := isIso_curryMap_app (chainsFst (Y := space c) (point c) a) ⦋0⦌
    exact IsTerminal.ofIso (isTerminalGridLevel c a k)
      (asIso (((curryMap (chainsFst (Y := space c) (point c) a)).app (op ⦋0⦌) ≫
        (levelIso c a ⦋0⦌).hom).app k)).symm
  have h₃ := @IsIso.comp_isIso _ _ _ _ _ _ (levelIso c a b).hom h' inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ h₃

/-- Every configuration is the configuration of a grid. -/
theorem exists_gridConfig_eq (a b : SimplexCategory) (s : Grid c a b) :
    ∃ T, (gridConfig a b).obj T = s := by
  have := isIso_gridFst (c := c) a b
  have e := Functor.congr_obj (congrArg hoCat.map (IsIso.inv_hom_id (gridFst (c := c) a b)))
    (hoCat.mk (X := ofSimplicial.obj (isoNerve (Grid c a b))) (isoNervePoint s))
  rw [hoCat.map_comp, hoCat.map_id] at e
  exact ⟨_, (congrArg (isoNerveHoInv (Grid c a b)).obj e).trans rfl⟩

/-- The map from the chains of endomorphisms to the configurations is an isomorphism. -/
theorem isIso_chainFst (a : SimplexCategory) : IsIso (chainFst (c := c) a) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_hoPullbackFunctor_fst (fun j => IsTerminal.isTerminalObj
      ((evaluation _ SSet.{u}).obj j) _
        (isTerminalPi _ fun _ => isTerminalOfLevels (isTerminalColumn c))) _ _)
    (isIso_rowFst c a)

/-- Every configuration in one column is the configuration of a chain. -/
theorem exists_chainConfig_eq (a : SimplexCategory) (s : Grid c ⦋1⦌ a) :
    ∃ T, (chainConfig a).obj T = s := by
  have := isIso_chainFst (c := c) a
  have e := Functor.congr_obj (congrArg hoCat.map (IsIso.inv_hom_id (chainFst (c := c) a)))
    (hoCat.mk (X := ofSimplicial.obj (isoNerve (Grid c ⦋1⦌ a))) (isoNervePoint s))
  rw [hoCat.map_comp, hoCat.map_id] at e
  exact ⟨_, (congrArg (isoNerveHoInv (Grid c ⦋1⦌ a)).obj e).trans rfl⟩

/-- There is one grid with a side of length zero. -/
theorem subsingleton_hoCat_gridSpace :
    Subsingleton (hoCat (gridSpace (space c) (point c) ⦋0⦌ ⦋1⦌)) := by
  have := isIso_gridFst (c := c) ⦋0⦌ ⦋1⦌
  refine ⟨fun S T => ?_⟩
  have e : (hoCat.map (gridFst ⦋0⦌ ⦋1⦌)).obj S = (hoCat.map (gridFst ⦋0⦌ ⦋1⦌)).obj T := by
    rw [← classHoFunctor_obj_isoNerveHoObj (Grid c ⦋0⦌ ⦋1⦌) ((hoCat.map (gridFst ⦋0⦌ ⦋1⦌)).obj S),
      ← classHoFunctor_obj_isoNerveHoObj (Grid c ⦋0⦌ ⦋1⦌) ((hoCat.map (gridFst ⦋0⦌ ⦋1⦌)).obj T)]
    exact congrArg _ ((subsingleton_grid (c := c) (Or.inl rfl)).1.elim _ _)
  have key : ∀ U, (hoCat.map (inv (gridFst (c := c) ⦋0⦌ ⦋1⦌))).obj
      ((hoCat.map (gridFst ⦋0⦌ ⦋1⦌)).obj U) = U := fun U => by
    rw [← Functor.comp_obj, ← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]
    rfl
  rw [← key S, ← key T, e]

end BicharacterLoops

end HigherFusion

end
