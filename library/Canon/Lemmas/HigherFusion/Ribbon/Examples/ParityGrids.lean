import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps
import Canon.Lemmas.HigherFusion.Ribbon.Examples.LoopExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParityLines
import Canon.Lemmas.HigherCat.BarCells

/-!
# Grids of lines with a parity

A labelling of the boxes of a grid by parities, with labellings as its automorphisms, gives a
grid of lines with a parity, strictly naturally in the operators, and this is an equivalence onto
the groupoid of the grids constant in the last direction: every chain of grids of lines is
isomorphic to the constant one of the parities on its unit squares.

## Main definitions

* `HigherFusion.ParityGrid.Labelled m`: the groupoid of labellings.
* `HigherFusion.ParityGrid.toGrids k`: their grids, constant in the last direction.

## Main results

* `HigherFusion.ParityGrid.toGrids_naturality`: naturality in the operators.
* `HigherFusion.ParityGrid.isEquivalence_toGrids`: every level of the grids is that of labellings.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion.ParityGrid

variable {m m' : Fin 2 → SimplexCategory}

/-- A labelling of the boxes of a grid by parities. -/
@[ext]
structure Labelled (m : Fin 2 → SimplexCategory) where
  /-- The labelling. -/
  label : LoopExample.labels (ZMod 2) m

/-- The labellings, with labellings as automorphisms. -/
instance category : SmallCategory (Labelled m) where
  Hom x y := {_l : LoopExample.labels (ZMod 2) m // x.label = y.label}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.1 + g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (zero_add f.1)
  comp_id f := Subtype.ext (add_zero f.1)
  assoc f g h := Subtype.ext (add_assoc f.1 g.1 h.1)

/-- They form a groupoid. -/
instance isGroupoid : IsGroupoid (Labelled m) where
  all_isIso f := ⟨⟨⟨-f.1, f.2.symm⟩, Subtype.ext (add_neg_cancel f.1),
    Subtype.ext (neg_add_cancel f.1)⟩⟩

/-- The morphisms of equalities are zero. -/
theorem eqToHom_val {x y : Labelled m} (h : x = y) : (eqToHom h).1 = 0 := by
  subst h
  rfl

/-- Pullback of labellings along operators, as a homomorphism. -/
def pullLabel (θ : m' ⟶ m) :
    LoopExample.labels (ZMod 2) m →+ LoopExample.labels (ZMod 2) m' :=
  AddMonoidHom.mk' (fun f => (⟨_, f.2.comp_map θ⟩ : LoopExample.labels (ZMod 2) m'))
    fun _ _ => rfl

/-- Pullback of labellings along operators. -/
def pull (θ : m' ⟶ m) : Labelled m ⥤ Labelled m' where
  obj x := ⟨pullLabel θ x.label⟩
  map f := ⟨pullLabel θ f.1, congrArg (pullLabel θ) f.2⟩
  map_id _ := Subtype.ext (map_zero (pullLabel θ))
  map_comp f g := Subtype.ext (map_add (pullLabel θ) f.1 g.1)

/-- The values of a labelling on rectangles. -/
@[ext]
structure Rect (a b : SimplexCategory) where
  /-- The value on a rectangle. -/
  val : Fin (a.len + 1) → Fin (a.len + 1) → Fin (b.len + 1) → Fin (b.len + 1) → ZMod 2
  /-- It vanishes on rectangles degenerate in the first direction. -/
  deg_fst : ∀ i i' j', val i i i' j' = 0
  /-- It vanishes on rectangles degenerate in the second direction. -/
  deg_snd : ∀ i j i', val i j i' i' = 0
  /-- It adds along the first direction. -/
  add_fst : ∀ {i y j}, i ≤ y → y ≤ j → ∀ i' j', val i y i' j' + val y j i' j' = val i j i' j'
  /-- It adds along the second direction. -/
  add_snd : ∀ i j {i' y j'}, i' ≤ y → y ≤ j' → val i j i' y + val i j y j' = val i j i' j'

/-- The vertex with two coordinates. -/
def corner (i : Fin ((m 0).len + 1)) (j : Fin ((m 1).len + 1)) : GridVertex m
  | 0 => i
  | 1 => j

/-- An updated corner is a corner. -/
theorem update_corner (i y : Fin ((m 0).len + 1)) (i' y' : Fin ((m 1).len + 1)) :
    Function.update (corner i i') 0 y = corner y i' ∧
      Function.update (corner i i') 1 y' = corner i y' := by
  constructor <;> funext t <;> fin_cases t <;> simp [Function.update, corner]

/-- The values on rectangles of a labelling. -/
def rect (β : LoopExample.labels (ZMod 2) m) : Rect (m 0) (m 1) where
  val i j i' j' := β.1 (corner i i') (corner j j')
  deg_fst _ _ _ := β.2.1 _ _ ⟨0, le_rfl⟩
  deg_snd _ _ _ := β.2.1 _ _ ⟨1, le_rfl⟩
  add_fst {i y j} h h' i' j' := by
    refine ((β.2.2 0 (corner i i') (corner j j') y h h').trans ?_).symm
    rw [(update_corner j y j' j').1, (update_corner i y i' i').1]
  add_snd i j {i' y j'} h h' := by
    refine ((β.2.2 1 (corner i i') (corner j j') y h h').trans ?_).symm
    rw [(update_corner j j j' y).2, (update_corner i i i' y).2]

/-- Restriction of values on rectangles. -/
def Rect.restrict {a a' b b' : SimplexCategory} (B : Rect a b) (θ : a' ⟶ a) (θ' : b' ⟶ b) :
    Rect a' b' where
  val i j i' j' := B.val (θ.toOrderHom i) (θ.toOrderHom j) (θ'.toOrderHom i') (θ'.toOrderHom j')
  deg_fst _ _ _ := B.deg_fst _ _ _
  deg_snd _ _ _ := B.deg_snd _ _ _
  add_fst h h' _ _ := B.add_fst (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h') _ _
  add_snd _ _ {_ _ _} h h' := B.add_snd _ _ (θ'.toOrderHom.monotone h) (θ'.toOrderHom.monotone h')

/-- The values on rectangles are natural in operators. -/
theorem rect_pull (θ : m' ⟶ m) (β : LoopExample.labels (ZMod 2) m) :
    rect (pullLabel θ β) = (rect β).restrict (θ 0) (θ 1) := by
  have h : ∀ i j, GridVertex.map θ (corner i j) =
      corner ((θ 0).toOrderHom i) ((θ 1).toOrderHom j) := fun i j => by
    funext t
    fin_cases t <;> rfl
  refine Rect.ext (funext fun i => funext fun j => funext fun i' => funext fun j' => ?_)
  exact congrArg₂ β.1 (h i i') (h j j')

/-- The scalars of the structure of a product of two chains are the sums. -/
theorem rowTensor_val {a : SimplexCategory} (X Y : Chain ParityLine a) :
    letI := rowMonoidal ParityLine a
    (∀ i, ((X ⊗ Y).unit i).hom.1 = (X.unit i).hom.1 + (Y.unit i).hom.1) ∧
      ∀ {i j k : Fin (a.len + 1)} (h : i ≤ j) (h' : j ≤ k),
        ((X ⊗ Y).mul h h').hom.1 = (X.mul h h').hom.1 + (Y.mul h h').hom.1 := by
  constructor
  · intro i
    exact zero_add _
  · intro i j k h h'
    change (0 : ZMod 2) + (-0 + (-0 + (0 + -0))) + ((X.mul h h').hom.1 + (Y.mul h h').hom.1) = _
    simp

variable {a b : SimplexCategory}

/-- The chain of the first direction over an interval of the second. -/
def rowChain (B : Rect a b) (i' j' : Fin (b.len + 1)) : Chain ParityLine a where
  obj {i j} _ := ⟨B.val i j i' j'⟩
  unit i := ParityLine.isoMk 0 (B.deg_fst i i' j').symm
  mul h h' := ParityLine.isoMk 0 (B.add_fst h h' i' j')
  assoc _ _ _ := ParityLine.hom_ext rfl
  left_unit _ := ParityLine.hom_ext rfl
  right_unit _ := ParityLine.hom_ext rfl

/-- The product of the chains over adjacent intervals. -/
def rowMul (B : Rect a b) {i' y j' : Fin (b.len + 1)} (h : i' ≤ y) (h' : y ≤ j') :
    letI := rowMonoidal ParityLine a
    rowChain B i' y ⊗ rowChain B y j' ≅ rowChain B i' j' :=
  letI := rowMonoidal ParityLine a
  Chain.isoMk (fun {i j} _ => ParityLine.isoMk 0 (B.add_snd i j h h'))
    (fun i => ParityLine.hom_ext (by
      change ((rowChain B i' y ⊗ rowChain B y j').unit i).hom.1 + 0 = 0
      rw [(rowTensor_val _ _).1]
      rfl))
    fun {i j k} g g' => ParityLine.hom_ext (by
      change ((rowChain B i' y ⊗ rowChain B y j').mul g g').hom.1 + 0 = 0 + 0 + 0
      rw [(rowTensor_val _ _).2]
      rfl)

/-- The unit chain is that of a degenerate interval. -/
def rowUnit (B : Rect a b) (i' : Fin (b.len + 1)) :
    letI := rowMonoidal ParityLine a
    𝟙_ (Chain ParityLine a) ≅ rowChain B i' i' :=
  letI := rowMonoidal ParityLine a
  Chain.isoMk (fun {i j} _ => ParityLine.isoMk 0 (B.deg_snd i j i').symm)
    (fun _ => ParityLine.hom_ext rfl) fun _ _ => ParityLine.hom_ext rfl

/-- The grid of values on rectangles. -/
def grid (B : Rect a b) : Grid ParityLine a b :=
  letI := rowMonoidal ParityLine a
  { obj := fun {i' j'} _ => rowChain B i' j'
    unit := rowUnit B
    mul := fun h h' => rowMul B h h'
    assoc := fun _ _ _ => Chain.hom_ext fun _ => ParityLine.hom_ext rfl
    left_unit := fun _ => Chain.hom_ext fun _ => ParityLine.hom_ext rfl
    right_unit := fun _ => Chain.hom_ext fun _ => ParityLine.hom_ext rfl }

/-- The morphism of chains of values on rectangles. -/
def rowHom (l : Rect a b) {B C : Rect a b} (e : B = C) (i' j' : Fin (b.len + 1)) :
    rowChain B i' j' ⟶ rowChain C i' j' where
  app {i j} _ := ⟨l.val i j i' j', congrArg (fun x => x.val i j i' j') e⟩
  unit_app i := ParityLine.hom_ext ((zero_add _).trans (l.deg_fst i i' j'))
  mul_app h h' := ParityLine.hom_ext
    ((zero_add _).trans ((l.add_fst h h' i' j').symm.trans (add_zero _).symm))

/-- The morphism of grids of values on rectangles. -/
def gridHom (l : Rect a b) {B C : Rect a b} (e : B = C) : grid B ⟶ grid C :=
  letI := rowMonoidal ParityLine a
  { app := fun {i' j'} _ => rowHom l e i' j'
    unit_app := fun i' => Chain.hom_ext fun {i j} _ =>
      ParityLine.hom_ext ((zero_add _).trans (l.deg_snd i j i'))
    mul_app := fun h h' => Chain.hom_ext fun {i j} _ =>
      ParityLine.hom_ext ((zero_add _).trans ((l.add_snd i j h h').symm.trans (add_zero _).symm)) }

/-- The grids of labellings. -/
def gridFunctor (m : Fin 2 → SimplexCategory) : Labelled m ⥤ Grid ParityLine (m 0) (m 1) where
  obj x := grid (rect x.label)
  map f := gridHom (rect f.1) (congrArg rect f.2)
  map_id _ := letI := rowMonoidal ParityLine (m 0)
    Chain.hom_ext fun _ => Chain.hom_ext fun _ => ParityLine.hom_ext rfl
  map_comp _ _ := letI := rowMonoidal ParityLine (m 0)
    Chain.hom_ext fun _ => Chain.hom_ext fun _ => ParityLine.hom_ext rfl

/-- The grids of pulled back labellings are the restricted grids. -/
theorem gridFunctor_naturality (θ : m' ⟶ m) :
    pull θ ⋙ gridFunctor m' = gridFunctor m ⋙ Grid.restrict (θ 0) (θ 1) := by
  have hh : ∀ {l l' B B' C C' : Rect (m' 0) (m' 1)} (e : B = C) (e' : B' = C'), l = l' → B = B' →
      C = C' → HEq (gridHom l e) (gridHom l' e') := by
    rintro l _ B _ C _ e e' rfl rfl rfl
    rfl
  have hg : ∀ B : Rect (m 0) (m 1),
      grid (B.restrict (θ 0) (θ 1)) = (Grid.restrict (θ 0) (θ 1)).obj (grid B) := fun _ => rfl
  refine CategoryTheory.Functor.hext
    (fun x => (congrArg grid (rect_pull θ x.label)).trans (hg _)) fun x y f => ?_
  exact hh (congrArg rect (congrArg (pullLabel θ) f.2))
    (congrArg (fun B : Rect (m 0) (m 1) => B.restrict (θ 0) (θ 1)) (congrArg rect f.2))
    (rect_pull θ f.1) (rect_pull θ x.label) (rect_pull θ y.label)

variable (k : (Fin 3 → SimplexCategory)ᵒᵖ)

/-- The grids of labellings, constant in the last direction. -/
def toGrids : Labelled ((initFunctor 2).obj k.unop) ⥤ ((gridDiagram ParityLine).obj k : Cat) where
  obj x := ⟨(Functor.const _).obj ((gridFunctor _).obj x)⟩
  map f :=
    ⟨(Functor.const _).mapIso ((gridFunctor _).mapIso
      (@asIso (Labelled ((initFunctor 2).obj k.unop)) _ _ _ f (IsGroupoid.all_isIso f)))⟩
  map_id x := Core.hom_ext (NatTrans.ext (funext fun _ => (gridFunctor _).map_id x))
  map_comp f g := Core.hom_ext (NatTrans.ext (funext fun _ => (gridFunctor _).map_comp f g))

variable {k}

/-- The grids of labellings are natural in the operators. -/
theorem toGrids_naturality {k' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    pull ((initFunctor 2).map f.unop) ⋙ toGrids k' =
      toGrids k ⋙ ((gridDiagram ParityLine).map f).toFunctor := by
  have h := gridFunctor_naturality ((initFunctor 2).map f.unop)
  refine CategoryTheory.Functor.hext (fun x => congrArg Core.mk ?_) fun x y g => ?_
  · exact congrArg (Functor.const (Fin ((k'.unop 2).len + 1))).obj (Functor.congr_obj h x)
  · have hh : ∀ {u v u' v' : Grid ParityLine (k'.unop 0) (k'.unop 1)} (i : u ≅ v) (i' : u' ≅ v'),
        u = u' → v = v' → HEq i.hom i'.hom →
        HEq (⟨(Functor.const (Fin ((k'.unop 2).len + 1))).mapIso i⟩ :
            (Core.mk ((Functor.const _).obj u)) ⟶ Core.mk ((Functor.const _).obj v))
          (⟨(Functor.const (Fin ((k'.unop 2).len + 1))).mapIso i'⟩ :
            (Core.mk ((Functor.const _).obj u')) ⟶ Core.mk ((Functor.const _).obj v')) := by
      rintro u v _ _ i i' rfl rfl e
      rw [Iso.ext (eq_of_heq e)]
    exact hh _ ((Grid.restrict _ _).mapIso _) (Functor.congr_obj h x) (Functor.congr_obj h y)
      (Functor.hcongr_hom h g)

/-- The value of the grids of labellings at a unit square. -/
theorem gap_toGrids {x y : Labelled ((initFunctor 2).obj k.unop)} (f : x ⟶ y)
    (c : GridCell ((initFunctor 2).obj k.unop)) (t : Fin ((k.unop 2).len + 1)) :
    ((gridDiagram.gap (c 0) (c 1) t).obj ((toGrids k).obj x)).deg =
        x.label.1 c.low c.high ∧
      ((gridDiagram.gap (c 0) (c 1) t).map ((toGrids k).map f)).1 = f.1.1 c.low c.high := by
  have e : corner (c 0).castSucc (c 1).castSucc = c.low ∧
      corner (c 0).succ (c 1).succ = c.high := by
    constructor <;> funext t <;> fin_cases t <;> rfl
  exact ⟨congrArg₂ x.label.1 e.1 e.2, congrArg₂ f.1.1 e.1 e.2⟩

/-- The cell of two unit intervals. -/
def cellOf (r : Fin (k.unop 0).len) (s : Fin (k.unop 1).len) :
    GridCell ((initFunctor 2).obj k.unop)
  | 0 => r
  | 1 => s

/-- A value of the grids does not change its parity along the last direction. -/
theorem deg_gap_obj (x : ((gridDiagram ParityLine).obj k : Cat)) (r : Fin (k.unop 0).len)
    (s : Fin (k.unop 1).len) (t : Fin ((k.unop 2).len + 1)) :
    ((gridDiagram.gap r s 0).obj x).deg = ((gridDiagram.gap r s t).obj x).deg :=
  ((Grid.gap r s).map (x.of.map (homOfLE (Fin.zero_le t)))).2

/-- **Every level of the grids is that of labellings.** -/
theorem isEquivalence_toGrids (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (toGrids k).IsEquivalence := by
  let K := (initFunctor 2).obj k.unop
  refine { faithful := ⟨fun {x y} f g h => ?_⟩, full := ⟨fun {x y} u => ?_⟩
           essSurj := ⟨fun z => ?_⟩ }
  · refine Subtype.ext (Subtype.ext (f.1.2.ext_of_cells g.1.2 fun c => ?_))
    exact ((gap_toGrids f c 0).2.symm.trans (congrArg Subtype.val
      (congrArg (gridDiagram.gap (c 0) (c 1) 0).map h))).trans (gap_toGrids g c 0).2
  · let v : GridCell K → ZMod 2 := fun c => ((gridDiagram.gap (c 0) (c 1) 0).map u).1
    let l : LoopExample.labels (ZMod 2) K :=
      ⟨((barSet.cellsEquiv (ZMod 2) K).symm v).1, ((barSet.cellsEquiv (ZMod 2) K).symm v).2⟩
    have hl : ∀ c : GridCell K, l.1 c.low c.high = v c := fun c =>
      congrFun ((barSet.cellsEquiv (ZMod 2) K).apply_symm_apply v) c
    have e : x.label = y.label := Subtype.ext (x.label.2.ext_of_cells y.label.2 fun c => by
      refine (gap_toGrids (𝟙 x) c 0).1.symm.trans ?_
      exact ((gridDiagram.gap (c 0) (c 1) 0).map u).2.trans (gap_toGrids (𝟙 y) c 0).1)
    refine ⟨⟨l, e⟩, gridDiagram.hom_ext_gap fun r s t => ParityLine.hom_ext ?_⟩
    refine (gap_toGrids (x := x) (y := y) ⟨l, e⟩ (cellOf r s) t).2.trans ((hl _).trans ?_)
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      refine ih.trans ?_
      have h := congrArg Subtype.val (gridDiagram.step_naturality u t
        (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s))
      exact ((zero_add _).symm.trans (h.trans (add_zero _))).symm
  · let v : GridCell K → ZMod 2 := fun c => ((gridDiagram.gap (c 0) (c 1) 0).obj z).deg
    let x : Labelled K := ⟨⟨((barSet.cellsEquiv (ZMod 2) K).symm v).1,
      ((barSet.cellsEquiv (ZMod 2) K).symm v).2⟩⟩
    have hx : ∀ r s, x.label.1 (cellOf r s).low (cellOf r s).high =
        ((gridDiagram.gap r s 0).obj z).deg := fun r s =>
      congrFun ((barSet.cellsEquiv (ZMod 2) K).apply_symm_apply v) (cellOf r s)
    obtain ⟨f, -⟩ := gridDiagram.existsUnique_hom_gap (x := (toGrids k).obj x) (y := z)
      (fun r s t => ParityLine.isoMk ((Grid.gap r s).map (z.of.map (homOfLE (Fin.zero_le t)))).1
        ((gap_toGrids (𝟙 x) (cellOf r s) t).1.trans ((hx r s).trans (deg_gap_obj z r s t))))
      fun r s t => ParityLine.hom_ext (by
        refine (zero_add _).trans ?_
        exact (congrArg Subtype.val (((congrArg (Grid.gap r s).map ((congrArg z.of.map
          (Subsingleton.elim (homOfLE (Fin.zero_le t.succ))
            (homOfLE (Fin.zero_le t.castSucc) ≫ homOfLE (Fin.castSucc_le_succ t)))).trans
              (z.of.map_comp _ _))).trans ((Grid.gap r s).map_comp _ _))) :))
    exact ⟨x, ⟨Groupoid.isoEquivHom _ _ |>.symm f⟩⟩

end HigherFusion.ParityGrid

end
