import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar.Cell

/-!
# The double suspension of a category

A category `C` with a base object gives a 3-uple simplicial space with discrete levels: two
objects, two 1-morphisms from the first to the second, and between these the objects of `C` as
2-morphisms and the morphisms of `C` as 3-morphisms.  A multi-simplex is a pair of cuts, monotone
maps to `Bool`, with a chain of `C`, normalised: the second cut is constant when the first is,
and the chain is constant at the base object when a cut is.

## Main definitions

* `HigherFusion.SuspendedCategory.space C o`: the space.
* `HigherFusion.SuspendedCategory.chainMap`: the nerve under its 2- and 3-morphisms.
-/

namespace HigherFusion.SuspendedCategory

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation
open CartesianMonoidalCategory MonoidalCategory

noncomputable section

variable {C : Type} [SmallCategory C] (o : C)

/-- A cut of an ordinal is flat when it is constant. -/
abbrev Flat {k : ℕ} (u : Fin (k + 1) →o Bool) : Prop :=
  u 0 = u (Fin.last k)

/-- A flat cut is constant. -/
theorem Flat.apply_eq {k : ℕ} {u : Fin (k + 1) →o Bool} (h : Flat u) (i : Fin (k + 1)) :
    u i = u 0 :=
  le_antisymm ((u.mono (Fin.le_last i)).trans h.ge) (u.mono (Fin.zero_le i))

/-- A flat cut stays flat after reindexing. -/
theorem Flat.comp {k k' : ℕ} {u : Fin (k + 1) →o Bool} (h : Flat u)
    (θ : Fin (k' + 1) →o Fin (k + 1)) : Flat (u.comp θ) :=
  (h.apply_eq _).trans (h.apply_eq _).symm

/-- The chain constant at the base object. -/
def constChain (l : SimplexCategory) : (nerve C).obj (op l) :=
  (nerve C).map (SimplexCategory.const l ⦋0⦌ 0).op (nerveEquiv.symm o)

/-- Reindexing keeps the constant chain. -/
theorem map_constChain {l l' : SimplexCategory} (θ : l' ⟶ l) :
    (nerve C).map θ.op (constChain o l) = constChain o l' := by
  refine Eq.trans ?_ (congrArg (fun φ : l' ⟶ ⦋0⦌ => (nerve C).map φ.op (nerveEquiv.symm o))
    (Subsingleton.elim (θ ≫ SimplexCategory.const l ⦋0⦌ 0) _))
  exact (congrArg (fun φ => φ (nerveEquiv.symm o))
    ((nerve C).map_comp (SimplexCategory.const l ⦋0⦌ 0).op θ.op)).symm

variable (C)

/-- Two cuts and a chain. -/
abbrev Triple (m : Fin 3 → SimplexCategory) : Type :=
  (Fin ((m 0).len + 1) →o Bool) × (Fin ((m 1).len + 1) →o Bool) × (nerve C).obj (op (m 2))

variable {C} {m m' m'' : Fin 3 → SimplexCategory}

/-- The normal form of a triple. -/
def norm (x : Triple C m) : Triple C m :=
  if Flat x.1 then (x.1, OrderHom.const _ false, constChain o _)
  else (x.1, x.2.1, if Flat x.2.1 then constChain o _ else x.2.2)

/-- A triple reindexed. -/
def pull (θ : m' ⟶ m) (x : Triple C m) : Triple C m' :=
  (x.1.comp (θ 0).toOrderHom, x.2.1.comp (θ 1).toOrderHom, (nerve C).map (θ 2).op x.2.2)

/-- With a flat first cut the normal form forgets the second cut and the chain. -/
theorem norm_of_flat {x : Triple C m} (h : Flat x.1) :
    norm o x = (x.1, OrderHom.const _ false, constChain o _) :=
  if_pos h

/-- With a flat second cut the normal form forgets the chain. -/
theorem norm_of_flat_snd {x : Triple C m} (h : ¬ Flat x.1) (h' : Flat x.2.1) :
    norm o x = (x.1, x.2.1, constChain o _) := by
  rw [norm, if_neg h, if_pos h']

/-- With two cuts that are not flat a triple is normal. -/
theorem norm_of_not_flat {x : Triple C m} (h : ¬ Flat x.1) (h' : ¬ Flat x.2.1) :
    norm o x = x := by
  rw [norm, if_neg h, if_neg h']

/-- The normal form is normal. -/
theorem norm_norm (x : Triple C m) : norm o (norm o x) = norm o x := by
  by_cases hu : Flat x.1
  · rw [norm_of_flat o hu]
    exact norm_of_flat o hu
  · by_cases hw : Flat x.2.1
    · rw [norm_of_flat_snd o hu hw]
      exact norm_of_flat_snd o hu hw
    · rw [norm_of_not_flat o hu hw]
      exact norm_of_not_flat o hu hw

/-- Reindexing a triple only depends on its normal form, up to normal form. -/
theorem norm_pull_norm (θ : m' ⟶ m) (x : Triple C m) :
    norm o (pull θ (norm o x)) = norm o (pull θ x) := by
  by_cases hu : Flat x.1
  · rw [norm_of_flat o hu]
    exact (norm_of_flat o (hu.comp _)).trans (norm_of_flat o (x := pull θ x) (hu.comp _)).symm
  by_cases hw : Flat x.2.1
  · rw [norm_of_flat_snd o hu hw]
    by_cases hu' : Flat (x.1.comp (θ 0).toOrderHom)
    · exact (norm_of_flat o hu').trans (norm_of_flat o (x := pull θ x) hu').symm
    · exact (norm_of_flat_snd o hu' (hw.comp _)).trans
        (norm_of_flat_snd o (x := pull θ x) hu' (hw.comp _)).symm
  · rw [norm_of_not_flat o hu hw]

/-- A triple reindexed twice. -/
theorem pull_comp (θ : m' ⟶ m) (θ' : m'' ⟶ m') (x : Triple C m) :
    pull θ' (pull θ x) = pull (θ' ≫ θ) x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (congrArg (fun φ => φ x.2.2) ((nerve C).map_comp (θ 2).op (θ' 2).op)).symm

/-- A triple reindexed by the identity. -/
theorem pull_id (x : Triple C m) : pull (𝟙 m) x = x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact congrArg (fun φ => φ x.2.2) ((nerve C).map_id _)

variable (C)

/-- The multi-simplices: the normal triples. -/
def suspSet : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj m := {x : Triple C m.unop // norm o x = x}
  map θ := TypeCat.ofHom fun x => ⟨norm o (pull θ.unop x.1), norm_norm o _⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    show norm o (pull (𝟙 m.unop) x.1) = x.1
    rw [pull_id, x.2]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    show norm o (pull (θ'.unop ≫ θ.unop) x.1) =
      norm o (pull θ'.unop (norm o (pull θ.unop x.1)))
    rw [norm_pull_norm, pull_comp]

/-- The double suspension. -/
def space : NUpleSimplicialSpace.{0} 3 :=
  suspSet C o ⋙ discrete

/-- The levels have only constant paths. -/
theorem hasConstantPaths (m : (Fin 3 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((space C o).obj m) :=
  hasConstantPaths_discrete _

variable {C}

/-- The cut of an interval between its ends. -/
def cut : Fin (1 + 1) →o Bool :=
  ⟨fun i => decide (i = 1), fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The cut is not flat. -/
theorem not_flat_cut : ¬ Flat cut :=
  fun h => Bool.false_ne_true h

/-- The 2-morphism of an object of `C`. -/
def cell (X : C) : (((space C o).curry _⦋1⦌).curry _⦋1⦌).Obj :=
  ⟨(cut, cut, nerveEquiv.symm X), norm_of_not_flat o not_flat_cut not_flat_cut⟩

/-- Reindexing a normal triple by maps that keep the cuts apart reindexes its chain. -/
theorem chain_norm_pull (θ : m' ⟶ m) {x : Triple C m} (hx : norm o x = x)
    (h₀ : Flat (pull θ x).1 → Flat x.1) (h₁ : Flat (pull θ x).2.1 → Flat x.2.1) :
    (norm o (pull θ x)).2.2 = (nerve C).map (θ 2).op x.2.2 := by
  by_cases hu : Flat x.1
  · rw [norm_of_flat o hu] at hx
    rw [norm_of_flat o (hu.comp _), ← hx]
    exact (map_constChain o _).symm
  have hu' : ¬ Flat (pull θ x).1 := fun h => hu (h₀ h)
  by_cases hw : Flat x.2.1
  · rw [norm_of_flat_snd o hu hw] at hx
    rw [norm_of_flat_snd o hu' (hw.comp _), ← hx]
    exact (map_constChain o _).symm
  · rw [norm_of_not_flat o hu' fun h => hw (h₁ h)]
    rfl

/-- Reindexing a normal triple by maps that fix the first two directions keeps its cuts. -/
theorem cuts_norm_pull (θ : m' ⟶ m) {x : Triple C m}
    (h₀ : Flat (pull θ x).1 → Flat x.1)
    (hc : Flat x.1 → (pull θ x).2.1 = OrderHom.const _ false) :
    ((norm o (pull θ x)).1, (norm o (pull θ x)).2.1) = ((pull θ x).1, (pull θ x).2.1) := by
  by_cases hu : Flat x.1
  · rw [norm_of_flat o (hu.comp _), hc hu]
  have hu' : ¬ Flat (pull θ x).1 := fun h => hu (h₀ h)
  by_cases hw : Flat (pull θ x).2.1
  · rw [norm_of_flat_snd o hu' hw]
  · rw [norm_of_not_flat o hu' hw]

/-- The chain of a cell of the levels `(1, 1, •)`. -/
def chainMap : ((space C o).curry _⦋1⦌).curry _⦋1⦌ ⟶ discreteSpace.obj (nerve C) where
  app _ := discrete.map (↾fun x => x.1.2.2)
  naturality K K' φ := by
    ext k x
    exact chain_norm_pull o _ x.2 id id

/-- The cuts of a cell of the levels `(1, 1, •)`. -/
def shapeMap : ((space C o).curry _⦋1⦌).curry _⦋1⦌ ⟶
    NUpleSimplicialSpace.const 1
      (discrete.obj ((Fin (1 + 1) →o Bool) × (Fin (1 + 1) →o Bool))) where
  app _ := discrete.map (↾fun x => (x.1.1, x.1.2.1))
  naturality K K' φ := by
    ext k x
    refine cuts_norm_pull o _ id fun hu => ?_
    exact congrArg (fun z => z.2.1) (x.2.symm.trans (norm_of_flat o hu))

/-- An element whose ends are the given objects lies under an arrow between them. -/
theorem exists_homSpace_lift {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1)) (x y : Y.Obj)
    (J : (Fin n → SimplexCategory)ᵒᵖ) (e : ((Y.curry _⦋1⦌).obj J) _⦋0⦌)
    (hx : ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app J).app (op ⦋0⦌) e =
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌)) x)
    (hy : ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app J).app (op ⦋0⦌) e =
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌)) y) :
    ∃ t : ((Y.homSpace x y).obj J) _⦋0⦌,
      ((homSpaceArrow Y x y).app J).app (op ⦋0⦌) t = e :=
  hoPullback.exists_fst_app_eq _ _ e (Prod.ext
    (hx.trans (SSet.yonedaEquiv_const (X := (Y.curry _⦋0⦌).obj J)
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌) x)).symm)
    (hy.trans (SSet.yonedaEquiv_const (X := (Y.curry _⦋0⦌).obj J)
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌) y)).symm))

/-- With constant paths an arrow is determined by the element underneath. -/
theorem injective_homSpaceArrow_app {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1))
    (hY : ∀ m, HasConstantPaths (Y.obj m)) (x y : Y.Obj) (J : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Injective (((homSpaceArrow Y x y).app J).app (op ⦋0⦌)) :=
  hoPullback.fst_app_injective ((hY _).tensor (hY _)) _ _

/-- Reindexed multi-simplices with the same flat first cut are equal. -/
theorem map_eq_map_of_flat {k k' l : (Fin 3 → SimplexCategory)ᵒᵖ} (θ : k ⟶ l) (θ' : k' ⟶ l)
    (z : (suspSet C o).obj k) (z' : (suspSet C o).obj k')
    (h : (pull θ.unop z.1).1 = (pull θ'.unop z'.1).1) (hf : Flat (pull θ'.unop z'.1).1) :
    (suspSet C o).map θ z = (suspSet C o).map θ' z' := by
  refine Subtype.ext ?_
  show norm o (pull θ.unop z.1) = norm o (pull θ'.unop z'.1)
  rw [norm_of_flat o (h ▸ hf), norm_of_flat o hf, h]

/-- Reindexed multi-simplices with the same cuts, the second flat, are equal. -/
theorem map_eq_map_of_flat_snd {k k' l : (Fin 3 → SimplexCategory)ᵒᵖ} (θ : k ⟶ l) (θ' : k' ⟶ l)
    (z : (suspSet C o).obj k) (z' : (suspSet C o).obj k')
    (h : (pull θ.unop z.1).1 = (pull θ'.unop z'.1).1)
    (h' : (pull θ.unop z.1).2.1 = (pull θ'.unop z'.1).2.1)
    (hf : Flat (pull θ'.unop z'.1).2.1) :
    (suspSet C o).map θ z = (suspSet C o).map θ' z' := by
  by_cases hu : Flat (pull θ'.unop z'.1).1
  · exact map_eq_map_of_flat o θ θ' z z' h hu
  refine Subtype.ext ?_
  show norm o (pull θ.unop z.1) = norm o (pull θ'.unop z'.1)
  rw [norm_of_flat_snd o (h ▸ hu) (h' ▸ hf), norm_of_flat_snd o hu hf, h, h']

/-- Multi-simplices that reindex to one triple have one image. -/
theorem map_eq_map {k k' l : (Fin 3 → SimplexCategory)ᵒᵖ} (θ : k ⟶ l) (θ' : k' ⟶ l)
    (z : (suspSet C o).obj k) (z' : (suspSet C o).obj k')
    (h : pull θ.unop z.1 = pull θ'.unop z'.1) : (suspSet C o).map θ z = (suspSet C o).map θ' z' :=
  Subtype.ext (congrArg (norm o) h)

/-- One of the two objects. -/
def point (b : Bool) : (space C o).Obj :=
  ⟨(OrderHom.const _ b, OrderHom.const _ false, constChain o _), norm_of_flat o rfl⟩

/-- The element under one of the two 1-morphisms. -/
def edge (b : Bool) : ((space C o).curry _⦋1⦌).Obj :=
  ⟨(cut, OrderHom.const _ b, constChain o _), norm_of_flat_snd o not_flat_cut rfl⟩

/-- The element under a morphism from an object to itself, as a 3-morphism. -/
def loop {X : C} (u : X ⟶ X) : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj :=
  ⟨(cut, cut, ComposableArrows.mk₁ u), norm_of_not_flat o not_flat_cut not_flat_cut⟩

/-- The cell of an object is the loop at either end. -/
theorem loop_end {X : C} (u : X ⟶ X) (j : Fin 2) :
    (((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 0))).app (op ⦋0⦌) (loop o u) =
      ((((space C o).curry _⦋1⦌).curry _⦋1⦌).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) (cell o X) := by
  refine map_eq_map o _ _ (loop o u) (cell o X) (Prod.ext rfl (Prod.ext rfl ?_))
  refine ComposableArrows.ext₀ ?_
  fin_cases j <;> rfl

/-- An element whose image has the ends of the images of two objects lies under an arrow between
them, when the map is injective. -/
theorem exists_lift_along {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)} (φ : W ⟶ V)
    (hφ : ∀ K, Function.Injective ((φ.app K).app (op ⦋0⦌))) (x y : W.Obj)
    (J : (Fin n → SimplexCategory)ᵒᵖ) (e : ((W.curry _⦋1⦌).obj J) _⦋0⦌)
    (hx : ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app J).app (op ⦋0⦌)
        ((((curryMap φ).app (op ⦋1⦌)).app J).app (op ⦋0⦌) e) =
      ((V.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌)) (objMap φ x))
    (hy : ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app J).app (op ⦋0⦌)
        ((((curryMap φ).app (op ⦋1⦌)).app J).app (op ⦋0⦌) e) =
      ((V.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌)) (objMap φ y)) :
    ∃ t : ((W.homSpace x y).obj J) _⦋0⦌,
      ((homSpaceArrow W x y).app J).app (op ⦋0⦌) t = e := by
  have nat : ∀ {K K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (θ : K ⟶ K') (w : (W.obj K) _⦋0⦌),
      (φ.app K').app (op ⦋0⦌) ((W.map θ).app (op ⦋0⦌) w) =
        (V.map θ).app (op ⦋0⦌) ((φ.app K).app (op ⦋0⦌) w) :=
    fun θ w => congrArg (fun ψ => ψ.app (op ⦋0⦌) w) (φ.naturality θ)
  refine exists_homSpace_lift W x y J e (hφ _ ?_) (hφ _ ?_)
  · exact (nat ((consFunctor n).op.map ((prodOpEquiv SimplexCategory).inverse.map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (𝟙 J)))) e).trans
      (hx.trans (nat (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op x).symm)
  · exact (nat ((consFunctor n).op.map ((prodOpEquiv SimplexCategory).inverse.map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (𝟙 J)))) e).trans
      (hy.trans (nat (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op y).symm)

/-- The elements of the space of arrows between the two objects. -/
theorem exists_arrow (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (e : (((space C o).curry _⦋1⦌).obj K) _⦋0⦌) (he : e.1.1 = cut) :
    ∃ t : (((space C o).homSpace (point o false) (point o true)).obj K) _⦋0⦌,
      ((homSpaceArrow (space C o) (point o false) (point o true)).app K).app (op ⦋0⦌) t = e := by
  refine exists_homSpace_lift (space C o) _ _ K e ?_ ?_
  · refine map_eq_map_of_flat o _ _ e _ ?_ rfl
    show e.1.1.comp _ = _
    rw [he]
    exact OrderHom.ext _ _ (funext fun _ => rfl)
  · refine map_eq_map_of_flat o _ _ e _ ?_ rfl
    show e.1.1.comp _ = _
    rw [he]
    exact OrderHom.ext _ _ (funext fun _ => rfl)

/-- An element of the space of arrows whose cuts are those of the cell lies under a 2-morphism
between the two 1-morphisms. -/
theorem exists_twoArrow (f g : (oneHom (space C o) (point o false) (point o true)).Obj)
    (hf : objMap (homSpaceArrow (space C o) _ _) f = edge o false)
    (hg : objMap (homSpaceArrow (space C o) _ _) g = edge o true)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (e : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).obj K) _⦋0⦌)
    (he : e.1.1 = cut) (he' : e.1.2.1 = cut) :
    ∃ t : ((twoHom (space C o) f g).obj K) _⦋0⦌,
      ((doubleArrowMap (space C o) f g).app K).app (op ⦋0⦌) t = e := by
  obtain ⟨d, hd⟩ := exists_arrow o (op ((consFunctor 1).obj (⦋1⦌, K.unop))) e he
  obtain ⟨t, ht⟩ := exists_lift_along (homSpaceArrow (space C o) (point o false) (point o true))
    (injective_homSpaceArrow_app (space C o) (hasConstantPaths C o) _ _) f g K d
    (by
      refine ((congrArg _ hd).trans (Eq.trans ?_ (congrArg _ hf).symm))
      refine map_eq_map_of_flat_snd o _ _ e (edge o false) ?_ ?_ rfl
      · show e.1.1.comp _ = cut.comp _
        rw [he]
        exact OrderHom.ext _ _ (funext fun _ => rfl)
      · show e.1.2.1.comp _ = (OrderHom.const _ false).comp _
        rw [he']
        exact OrderHom.ext _ _ (funext fun _ => rfl))
    (by
      refine ((congrArg _ hd).trans (Eq.trans ?_ (congrArg _ hg).symm))
      refine map_eq_map_of_flat_snd o _ _ e (edge o true) ?_ ?_ rfl
      · show e.1.1.comp _ = cut.comp _
        rw [he]
        exact OrderHom.ext _ _ (funext fun _ => rfl)
      · show e.1.2.1.comp _ = (OrderHom.const _ true).comp _
        rw [he']
        exact OrderHom.ext _ _ (funext fun _ => rfl))
  exact ⟨t, (congrArg _ ht).trans hd⟩

/-- The cell of an object lies under a 2-morphism between the two 1-morphisms. -/
theorem exists_cellArrow (f g : (oneHom (space C o) (point o false) (point o true)).Obj)
    (hf : objMap (homSpaceArrow (space C o) _ _) f = edge o false)
    (hg : objMap (homSpaceArrow (space C o) _ _) g = edge o true) (X : C) :
    ∃ θ : (twoHom (space C o) f g).Obj,
      objMap (doubleArrowMap (space C o) f g) θ = cell o X :=
  exists_twoArrow o f g hf hg (op (zeroIndex 1)) (cell o X) rfl rfl

/-- Some 2-morphism over `p` has endomorphisms over all the cells of the family `l`. -/
def HasEndomorphismsOver (Y : NUpleSimplicialSpace.{0} 3) {ι : Type}
    (p : ((Y.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (l : ι → (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) : Prop :=
  ∃ (a b : Y.Obj) (f g : (oneHom Y a b).Obj) (θ : (twoHom Y f g).Obj),
    objMap (doubleArrowMap Y f g) θ = p ∧
      ∀ u, ∃ η : ((twoHom Y f g).homSpace θ θ).Obj, objMap (SplitBar.cell θ θ) η = l u

/-- With constant paths an element of a space of 2-morphisms is determined by the element
underneath. -/
theorem injective_doubleArrowMap_app {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ m, HasConstantPaths (Y.obj m)) {a b : Y.Obj} (f g : (oneHom Y a b).Obj)
    (J : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Function.Injective (((doubleArrowMap Y f g).app J).app (op ⦋0⦌)) := by
  intro u v h
  refine injective_homSpaceArrow_app (Y.homSpace a b)
    (NUpleSimplicialSpace.hasConstantPaths_homSpace Y hY a b) f g J ?_
  exact injective_homSpaceArrow_app Y hY a b _ h

/-- With constant paths a 2-morphism has endomorphisms over all cells with both ends at the cell
under it that lie over the space between its ends. -/
theorem hasEndomorphismsOver_of_lifts {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ m, HasConstantPaths (Y.obj m)) {ι : Type} {p : ((Y.curry _⦋1⦌).curry _⦋1⦌).Obj}
    {l : ι → (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj} {a b : Y.Obj}
    {f g : (oneHom Y a b).Obj} {θ : (twoHom Y f g).Obj}
    (hθ : objMap (doubleArrowMap Y f g) θ = p)
    (hl : ∀ u, ∃ d : ((twoHom Y f g).obj
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌,
      ((doubleArrowMap Y f g).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
        d = l u)
    (hend : ∀ u (j : Fin 2), ((((Y.curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 0))).app (op ⦋0⦌) (l u) =
      (((Y.curry _⦋1⦌).curry _⦋1⦌).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) p) :
    HasEndomorphismsOver Y p l := by
  refine ⟨a, b, f, g, θ, hθ, fun u => ?_⟩
  obtain ⟨d, hd⟩ := hl u
  obtain ⟨η, hη⟩ := exists_lift_along (doubleArrowMap Y f g)
    (injective_doubleArrowMap_app hY f g) θ θ (op (zeroIndex 0)) d
    ((congrArg _ hd).trans ((hend u 0).trans (congrArg _ hθ).symm))
    ((congrArg _ hd).trans ((hend u 1).trans (congrArg _ hθ).symm))
  exact ⟨η, (congrArg _ hη).trans hd⟩

/-- The loops at an object of `C` lie under the endomorphisms of one 2-morphism over it. -/
theorem exists_endomorphisms (X : C) :
    HasEndomorphismsOver (space C o) (cell o X) (fun u : X ⟶ X => loop o u) := by
  obtain ⟨f, hf⟩ := exists_arrow o (op (zeroIndex 2)) (edge o false) rfl
  obtain ⟨g, hg⟩ := exists_arrow o (op (zeroIndex 2)) (edge o true) rfl
  obtain ⟨θ, hθ⟩ := exists_cellArrow o f g hf hg X
  exact hasEndomorphismsOver_of_lifts (hasConstantPaths C o) hθ
    (fun u => exists_twoArrow o f g hf hg (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) (loop o u)
      rfl rfl)
    (fun u j => loop_end o u j)

/-- Equivalent top cells are equal. -/
theorem eq_of_isEquivalentObj
    {u v : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (h : IsEquivalentObj ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v) : u = v :=
  ((π₀DiscreteEquiv_mk _).symm.trans (congrArg (π₀DiscreteEquiv _) h)).trans
    (π₀DiscreteEquiv_mk _)

/-- With constant paths the ends of the element under an arrow are its source and target. -/
theorem face_homSpaceArrow {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1))
    (hY : ∀ m, HasConstantPaths (Y.obj m)) (x y : Y.Obj)
    (J : (Fin n → SimplexCategory)ᵒᵖ) (t : ((Y.homSpace x y).obj J) _⦋0⦌) :
    ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app J).app (op ⦋0⦌)
        (((homSpaceArrow Y x y).app J).app (op ⦋0⦌) t) =
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌)) x ∧
    ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app J).app (op ⦋0⦌)
        (((homSpaceArrow Y x y).app J).app (op ⦋0⦌) t) =
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, J.unop))).op).app (op ⦋0⦌)) y := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) t)
    (((hY _).tensor (hY _)).hoPullback_condition
      ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app J)
      ((lift (Y.objPoint x) (Y.objPoint y)).app J))
  have hc : ∀ (Z : SSet.{0}) (z : Z _⦋0⦌) (q : (Δ[0] : SSet.{0}) _⦋0⦌),
      (SSet.const z : Δ[0] ⟶ Z).app (op ⦋0⦌) q = z := fun Z z q =>
    (congrArg ((SSet.const z : Δ[0] ⟶ Z).app (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _) :
        q = pointVertex)).trans (SSet.yonedaEquiv_const (X := Z) z)
  exact ⟨(congrArg Prod.fst h).trans (hc _ _ _), (congrArg Prod.snd h).trans (hc _ _ _)⟩

end

end HigherFusion.SuspendedCategory
