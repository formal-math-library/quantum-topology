import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.Loops.Cast
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.HigherCategory.SegalSpace.LoopSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair

/-!
# Strict loops and iterated loopings

The strict loops `Canon.MultiSimplicialSpace.loops X c` in the first `k` directions of a
(k+n)-uple simplicial space `X` are the cells of size `1` in these directions all whose faces there
are degeneracies of the object `c`. The iterated looping
`HigherCat.NUpleSimplicialSpace.iteratedLooping` takes homotopy fibres in place of strict ones,
one direction after the other. The strict loops map to the iterated looping by constant paths. This
map is natural in `X`, and for an injectively fibrant `X` it is a weak homotopy equivalence at every
level.

The two parts of the library number the directions by `k + n` and by `n + k`; the functor
`HigherCat.Bridge.castIndex` renames them and keeps their order.

## Main definitions and results

* `Published.Links.StrictLoops.toLooping`: the comparison map.
* `Published.Links.StrictLoops.loopsMap_comp_toLooping`: it is natural.
* `Published.Links.StrictLoops.isWeakEquivalence_toLooping`: it is a weak homotopy equivalence at
  every level when `X` is injectively fibrant.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (degenerate Hom identity mapHom homSubcomplex objectSimplex
  loops loopsMap loopsSubcomplex CollapsesOuter map_degenerate_self)

namespace Published.Links.StrictLoops

section ClosedCells

variable {m : ℕ} (X : NUpleSimplicialSpace.{u} m) (c : X.Obj) (S : Set (Fin m))

/-- The simplices of a level of `X` all whose restrictions along maps that are constant in one of
the directions in `S` are degeneracies of the object `c`. -/
def closedCells (q : Fin m → SimplexCategory) : (X.obj (op q)).Subcomplex :=
  ⨅ (p : Fin m → SimplexCategory) (f : p ⟶ q)
    (_ : ∃ i ∈ S, ∃ e, f i = SimplexCategory.const (p i) (q i) e),
      (SSet.Subcomplex.ofSimplex (degenerate c p)).preimage (X.map f.op)

variable {X c S}

/-- A simplex lies over the degeneracies of an object when it is a degeneracy. -/
theorem mem_ofSimplex_iff {Z : SSet.{u}} (z : Z _⦋0⦌) {l : SimplexCategoryᵒᵖ} (σ : Z.obj l) :
    σ ∈ (SSet.Subcomplex.ofSimplex z).obj l ↔
      σ = Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op z := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha.symm.trans (congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ Z.map g.op z)
    (Subsingleton.elim _ _)), fun h ↦ ⟨_, h.symm⟩⟩

/-- A closed cell is a simplex whose collapsed restrictions are degeneracies of the object. -/
theorem mem_closedCells {q : Fin m → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    {σ : (X.obj (op q)).obj l} :
    σ ∈ (closedCells X c S q).obj l ↔
      ∀ (p : Fin m → SimplexCategory) (f : p ⟶ q),
        (∃ i ∈ S, ∃ e, f i = SimplexCategory.const (p i) (q i) e) →
          (X.map f.op).app l σ =
            (X.obj (op p)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (degenerate c p) := by
  simp only [closedCells, Subfunctor.iInf_obj, Set.mem_iInter]
  exact forall₂_congr fun p f ↦ imp_congr_right fun _ ↦ mem_ofSimplex_iff _ _

/-- Closed cells are kept by the maps of multi-indices. -/
theorem closedCells_le {q q' : Fin m → SimplexCategory} (g : q' ⟶ q) :
    closedCells X c S q ≤ (closedCells X c S q').preimage (X.map g.op) := by
  intro l σ hσ
  refine mem_closedCells.2 fun p f ⟨i, hi, e, he⟩ ↦ ?_
  refine Eq.trans ?_ (mem_closedCells.1 hσ p (f ≫ g)
    ⟨i, hi, (g i).toOrderHom e, by rw [Pi.comp_apply, he]; rfl⟩)
  rw [op_comp, X.map_comp]
  rfl

variable (X c S) in
/-- The closed cells of `X` at the values of a functor `F`, as a multi-simplicial space. -/
def closedSpace {n : ℕ} (F : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    NUpleSimplicialSpace.{u} n where
  obj j := closedCells X c S (F.obj j.unop)
  map {j j'} g := SSet.Subcomplex.lift
    ((closedCells X c S (F.obj j.unop)).ι ≫ X.map (F.map g.unop).op)
    (fun _ ↦ by rintro _ ⟨⟨σ, hσ⟩, rfl⟩; exact closedCells_le (F.map g.unop) _ hσ)
  map_id j := by
    ext l σ; apply Subtype.ext
    refine (congrArg (fun t ↦ (X.map (Quiver.Hom.op t)).app l σ.1) (F.map_id j.unop)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) l) σ.1
  map_comp f g := by
    ext l σ; apply Subtype.ext
    refine (congrArg (fun t ↦ (X.map (Quiver.Hom.op t)).app l σ.1)
      (F.map_comp g.unop f.unop)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) l) σ.1

end ClosedCells

section Peel

variable {m : ℕ} {X : NUpleSimplicialSpace.{u} (m + 1)} {c : X.Obj} {S : Set (Fin m)}

/-- A simplex of `X_{1, q}` is an endomorphism of `c` when its two ends are degeneracies of
`c`. -/
theorem mem_homSubcomplex_iff {q : Fin m → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((Canon.MultiSimplex.cons m).obj (⦋1⦌, q)))).obj l) :
    σ ∈ (homSubcomplex (X := X) c c q).obj l ↔ ∀ e : Fin 2,
      (X.map ((Canon.MultiSimplex.cons m).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)).op).app l σ =
        (X.obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (objectSimplex (X := X) c q) := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  rw [Fin.forall_fin_two, e₀, e₁]
  exact and_congr (mem_ofSimplex_iff _ _) (mem_ofSimplex_iff _ _)

/-- A closed cell of `X` in the first direction and the directions `S` is an endomorphism of `c`
that is a closed cell of the endomorphisms in the directions `S`. -/
theorem mem_closedCells_cons_iff {q : Fin m → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((Canon.MultiSimplex.cons m).obj (⦋1⦌, q)))).obj l) :
    σ ∈ (closedCells X c (insert 0 (Fin.succ '' S))
        ((Canon.MultiSimplex.cons m).obj (⦋1⦌, q))).obj l ↔
      ∃ h : σ ∈ (homSubcomplex (X := X) c c q).obj l,
        (⟨σ, h⟩ : ((Hom (X := X) c c).obj (op q)).obj l) ∈
          (closedCells (Hom (X := X) c c) (identity (X := X) c) S q).obj l := by
  have hid (p : Fin m → SimplexCategory) : (degenerate (identity (X := X) c) p).1 =
      degenerate (X := X) c ((Canon.MultiSimplex.cons m).obj (⦋1⦌, p)) :=
    map_degenerate_self (X := X) c _
  constructor
  · intro h
    have hall := mem_closedCells.1 h
    have hends := (mem_homSubcomplex_iff σ).2 fun e ↦ hall _
      ((Canon.MultiSimplex.cons m).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)) ⟨0, Set.mem_insert _ _, e, rfl⟩
    refine ⟨hends, mem_closedCells.2 fun p f ⟨i, hi, e, he⟩ ↦ Subtype.ext ?_⟩
    refine (hall _ ((Canon.MultiSimplex.cons m).map (X := (⦋1⦌, p)) (Y := (⦋1⦌, q)) (𝟙 _, f))
      ⟨i.succ, Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩, e, he⟩).trans ?_
    exact congrArg ((X.obj _).map _) (hid p).symm
  · rintro ⟨hσ, h⟩
    refine mem_closedCells.2 fun p f ⟨i, hi, e, he⟩ ↦ ?_
    rcases hi with rfl | ⟨i, hi, rfl⟩
    · let g : p ⟶ (Canon.MultiSimplex.cons m).obj (⦋0⦌, q) :=
        Fin.cases (motive := fun i ↦ p i ⟶ (Canon.MultiSimplex.cons m).obj (⦋0⦌, q) i)
          (SimplexCategory.const (p 0) ⦋0⦌ 0) fun i ↦ f i.succ
      let d := (Canon.MultiSimplex.cons m).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)
      have hf : g ≫ d = f := funext fun i ↦ by
        cases i using Fin.cases with
        | zero => exact he.symm
        | succ i => exact Category.comp_id (f i.succ)
      rw [← hf]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp d.op g.op) l) σ).trans ?_
      refine (congrArg ((X.map g.op).app l) ((mem_homSubcomplex_iff σ).1 hσ e)).trans ?_
      refine (NatTrans.naturality_apply (X.map g.op) _ _).trans ?_
      exact congrArg ((X.obj (op p)).map _) (map_degenerate_self (X := X) c g)
    · let r : Fin m → SimplexCategory := fun l ↦ p l.succ
      let g₀ : p ⟶ (Canon.MultiSimplex.cons m).obj (⦋1⦌, r) :=
        Fin.cases (motive := fun l ↦ p l ⟶ (Canon.MultiSimplex.cons m).obj (⦋1⦌, r) l)
          (f 0) fun l ↦ 𝟙 (p l.succ)
      let g₁ : r ⟶ q := fun l ↦ f l.succ
      have hf : g₀ ≫ (Canon.MultiSimplex.cons m).map (X := (⦋1⦌, r)) (Y := (⦋1⦌, q)) (𝟙 _, g₁) =
          f := funext fun l ↦ by
        cases l using Fin.cases with
        | zero => exact Category.comp_id (f 0)
        | succ l => exact Category.id_comp (f l.succ)
      have h' := congrArg Subtype.val (mem_closedCells.1 h r g₁ ⟨i, hi, e, he⟩)
      rw [← hf]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ g₀.op) l) σ).trans ?_
      refine (congrArg ((X.map g₀.op).app l) h').trans ?_
      refine (NatTrans.naturality_apply (X.map g₀.op) _ _).trans ?_
      refine congrArg ((X.obj (op p)).map _) (Eq.trans ?_ (map_degenerate_self (X := X) c g₀))
      exact congrArg ((X.map g₀.op).app (op ⦋0⦌)) (hid r)

/-- The closed cells of `X` at the multi-indices that begin with `1` are the closed cells of the
endomorphisms of `c` in the first direction. -/
def closedSpaceHomIso (X : NUpleSimplicialSpace.{u} (m + 1)) (c : X.Obj) (S : Set (Fin m)) {n : ℕ}
    (F : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    closedSpace (Hom (X := X) c c) (identity (X := X) c) S F ≅
      closedSpace X c (insert 0 (Fin.succ '' S))
        (F ⋙ (Functor.curry.obj (Canon.MultiSimplex.cons m)).obj ⦋1⦌) :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun σ ↦ ⟨σ.1.1, (mem_closedCells_cons_iff _).2 ⟨σ.1.2, σ.2⟩⟩
      invFun := fun σ ↦ ⟨⟨σ.1, ((mem_closedCells_cons_iff _).1 σ.2).1⟩,
        ((mem_closedCells_cons_iff _).1 σ.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) fun _ ↦ rfl) fun _ ↦ rfl

end Peel

section Map

variable {m n : ℕ} {X Y : NUpleSimplicialSpace.{u} m}

/-- A map of multi-simplicial spaces carries a closed cell at an object to a closed cell at its
image. -/
theorem map_mem_closedCells (f : X ⟶ Y) {c : X.Obj} {d : Y.Obj} (h : objMap f c = d)
    {S : Set (Fin m)} {q : Fin m → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    {σ : (X.obj (op q)).obj l} (hσ : σ ∈ (closedCells X c S q).obj l) :
    (f.app (op q)).app l σ ∈ (closedCells Y d S q).obj l := by
  subst h
  refine mem_closedCells.2 fun p g hg ↦ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g.op) l) σ).symm.trans ?_
  refine (congrArg ((f.app (op p)).app l) (mem_closedCells.1 hσ p g hg)).trans ?_
  refine (NatTrans.naturality_apply (f.app (op p)) _ _).trans ?_
  exact congrArg ((Y.obj (op p)).map _) (Canon.MultiSimplicialSpace.map_degenerate f c p)

/-- A map of multi-simplicial spaces carries the closed cells at an object to the closed cells at
its image. -/
def closedSpaceMap (f : X ⟶ Y) {c : X.Obj} {d : Y.Obj} (h : objMap f c = d) (S : Set (Fin m))
    (F : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    closedSpace X c S F ⟶ closedSpace Y d S F where
  app j := SSet.Subcomplex.lift ((closedCells X c S (F.obj j.unop)).ι ≫ f.app _) (by
    rintro l _ ⟨σ, rfl⟩
    exact map_mem_closedCells f h σ.2)
  naturality j j' g := by
    ext l σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (F.map g.unop).op) l) σ.1

/-- The inclusion of the closed cells into the cells. -/
def closedSpaceι (X : NUpleSimplicialSpace.{u} m) (c : X.Obj) (S : Set (Fin m))
    (F : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)) :
    closedSpace X c S F ⟶ F.op ⋙ X where
  app j := (closedCells X c S (F.obj j.unop)).ι

end Map

/-- The first `k` of `n + k` directions. -/
def loopDirections : (k : ℕ) → {n : ℕ} → Set (Fin (n + k))
  | 0, _ => ∅
  | k + 1, _ => insert 0 (Fin.succ '' loopDirections k)

/-- The functor that puts `k` entries `1` in front of a multi-index. -/
def loopFunctor : (k : ℕ) → {n : ℕ} → (Fin n → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)
  | 0, _ => 𝟭 _
  | k + 1, _ => loopFunctor k ⋙ (Functor.curry.obj (Canon.MultiSimplex.cons _)).obj ⦋1⦌

/-- The closed cells of `X` at an object `c` in the first `k` directions map to the iterated looping
of `Y` at the image of `c` under a map `φ : X ⟶ Y`: the strict fibres map to the homotopy fibres by
constant paths. -/
noncomputable def toLoopingOfMap : (k : ℕ) → {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} (n + k)} →
    (φ : X ⟶ Y) → {c : X.Obj} → {y : Y.Obj} → objMap φ c = y →
      (closedSpace X c (loopDirections k) (loopFunctor k) ⟶ iteratedLooping k Y y)
  | 0, _, X, _, φ, c, _, _ => closedSpaceι X c ∅ (𝟭 _) ≫ φ
  | k + 1, _, X, _, φ, c, _, h =>
      (closedSpaceHomIso X c (loopDirections k) (loopFunctor k)).inv ≫
        toLoopingOfMap k (homTo X c c ≫ homSpaceMapOfEq φ h h)
          ((congrArg (objMap (homSpaceMapOfEq φ h h)) (objMap_homTo_identity c)).trans
            (objMap_homSpaceMapOfEq_idHom φ h))

/-- The comparison of closed cells with iterated loopings is natural in squares of maps. -/
theorem toLoopingOfMap_naturality : ∀ (k : ℕ) {n : ℕ}
    {X X' Y Y' : NUpleSimplicialSpace.{u} (n + k)} (φ : X ⟶ Y) (φ' : X' ⟶ Y') (f : X ⟶ X')
    (ψ : Y ⟶ Y'), f ≫ φ' = φ ≫ ψ →
    ∀ {c : X.Obj} {c' : X'.Obj} {y : Y.Obj} {y' : Y'.Obj} (hf : objMap f c = c')
      (h : objMap φ c = y) (h' : objMap φ' c' = y') (hψ : objMap ψ y = y'),
      closedSpaceMap f hf (loopDirections k) (loopFunctor k) ≫ toLoopingOfMap k φ' h' =
        toLoopingOfMap k φ h ≫ iteratedLoopingMap k ψ hψ
  | 0, _, X, X', _, _, φ, φ', f, ψ, w, c, c', _, _, hf, h, h', hψ => by
    change _ ≫ closedSpaceι X' c' ∅ (𝟭 _) ≫ φ' = (closedSpaceι X c ∅ (𝟭 _) ≫ φ) ≫ ψ
    exact (congrArg (closedSpaceι X c ∅ (𝟭 _) ≫ ·) w).trans (Category.assoc _ _ _).symm
  | k + 1, _, X, X', _, _, φ, φ', f, ψ, w, c, _, _, _, hf, h, h', hψ => by
    subst hf
    subst h
    have hid : objMap (mapHom f c c) (identity (X := X) c) = identity (X := X') (objMap f c) :=
      Subtype.ext (Canon.MultiSimplicialSpace.map_degenerate f c _)
    have e : closedSpaceMap f (rfl : objMap f c = _) (loopDirections (k + 1))
          (loopFunctor (k + 1)) ≫
          (closedSpaceHomIso X' (objMap f c) (loopDirections k) (loopFunctor k)).inv =
        (closedSpaceHomIso X c (loopDirections k) (loopFunctor k)).inv ≫
          closedSpaceMap (mapHom f c c) hid (loopDirections k) (loopFunctor k) := rfl
    have w' : mapHom f c c ≫ homTo X' _ _ ≫ homSpaceMapOfEq φ' h' h' =
        (homTo X c c ≫ homSpaceMapOfEq φ rfl rfl) ≫ homSpaceMapOfEq ψ hψ hψ := by
      have e₁ : objMap (f ≫ φ') c = _ := h'
      have e₂ : objMap (φ ≫ ψ) c = _ := hψ
      have e₃ : homSpaceMapOfEq (f ≫ φ') e₁ e₁ = homSpaceMapOfEq (φ ≫ ψ) e₂ e₂ := by
        congr 1
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ homSpaceMapOfEq φ' h' h') (mapHom_comp_homTo f c c)).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (homTo X c c ≫ ·) ((homSpaceMapOfEq_comp f φ' rfl rfl h' h' e₁ e₁).symm.trans
        (e₃.trans (homSpaceMapOfEq_comp φ ψ rfl rfl hψ hψ e₂ e₂)))
    change _ ≫ (closedSpaceHomIso X' _ _ _).inv ≫ toLoopingOfMap k _ _ =
      ((closedSpaceHomIso X c _ _).inv ≫ toLoopingOfMap k _ _) ≫ iteratedLoopingMap k _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg _ (toLoopingOfMap_naturality k _ _ (mapHom f c c) (homSpaceMapOfEq ψ hψ hψ) w'
      hid _ _ _)

/-- Along a levelwise weak homotopy equivalence from an injectively fibrant space to one with Kan
levels the comparison is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_toLoopingOfMap : ∀ (k : ℕ) {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + k)} (φ : X ⟶ Y) {c : X.Obj} {y : Y.Obj}
    (h : objMap φ c = y), Canon.IsInjectivelyFibrant X →
      (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, IsWeakEquivalence (φ.app K)) →
        ∀ j, IsWeakEquivalence ((toLoopingOfMap k φ h).app j)
  | 0, _, X, _, φ, c, _, _, _, _, hφ, j => by
    have (l : SimplexCategoryᵒᵖ) : IsIso (((closedSpaceι X c ∅ (𝟭 _)).app j).app l) :=
      (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun σ ↦
        ⟨⟨σ, mem_closedCells.2 fun _ _ ⟨_, hi, _⟩ ↦ hi.elim⟩, rfl⟩⟩
    have : IsIso ((closedSpaceι X c ∅ (𝟭 _)).app j) := NatIso.isIso_of_isIso_app _
    exact (isWeakEquivalence_of_isIso ((closedSpaceι X c ∅ (𝟭 _)).app j)).comp (hφ j)
  | k + 1, _, X, Y, φ, c, y, h, hX, hY, hφ, j =>
    (isWeakEquivalence_of_isIso ((closedSpaceHomIso X c _ _).inv.app j)).comp
      (isWeakEquivalence_toLoopingOfMap k _ _
        (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom (X := X) c c hX)
        (kanComplex_homSpace_obj hY y y)
        (fun K ↦ (isWeakEquivalence_homTo hX c c K).comp
          (isWeakEquivalence_homSpaceMapOfEq_app φ h h
            (Canon.IsInjectivelyFibrant.kanComplex_obj hX) hY hφ K)) j)

/-- A direction is one of the first `k` when its number is less than `k`. -/
theorem mem_loopDirections : ∀ (k : ℕ) {n : ℕ} (i : Fin (n + k)),
    i ∈ loopDirections k ↔ (i : ℕ) < k
  | 0, _, _ => iff_of_false (fun h ↦ h.elim) (Nat.not_lt_zero _)
  | k + 1, _, i => by
    cases i using Fin.cases with
    | zero => exact iff_of_true (Set.mem_insert _ _) (Nat.succ_pos k)
    | succ i =>
      refine Iff.trans ?_ ((mem_loopDirections k i).trans Nat.succ_lt_succ_iff.symm)
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact (Fin.succ_ne_zero i h).elim
        · exact Fin.succ_injective _ h ▸ hj
      · exact fun h ↦ Set.mem_insert_of_mem _ ⟨i, h, rfl⟩

/-- The first `k` entries of a multi-index of cells are `1`. -/
theorem loopFunctor_eval_lt : ∀ (k : ℕ) {n : ℕ} (i : Fin (n + k)), (i : ℕ) < k →
    (loopFunctor k ⋙ Pi.eval _ i : (Fin n → SimplexCategory) ⥤ SimplexCategory) =
      (Functor.const _).obj ⦋1⦌
  | k + 1, _, i, h => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact loopFunctor_eval_lt k i (Nat.succ_lt_succ_iff.1 h)

/-- The other entries of a multi-index of cells vary. -/
theorem loopFunctor_eval_add : ∀ (k : ℕ) {n : ℕ} (i : Fin (n + k)) (j : Fin n),
    (i : ℕ) = k + j → (loopFunctor k ⋙ Pi.eval _ i : (Fin n → SimplexCategory) ⥤ SimplexCategory) =
      Pi.eval (fun _ ↦ SimplexCategory) j
  | 0, _, i, j, h => by
    obtain rfl : i = j := Fin.ext (h.trans (Nat.zero_add _))
    rfl
  | k + 1, _, i, j, h => by
    cases i using Fin.cases with
    | zero => exact absurd (h.trans (Nat.add_right_comm k 1 j)) (Nat.succ_ne_zero _).symm
    | succ i => exact loopFunctor_eval_add k i j (by simpa [Nat.succ_add] using h)

/-- The functor on multi-indices that renames the entries along an equality of their numbers. -/
def reindex {m m' : ℕ} (h : m = m') : (Fin m' → SimplexCategory) ⥤ (Fin m → SimplexCategory) :=
  Functor.pi' fun i ↦ Pi.eval (fun _ ↦ SimplexCategory) (Fin.cast h i)

/-- Up to renaming, the two functors that put `k` entries `1` in front of a multi-index agree. -/
theorem loopFunctor_reindex (k n : ℕ) :
    loopFunctor k ⋙ reindex (Nat.add_comm k n) =
      Canon.MultiSimplex.innerIncl (k := k) (n := n) fun _ ↦ ⦋1⦌ := by
  refine Functor.pi_ext _ _ fun i ↦ ?_
  change loopFunctor k ⋙ Pi.eval _ (Fin.cast (Nat.add_comm k n) i) = Fin.addCases
    (motive := fun _ ↦ (Fin n → SimplexCategory) ⥤ SimplexCategory)
    (fun _ : Fin k ↦ (Functor.const (Fin n → SimplexCategory)).obj ⦋1⦌)
    (fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    exact loopFunctor_eval_lt k _ i.2
  | right i =>
    rw [Fin.addCases_right]
    exact loopFunctor_eval_add k _ i rfl

section Loops

variable {k n : ℕ}

/-- The closed cells of a space with renamed directions. -/
def closedSpaceReindexIso : ∀ {m m' n : ℕ} (h : m = m') (X : NUpleSimplicialSpace.{u} m) (c : X.Obj)
    (S : Set (Fin m')) (F : (Fin n → SimplexCategory) ⥤ (Fin m' → SimplexCategory)),
    closedSpace X c (Fin.cast h ⁻¹' S) (F ⋙ reindex h) ≅
      closedSpace ((Bridge.castIndex h).obj X) c S F
  | _, _, _, rfl, _, _, _, _ => Iso.refl _

/-- The renaming of the directions is natural. -/
theorem closedSpaceMap_comp_reindexIso : ∀ {m m' n : ℕ} (h : m = m')
    {X Y : NUpleSimplicialSpace.{u} m} (f : X ⟶ Y) {c : X.Obj} {d : Y.Obj} (hc : objMap f c = d)
    (hc' : objMap ((Bridge.castIndex h).map f) c = d)
    (S : Set (Fin m')) (F : (Fin n → SimplexCategory) ⥤ (Fin m' → SimplexCategory)),
    closedSpaceMap f hc (Fin.cast h ⁻¹' S) (F ⋙ reindex h) ≫ (closedSpaceReindexIso h Y d S F).hom =
      (closedSpaceReindexIso h X c S F).hom ≫ closedSpaceMap ((Bridge.castIndex h).map f) hc' S F
  | _, _, _, rfl, _, _, _, _, _, _, _, _, _ => rfl

/-- Equal directions and functors have the same closed cells. -/
def closedSpaceCongr {m : ℕ} (X : NUpleSimplicialSpace.{u} m) (c : X.Obj) : ∀ {S S' : Set (Fin m)}
    {F F' : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)}, S = S' → F = F' →
    (closedSpace X c S F ≅ closedSpace X c S' F')
  | _, _, _, _, rfl, rfl => Iso.refl _

/-- The identification is natural. -/
theorem closedSpaceMap_comp_congr {m : ℕ} {X Y : NUpleSimplicialSpace.{u} m} (f : X ⟶ Y) {c : X.Obj}
    {d : Y.Obj} (h : objMap f c = d) : ∀ {S S' : Set (Fin m)}
    {F F' : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)} (hS : S = S') (hF : F = F'),
    closedSpaceMap f h S F ≫ (closedSpaceCongr Y d hS hF).hom =
      (closedSpaceCongr X c hS hF).hom ≫ closedSpaceMap f h S' F'
  | _, _, _, _, rfl, rfl => rfl

/-- A strict loop is a closed cell in the first `k` directions. -/
theorem mem_loopsSubcomplex_iff {X : Canon.MultiSimplicialSpace.{u} (k + n)} {c : X.Object}
    {j : Fin n → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).obj l) :
    σ ∈ (loopsSubcomplex X c j).obj l ↔ σ ∈ (closedCells X c (Set.range (Fin.castAdd n))
      ((Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)).obj l := by
  refine Canon.MultiSimplicialSpace.mem_loopsSubcomplex.trans (Iff.trans ?_ mem_closedCells.symm)
  refine forall₂_congr fun p f ↦ imp_congr ?_ (mem_ofSimplex_iff _ _)
  exact ⟨fun ⟨i, e, he⟩ ↦ ⟨_, ⟨i, rfl⟩, e, he⟩,
    fun ⟨_, ⟨i, hi⟩, e, he⟩ ↦ ⟨i, by subst hi; exact ⟨e, he⟩⟩⟩

/-- At each level the strict loops map to the closed cells in the first `k` directions. -/
def loopsToApp (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object)
    (j : (Fin n → SimplexCategory)ᵒᵖ) : (loops X c).obj j ⟶
      (closedSpace X c (Set.range (Fin.castAdd n))
        (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌)).obj j :=
  SSet.Subcomplex.lift (loopsSubcomplex X c j.unop).ι (by
    rintro l _ ⟨σ, rfl⟩; exact (mem_loopsSubcomplex_iff σ.1).1 σ.2)

/-- The map from the strict loops to the closed cells keeps the cell. -/
theorem loopsToApp_ι (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object)
    (j : (Fin n → SimplexCategory)ᵒᵖ) :
    loopsToApp X c j ≫ (closedCells X c (Set.range (Fin.castAdd n))
      ((Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop)).ι =
        (loopsSubcomplex X c j.unop).ι :=
  SSet.Subcomplex.lift_ι _ _

/-- The maps between the levels of the strict loops are those of the cells. -/
theorem loops_map_ι (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object)
    {j j' : (Canon.MultiSimplex n)ᵒᵖ} (g : j ⟶ j') :
    (loops X c).map g ≫ (loopsSubcomplex X c j'.unop).ι =
      (loopsSubcomplex X c j.unop).ι ≫ (X.innerPart fun _ ↦ ⦋1⦌).map g :=
  SSet.Subcomplex.lift_ι _ (by
    rintro _ _ ⟨⟨σ, hσ⟩, rfl⟩; exact Canon.MultiSimplicialSpace.loopsSubcomplex_le c g.unop _ hσ)

/-- The strict loops map to the closed cells in the first `k` directions. -/
def loopsTo (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    loops X c ⟶ closedSpace X c (Set.range (Fin.castAdd n))
      (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌) where
  app j := loopsToApp X c j
  naturality j j' g := by
    refine (cancel_mono (closedCells X c (Set.range (Fin.castAdd n))
      ((Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j'.unop)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg ((loops X c).map g ≫ ·)
      (loopsToApp_ι X c j')).trans ((loops_map_ι X c g).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (loopsToApp X c j ≫ ·) ((closedSpaceι X c (Set.range
      (Fin.castAdd n)) (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌)).naturality g).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (congrArg (· ≫ _) (loopsToApp_ι X c j)).symm

/-- The strict loops are the closed cells in the first `k` directions. -/
instance isIso_loopsToApp (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object)
    (j : (Fin n → SimplexCategory)ᵒᵖ) : IsIso (loopsToApp X c j) := by
  let q := (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop
  let A := closedCells X c (Set.range (Fin.castAdd n)) q
  let ψ : A.toSSet ⟶ (loopsSubcomplex X c j.unop).toSSet := SSet.Subcomplex.lift A.ι (by
    rintro l _ ⟨σ, rfl⟩; exact (mem_loopsSubcomplex_iff σ.1).2 σ.2)
  have hψ : ψ ≫ (loopsSubcomplex X c j.unop).ι = A.ι := SSet.Subcomplex.lift_ι _ _
  refine ⟨ψ, (cancel_mono (loopsSubcomplex X c j.unop).ι).1 ?_, (cancel_mono A.ι).1 ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (loopsToApp X c j ≫ ·) hψ).trans
      ((loopsToApp_ι X c j).trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (loopsToApp_ι X c j)).trans
      (hψ.trans (Category.id_comp _).symm))

/-- The map from the strict loops to the closed cells is natural. -/
theorem loopsMap_comp_loopsTo {X Y : Canon.MultiSimplicialSpace.{u} (k + n)} (f : X ⟶ Y)
    (c : X.Object) : loopsMap f c ≫ loopsTo Y _ =
      loopsTo X c ≫ closedSpaceMap f rfl (Set.range (Fin.castAdd n))
        (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌) := by
  refine NatTrans.ext (funext fun j ↦ ?_)
  let q := (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j.unop
  refine (cancel_mono (closedCells Y (objMap f c) (Set.range (Fin.castAdd n)) q).ι).1 ?_
  have h₁ : (loopsMap f c).app j ≫ (loopsSubcomplex Y (Canon.MultiSimplicialSpace.Object.map f c)
      j.unop).ι = (loopsSubcomplex X c j.unop).ι ≫ f.app (op q) :=
    SSet.Subcomplex.lift_ι _ (by
      rintro l _ ⟨σ, rfl⟩
      exact (mem_loopsSubcomplex_iff _).2
        (map_mem_closedCells f rfl ((mem_loopsSubcomplex_iff σ.1).1 σ.2)))
  have h₂ : (closedSpaceMap f (rfl : objMap f c = _) (Set.range (Fin.castAdd n))
        (Canon.MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌)).app j ≫
      (closedCells Y (objMap f c) (Set.range (Fin.castAdd n)) q).ι =
        (closedCells X c (Set.range (Fin.castAdd n)) q).ι ≫ f.app (op q) :=
    SSet.Subcomplex.lift_ι _ (by rintro l _ ⟨σ, rfl⟩; exact map_mem_closedCells f rfl σ.2)
  refine (Category.assoc _ _ _).trans ((congrArg ((loopsMap f c).app j ≫ ·)
    (loopsToApp_ι Y _ j)).trans (h₁.trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (loopsToApp X c j ≫ ·) h₂).symm
  exact (congrArg (· ≫ f.app (op q)) (loopsToApp_ι X c j)).symm.trans (Category.assoc _ _ _)

/-- Up to renaming, the first `k` directions are the same for the two ways of counting them. -/
theorem range_castAdd (k n : ℕ) : Set.range (Fin.castAdd n) =
    Fin.cast (Nat.add_comm k n) ⁻¹' loopDirections k := by
  ext i
  rw [Set.mem_preimage, mem_loopDirections]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun h ↦ ⟨⟨i, h⟩, rfl⟩⟩

/-- The comparison map from the strict loops `Canon.MultiSimplicialSpace.loops X c` in the first `k`
directions to the iterated looping `HigherCat.NUpleSimplicialSpace.iteratedLooping`: strict fibres
map to homotopy fibres by constant paths. -/
noncomputable def toLooping (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    loops X c ⟶ iteratedLooping k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c :=
  loopsTo X c ≫ (closedSpaceCongr X c (range_castAdd k n) (loopFunctor_reindex k n).symm).hom ≫
    (closedSpaceReindexIso (Nat.add_comm k n) X c (loopDirections k) (loopFunctor k)).hom ≫
      toLoopingOfMap k (𝟙 _) rfl

/-- The comparison is natural: a map `f` of spaces induces a commutative square of its map of strict
loops and its map of iterated loopings. -/
theorem loopsMap_comp_toLooping {X Y : Canon.MultiSimplicialSpace.{u} (k + n)} (f : X ⟶ Y)
    (c : X.Object) : loopsMap f c ≫ toLooping Y (Canon.MultiSimplicialSpace.Object.map f c) =
      toLooping X c ≫ iteratedLoopingMap k ((Bridge.castIndex (Nat.add_comm k n)).map f) rfl := by
  have h₁ := loopsMap_comp_loopsTo f c
  have h₂ := closedSpaceMap_comp_congr f (rfl : objMap f c = _) (range_castAdd k n)
    (loopFunctor_reindex k n).symm
  have h₃ := closedSpaceMap_comp_reindexIso (Nat.add_comm k n) f (rfl : objMap f c = _) rfl
    (loopDirections k) (loopFunctor k)
  let g := (Bridge.castIndex (Nat.add_comm k n)).map f
  have h₄ := toLoopingOfMap_naturality k (𝟙 _) (𝟙 _) g g
    ((Category.comp_id g).trans (Category.id_comp g).symm) (c := c) rfl rfl rfl rfl
  exact (CommSq.vert_comp ⟨h₁⟩ (CommSq.vert_comp ⟨h₂⟩ (CommSq.vert_comp ⟨h₃⟩ ⟨h₄⟩))).w

/-- Weak homotopy equivalences at a level compose. -/
theorem isWeakEquivalence_comp_app {A B C : NUpleSimplicialSpace.{u} n} {f : A ⟶ B} {g : B ⟶ C}
    {j : (Fin n → SimplexCategory)ᵒᵖ} (hf : IsWeakEquivalence (f.app j))
    (hg : IsWeakEquivalence (g.app j)) : IsWeakEquivalence ((f ≫ g).app j) :=
  hf.comp hg

/-- An isomorphism is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_app_of_isIso {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) [IsIso f]
    (j : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (f.app j) :=
  isWeakEquivalence_of_isIso (f.app j)

/-- For an injectively fibrant space the strict loops are weakly equivalent to the iterated
looping at every level. -/
theorem isWeakEquivalence_toLooping {X : Canon.MultiSimplicialSpace.{u} (k + n)}
    (hX : Canon.IsInjectivelyFibrant X) (c : X.Object) (j : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toLooping X c).app j) := by
  have hX' := Bridge.isInjectivelyFibrant_castIndex (Nat.add_comm k n) hX
  have h₁ : IsWeakEquivalence ((loopsTo X c).app j) := isWeakEquivalence_of_isIso (loopsToApp X c j)
  refine isWeakEquivalence_comp_app h₁ (isWeakEquivalence_comp_app
    (isWeakEquivalence_app_of_isIso _ j) (isWeakEquivalence_comp_app
      (isWeakEquivalence_app_of_isIso _ j) ?_))
  exact isWeakEquivalence_toLoopingOfMap k (𝟙 _) rfl hX'
    (Canon.IsInjectivelyFibrant.kanComplex_obj hX') (fun _ ↦ isWeakEquivalence_id _) j

end Loops

end Published.Links.StrictLoops
