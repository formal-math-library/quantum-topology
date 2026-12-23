import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.Links3.Proofs.HigherCategory.StrictLooping

/-!
# Endomorphisms of an object as cells with constant faces

The `k`-endomorphisms of an object of a multi-simplicial space, the `k`-cells whose faces in the
first `k` directions are constant at the object, are the objects of the `k`-fold loops. They map to
the objects of the iterated looping, which is formed from homotopy fibres, without a change of the
underlying cell; for injectively fibrant spaces the map is a weak homotopy equivalence.

## Main definitions and results

* `Published3.Links.CellEndomorphisms.endomorphismsIso`: the endomorphisms are the objects of the
  loops.
* `Published3.Links.CellEndomorphisms.toIteratedLooping`: the comparison with the iterated looping,
  with `toIteratedLooping_comp_toCell` for the underlying cells.
* `Published3.Links.CellEndomorphisms.isWeakEquivalence_toIteratedLooping`: for an injectively
  fibrant space the comparison is a weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)
open Canon.MultiSimplex (cellIndex cellFaceIndex cellFace)
open Canon.MultiSimplicialSpace

namespace Published3.Links.CellEndomorphisms

variable {k n : ℕ}

/-- The index of `k`-cells has `k` ones in front of zeros. -/
theorem innerIncl_zeroIndex_eq :
    (MultiSimplex.innerIncl fun _ : Fin k => ⦋1⦌).obj (zeroIndex n) = cellIndex k n := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [Canon.MultiSimplex.cellIndex_castAdd]
    change (Fin.addCases _ _ (Fin.castAdd n i) : MultiSimplex n ⥤ SimplexCategory).obj _ = _
    rw [Fin.addCases_left]
    rfl
  | right i =>
    change (Fin.addCases _ _ (Fin.natAdd k i) : MultiSimplex n ⥤ SimplexCategory).obj _ = _
    rw [Fin.addCases_right]
    exact (if_neg (by simp)).symm

/-- A map from a point is constant. -/
theorem eq_const_of_eq {a b : SimplexCategory} (h : a = ⦋0⦌) (f : a ⟶ b) :
    ∃ e, f = SimplexCategory.const a b e := by
  subst h
  exact ⟨f.toOrderHom 0, SimplexCategory.eq_const_of_zero f⟩

/-- The faces of a cell are constant in their direction. -/
theorem collapsesOuter_cellFace (i : Fin k) (e : Fin 2) :
    CollapsesOuter (cellFace (n := n) i e) := by
  obtain ⟨a, ha⟩ := eq_const_of_eq (if_pos rfl) (cellFace (n := n) i e (Fin.castAdd n i))
  exact ⟨i, a, ha⟩

/-- Constant maps to an edge factor through its faces. -/
theorem exists_comp_face {a b c : SimplexCategory} (hb : b = ⦋0⦌) (hc : c = ⦋1⦌)
    (e : Fin (c.len + 1)) : ∃ (j : Fin 2) (g : a ⟶ b),
      g ≫ eqToHom hb ≫ SimplexCategory.δ j ≫ eqToHom hc.symm = SimplexCategory.const a c e := by
  subst hb hc
  refine ⟨e.rev, SimplexCategory.const a ⦋0⦌ 0, ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (SimplexCategory.const_comp _ _ _).trans (congrArg (SimplexCategory.const a ⦋1⦌) ?_)
  fin_cases e <;> rfl

/-- A map of multi-indices that is constant in one of the first directions factors through a face of
the cell. -/
theorem exists_comp_cellFace {p : MultiSimplex (k + n)} {f : p ⟶ cellIndex k n}
    (hf : CollapsesOuter f) :
    ∃ (i : Fin k) (e : Fin 2) (g : p ⟶ cellFaceIndex i), g ≫ cellFace i e = f := by
  obtain ⟨i, a, ha⟩ := hf
  have hi : cellFaceIndex (n := n) i (Fin.castAdd n i) = ⦋0⦌ := if_pos rfl
  have hj : ∀ j, j ≠ Fin.castAdd n i → cellFaceIndex i j = cellIndex k n j := fun j h => if_neg h
  obtain ⟨e, g, hg⟩ := exists_comp_face (a := p (Fin.castAdd n i))
    (b := cellFaceIndex (n := n) i (Fin.castAdd n i)) hi (Canon.MultiSimplex.cellIndex_castAdd i) a
  refine ⟨i, e, fun j => if h : j = Fin.castAdd n i then eqToHom (by rw [h]) ≫ g ≫
    eqToHom (by rw [h]) else f j ≫ eqToHom (hj j h).symm, funext fun j => ?_⟩
  rw [Pi.comp_apply, cellFace]
  by_cases h : j = Fin.castAdd n i
  · subst h
    rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hg.trans ha.symm
  · rw [dif_neg h, dif_neg h, Category.assoc]
    exact (congrArg (f j ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)

variable {X : Canon.MultiSimplicialSpace.{u} (k + n)} {c : X.Object}

/-- A cell is an endomorphism of an object exactly when its restrictions along all maps that are
constant in one of the first directions are constant at the object. -/
theorem mem_endomorphisms_iff {m : SimplexCategoryᵒᵖ} {σ : (X.obj (op (cellIndex k n))).obj m} :
    σ ∈ (endomorphisms X c).obj m ↔
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ cellIndex k n), CollapsesOuter f →
        (X.map f.op).app m σ ∈ (SSet.Subcomplex.ofSimplex (degenerate c p)).obj m := by
  simp only [endomorphisms, Subfunctor.iInf_obj, Set.mem_iInter]
  refine ⟨fun h p f hf => ?_, fun h i e => h _ _ (collapsesOuter_cellFace i e)⟩
  obtain ⟨i, e, g, rfl⟩ := exists_comp_cellFace hf
  obtain ⟨a, ha⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h i e)
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨a, ?_⟩
  rw [← map_degenerate_self c g]
  refine (NatTrans.naturality_apply (X.map g.op) a.op _).symm.trans
    ((congrArg ((X.map g.op).app m) ha).trans ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (X.map_comp (cellFace i e).op g.op) m) σ).symm

/-- The cells, as the objects of the part of the space with ones in the first directions. -/
def cellIso (X : Canon.MultiSimplicialSpace.{u} (k + n)) :
    X.obj (op (cellIndex k n)) ≅ (X.innerPart fun _ : Fin k => ⦋1⦌).obj (op (zeroIndex n)) :=
  X.mapIso (eqToIso innerIncl_zeroIndex_eq).op

/-- Reading cells along an equality of multi-indices does not change the restrictions. -/
private theorem forall_collapses_iff {v w : MultiSimplex (k + n)} (h : v = w)
    {m : SimplexCategoryᵒᵖ} (σ : (X.obj (op w)).obj m)
    (S : ∀ p : MultiSimplex (k + n), (X.obj (op p)).Subcomplex) :
    (∀ (p : MultiSimplex (k + n)) (f : p ⟶ v), CollapsesOuter f →
        (X.map f.op).app m ((X.map (eqToHom h).op).app m σ) ∈ (S p).obj m) ↔
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ w), CollapsesOuter f →
        (X.map f.op).app m σ ∈ (S p).obj m := by
  subst h
  simp

/-- A cell is an endomorphism exactly when it is a loop. -/
theorem cellIso_mem_iff {m : SimplexCategoryᵒᵖ} {σ : (X.obj (op (cellIndex k n))).obj m} :
    ((cellIso X).hom.app m σ) ∈ (loopsSubcomplex X c (zeroIndex n)).obj m ↔
      σ ∈ (endomorphisms X c).obj m :=
  mem_loopsSubcomplex.trans ((forall_collapses_iff innerIncl_zeroIndex_eq σ _).trans
    mem_endomorphisms_iff.symm)

/-- The endomorphisms of an object are the objects of the loops. -/
def endomorphismsIso (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    (endomorphisms X c : SSet.{u}) ≅ (loops X c).obj (op (zeroIndex n)) where
  hom := SSet.Subcomplex.lift (B := loopsSubcomplex X c (zeroIndex n))
    ((endomorphisms X c).ι ≫ (cellIso X).hom)
    (by rintro m _ ⟨σ, rfl⟩; exact cellIso_mem_iff.2 σ.2)
  inv := SSet.Subcomplex.lift ((loopsSubcomplex X c (zeroIndex n)).ι ≫ (cellIso X).inv) (by
    rintro m _ ⟨σ, rfl⟩
    refine cellIso_mem_iff.1 ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (cellIso X).inv_hom_id m) σ.1
    exact h.symm ▸ σ.2)
  hom_inv_id := (cancel_mono (endomorphisms X c).ι).1
    (congrArg ((endomorphisms X c).ι ≫ ·) (cellIso X).hom_inv_id)
  inv_hom_id := (cancel_mono (loopsSubcomplex X c (zeroIndex n)).ι).1
    (congrArg ((loopsSubcomplex X c (zeroIndex n)).ι ≫ ·) (cellIso X).inv_hom_id)

/-! ### Comparison with the iterated looping -/

section Cells

open StrictLooping

/-- The two ways of putting ones in front of a multi-index. -/
def onesTo : (k : ℕ) → {n : ℕ} → (K : Fin n → SimplexCategory) →
    (loopIndex k K ⟶ (ones k).obj K)
  | 0, _, K => 𝟙 K
  | k + 1, _, K => (consFunctor _).map
      ((𝟙 _, onesTo k K) : (⦋1⦌, loopIndex k K) ⟶ (⦋1⦌, (ones k).obj K)) ≫
        (consIso _).inv.app (⦋1⦌, (ones k).obj K)

/-- The comparison of the endomorphisms with the space of arrows does not change the arrows. -/
theorem homToOfEq_app_fst {N : ℕ} {X Y : NUpleSimplicialSpace.{u} (N + 1)} (φ : X ⟶ Y) {c : X.Obj}
    {y : Y.Obj} (h : objMap φ c = y) (L : (Fin N → SimplexCategory)ᵒᵖ) :
    (homToOfEq φ h).app L ≫ hoPullback.fst _ _ = (homι (X := X) c c).app L ≫
      φ.app (op ((MultiSimplex.cons N).obj (⦋1⦌, L.unop))) ≫
        ((sliceIso Y).hom.app (op ⦋1⦌)).app L := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homSpaceMapOfEq_app_fst φ h L)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (hoPullback.lift_fst (homι_sliceIso_ends_app c c L))).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg ((homι (X := X) c c).app L ≫ ·)
    (NatTrans.congr_app (sliceMap_comp_sliceIso φ (op ⦋1⦌)) L).symm)

/-- The comparison of the strict looping with the iterated looping does not change the cells. -/
theorem toLooping_app_comp_toCell : ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}
    (φ : X ⟶ Y) {c : X.Obj} {y : Y.Obj} (h : objMap φ c = y) (K : Fin n → SimplexCategory),
    (toLooping k φ h).app (op K) ≫ iteratedLooping.toCell k Y y K =
      (inclusion k X c).app (op K) ≫ φ.app (op ((ones k).obj K)) ≫ Y.map (onesTo k K).op
  | 0, _, X, Y, φ, _, _, _, K =>
    (Category.comp_id (φ.app (op K))).trans ((congrArg (φ.app (op K) ≫ ·) (Y.map_id _)).trans
      (Category.comp_id _)).symm |>.trans (Category.id_comp _).symm
  | k + 1, _, X, Y, φ, c, y, h, K => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _)
      (toLooping_app_comp_toCell k (homToOfEq φ h) (objMap_homToOfEq φ h) K)).trans ?_)
    have e : Y.map (onesTo (k + 1) K).op =
        ((sliceIso Y).hom.app (op ⦋1⦌)).app (op ((ones k).obj K)) ≫
          (Y.curry _⦋1⦌).map (onesTo k K).op := Y.map_comp _ _
    have e' := (Category.assoc _ _ _).trans ((congrArg ((homToOfEq φ h).app _ ≫ ·)
      (homSpace_map_fst y y (onesTo k K).op)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (Y.curry _⦋1⦌).map (onesTo k K).op)
          (homToOfEq_app_fst φ h (op ((ones k).obj K))))))
    rw [e]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- The cells over the zero index have size one in the looped directions. -/
theorem loopIndex_zeroIndex_apply : ∀ (k : ℕ) {n : ℕ} (l : Fin (n + k)),
    loopIndex k (zeroIndex n) l = if l.val < k then ⦋1⦌ else ⦋0⦌
  | 0, _, l => (if_neg (Nat.not_lt_zero _)).symm
  | k + 1, _, l => by
    cases l using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos k)).symm
    | succ l =>
      exact (loopIndex_zeroIndex_apply k l).trans (if_congr Nat.succ_lt_succ_iff.symm rfl rfl)

/-- With the directions renamed these are the indices of cells. -/
theorem loopIndex_zeroIndex_eq :
    (fun i : Fin (k + n) => loopIndex k (zeroIndex n) (Fin.cast (Nat.add_comm k n) i)) =
      cellIndex k n :=
  funext fun i => loopIndex_zeroIndex_apply k (Fin.cast (Nat.add_comm k n) i)

/-- Isomorphic multi-indices are equal in one way. -/
theorem eq_eqToHom_of_isIso {N : ℕ} {v w : MultiSimplex N} (f : v ⟶ w) [IsIso f] (h : v = w) :
    f = eqToHom h := by
  subst h
  refine funext fun i => ?_
  have : IsIso (f i) := inferInstanceAs (IsIso ((Pi.eval (fun _ => SimplexCategory) i).map f))
  exact SimplexCategory.eq_id_of_isIso (f i)

/-- The endomorphisms of an object, mapped to the objects of the iterated looping. -/
noncomputable def toIteratedLooping (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    (endomorphisms X c : SSet.{u}) ⟶
      (iteratedLooping k (renamed X) c).obj (op (zeroIndex n)) :=
  (endomorphismsIso X c).hom ≫ (loopsTo c rfl).app (op (zeroIndex n))

/-- **The endomorphisms are the objects of the iterated looping.** For an injectively fibrant space
the comparison is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toIteratedLooping (hX : Canon.IsInjectivelyFibrant X) (c : X.Object) :
    IsWeakEquivalence (toIteratedLooping X c) :=
  (isWeakEquivalence_of_isIso (endomorphismsIso X c).hom).comp
    (isWeakEquivalence_loopsTo hX c rfl (op (zeroIndex n)))

/-- The two ways of putting ones in front of a multi-index agree. -/
theorem isIso_onesTo : ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory), IsIso (onesTo k K)
  | 0, _, _ => inferInstanceAs (IsIso (𝟙 _))
  | k + 1, _, K => by
    have := isIso_onesTo k K
    let f : ((⦋1⦌, loopIndex k K) : SimplexCategory × _) ⟶ (⦋1⦌, (ones k).obj K) :=
      (𝟙 _, onesTo k K)
    have : IsIso f := (CategoryTheory.isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 _)), this⟩
    exact inferInstanceAs (IsIso ((consFunctor _).map f ≫ (consIso _).inv.app _))

/-- The cell under a loop is the cell under its image in the strict looping. -/
theorem inv_toLoops_comp_inclusion (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object)
    (j : (Fin n → SimplexCategory)ᵒᵖ) :
    haveI := isIso_toLoops X c
    (inv (toLoops X c)).app j ≫ (inclusion k (renamed X) c).app j =
      (loopsSubcomplex X c j.unop).ι ≫ (onesIso X).inv.app j := by
  have := isIso_toLoops X c
  have h : (toLoops X c).app j ≫ (loopsSubcomplex X c j.unop).ι =
    (inclusion k (renamed X) c).app j ≫ (onesIso X).hom.app j := rfl
  have h' : (inclusion k (renamed X) c).app j =
      (toLoops X c).app j ≫ (loopsSubcomplex X c j.unop).ι ≫ (onesIso X).inv.app j := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [h, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [h']
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (NatTrans.congr_app (IsIso.inv_hom_id (toLoops X c)) j)).trans (Category.id_comp _))

/-- The comparison does not change the cell under an endomorphism. -/
theorem toIteratedLooping_comp_toCell (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    toIteratedLooping X c ≫ iteratedLooping.toCell k (renamed X) c (zeroIndex n) =
      (endomorphisms X c).ι ≫ X.map (eqToHom loopIndex_zeroIndex_eq).op := by
  have := isIso_toLoops X c
  have h₁ := toLooping_app_comp_toCell k (𝟙 (renamed X)) (c := c) rfl (zeroIndex n)
  have h₂ := inv_toLoops_comp_inclusion X c (op (zeroIndex n))
  have h₃ : (endomorphismsIso X c).hom ≫ (loopsSubcomplex X c (zeroIndex n)).ι =
    (endomorphisms X c).ι ≫ (cellIso X).hom := rfl
  have h₄ : (loopsTo c (rfl : c = c)).app (op (zeroIndex n)) ≫
      iteratedLooping.toCell k (renamed X) c (zeroIndex n) =
      (loopsSubcomplex X c (zeroIndex n)).ι ≫ (onesIso X).inv.app (op (zeroIndex n)) ≫
        (renamed X).map (onesTo k (zeroIndex n)).op := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ _ ≫ t) (Category.id_comp _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg ((endomorphisms X c).ι ≫ ·) ?_)
  have := isIso_onesTo k (zeroIndex n)
  let f := (eqToIso (innerIncl_zeroIndex_eq (k := k) (n := n))).op.hom ≫
    (NatIso.op (eqToIso (innerIncl_eq k n))).inv.app (op (zeroIndex n)) ≫
      (Functor.pi' fun i : Fin (k + n) => Pi.eval (fun _ : Fin (n + k) => SimplexCategory)
        (Fin.cast (Nat.add_comm k n) i)).op.map (onesTo k (zeroIndex n)).op
  have hf : IsIso f := inferInstance
  have hX : X.map f = (cellIso X).hom ≫ (onesIso X).inv.app (op (zeroIndex n)) ≫
      (renamed X).map (onesTo k (zeroIndex n)).op :=
    (X.map_comp _ _).trans (congrArg (_ ≫ ·) (X.map_comp _ _))
  exact hX.symm.trans (congrArg (fun g => X.map (Quiver.Hom.op g))
    (eq_eqToHom_of_isIso f.unop loopIndex_zeroIndex_eq))

end Cells

end Published3.Links.CellEndomorphisms
