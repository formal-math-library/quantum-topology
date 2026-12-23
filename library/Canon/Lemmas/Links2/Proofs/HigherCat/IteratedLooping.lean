/-
Strict loops and iterated loopings of multi-simplicial spaces.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.Loops.Cast
import Canon.HigherCat.Looping
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Membership

/-!
# Strict loops and iterated loopings

The strict loops `Canon.MultiSimplicialSpace.loops X c` in the first `k` directions of a
multi-simplicial space `X` are the cells of size `1` in these directions all whose faces there are
degenerations of the object `c`. They are the strict arrows from `c` to `c`, taken `k` times at the
successive identities. The iterated looping takes `k` times the spaces of arrows with paths at their
ends, so constant paths map the strict loops to it. For injectively fibrant `X` this is a weak
homotopy equivalence at every multi-index.

## Main definitions and results

* `Published2.Links.HigherCat.strictLooping k X x`: strict arrows from `x` to `x`, taken `k` times.
* `Published2.Links.HigherCat.isIso_strictLoopingToLoops`: they are the strict loops.
* `Published2.Links.HigherCat.loopsToIteratedLooping`: the map given by constant paths.
* `Published2.Links.HigherCat.isWeakEquivalence_loopsToIteratedLooping`: it is a weak homotopy
  equivalence at every multi-index for injectively fibrant `X`.
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex MultiSimplicialSpace)
open Canon.MultiSimplicialSpace (Hom identity homι degenerate homSubcomplex objectSimplex loops
  loopsSubcomplex CollapsesOuter)

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

/-! ### Cells that are constant in some directions -/

section Constant

variable {m : ℕ} {X : MultiSimplicialSpace.{u} m}

/-- The restriction of cells along a map of multi-indices. -/
private abbrev res {v w : MultiSimplex m} (f : v ⟶ w) {d : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op w)).obj d) : (X.obj (op v)).obj d :=
  (X.map f.op).app d σ

private theorem res_res {v w t : MultiSimplex m} (f : v ⟶ w) (g : w ⟶ t) {d : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op t)).obj d) : res f (res g σ) = res (f ≫ g) σ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp g.op f.op) d) σ).symm

/-- The degenerate cell at the object `c`. -/
private abbrev deg (c : X.Object) (p : MultiSimplex m) (d : SimplexCategoryᵒᵖ) :
    (X.obj (op p)).obj d :=
  (X.obj (op p)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (degenerate c p)

private theorem res_deg {c : X.Object} {p q : MultiSimplex m} (f : p ⟶ q)
    (d : SimplexCategoryᵒᵖ) : res f (deg c q d) = deg c p d :=
  (NatTrans.naturality_apply (X.map f.op) _ _).trans
    (congrArg ((X.obj (op p)).map _) (Canon.MultiSimplicialSpace.map_degenerate_self c f))

/-- All restrictions of the cell `σ` that are constant in one of the directions in `S` are
degenerate cells at the object `c`. -/
def IsConstantAlong (X : MultiSimplicialSpace.{u} m) (c : X.Object) (S : Set (Fin m))
    {v : MultiSimplex m} {d : SimplexCategoryᵒᵖ} (σ : (X.obj (op v)).obj d) : Prop :=
  ∀ (p : MultiSimplex m) (f : p ⟶ v), (∃ i ∈ S, ∃ e, f i = SimplexCategory.const _ _ e) →
    res f σ = deg c p d

private theorem IsConstantAlong.res {c : X.Object} {S : Set (Fin m)} {v w : MultiSimplex m}
    (g : v ⟶ w) {d : SimplexCategoryᵒᵖ} {σ : (X.obj (op w)).obj d} (h : IsConstantAlong X c S σ) :
    IsConstantAlong X c S (HigherCat.res g σ) := fun p f ⟨i, hi, e, he⟩ =>
  (res_res f g σ).trans (h p _ ⟨i, hi, (g i).toOrderHom e, by rw [Pi.comp_apply, he]; rfl⟩)

private theorem isConstantAlong_castIndex_iff {m' : ℕ} (h : m = m') (c : X.Object)
    {S : Set (Fin m')} {v : MultiSimplex m'} {d : SimplexCategoryᵒᵖ}
    (σ : (((Bridge.castIndex h).obj X).obj (op v)).obj d) :
    IsConstantAlong ((Bridge.castIndex h).obj X) c S σ ↔
      IsConstantAlong X c (Fin.cast h ⁻¹' S) (v := fun i => v (Fin.cast h i)) σ := by
  subst h
  rfl

end Constant

section Peel

variable {m : ℕ} {X : MultiSimplicialSpace.{u} (m + 1)} {c : X.Object}

private theorem deg_identity_val (p : MultiSimplex m) (d : SimplexCategoryᵒᵖ) :
    (deg (X := Hom c c) (identity c) p d).1 = deg c ((MultiSimplex.cons m).obj (⦋1⦌, p)) d :=
  congrArg ((X.obj _).map _) (Canon.MultiSimplicialSpace.map_degenerate_self c _)

private theorem mem_homSubcomplex_iff {q : MultiSimplex m} {d : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((MultiSimplex.cons m).obj (⦋1⦌, q)))).obj d) :
    σ ∈ (homSubcomplex c c q).obj d ↔ ∀ e : Fin 2,
      res ((MultiSimplex.cons m).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)) σ = deg c _ d := by
  have key : ∀ τ : (X.obj (op ((MultiSimplex.cons m).obj (⦋0⦌, q)))).obj d,
      τ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex c q)).obj d ↔ τ = deg c _ d := fun τ =>
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).trans
      ⟨fun ⟨a, ha⟩ => ha.symm.trans (congrArg (fun g : d.unop ⟶ ⦋0⦌ =>
        (X.obj _).map g.op (degenerate c _)) (Subsingleton.elim _ _)), fun h => ⟨_, h.symm⟩⟩
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  rw [Fin.forall_fin_two, e₀, e₁]
  exact and_congr (key _) (key _)

/-- A cell of size `1` in the first direction is constant there and in the directions in `S` when it
is a strict endomorphism that is constant at the identity in the directions in `S`. -/
theorem isConstantAlong_insert_zero_iff {S : Set (Fin m)} {q : MultiSimplex m}
    {d : SimplexCategoryᵒᵖ} (σ : (X.obj (op ((MultiSimplex.cons m).obj (⦋1⦌, q)))).obj d) :
    IsConstantAlong X c (insert 0 (Fin.succ '' S)) σ ↔
      ∃ h : σ ∈ (homSubcomplex c c q).obj d,
        IsConstantAlong (Hom c c) (identity c) S (v := q) (d := d) ⟨σ, h⟩ := by
  constructor
  · intro h
    refine ⟨(mem_homSubcomplex_iff σ).2 fun e => h _ _ ⟨0, Set.mem_insert _ _, e, rfl⟩,
      fun p f ⟨i, hi, e, he⟩ => Subtype.ext ?_⟩
    exact (h _ ((MultiSimplex.cons m).map (X := (⦋1⦌, p)) (Y := (⦋1⦌, q)) (𝟙 _, f))
      ⟨i.succ, Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩, e, he⟩).trans (deg_identity_val p d).symm
  · rintro ⟨h, h'⟩ p f ⟨i, hi, e, he⟩
    rcases hi with rfl | ⟨i, hi, rfl⟩
    · let g : p ⟶ (MultiSimplex.cons m).obj (⦋0⦌, q) :=
        Fin.cases (motive := fun i => p i ⟶ (MultiSimplex.cons m).obj (⦋0⦌, q) i)
          (SimplexCategory.const (p 0) ⦋0⦌ 0) fun i => f i.succ
      have hg : g ≫ (MultiSimplex.cons m).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q) = f := funext fun i => by
        cases i using Fin.cases with
        | zero => exact he.symm
        | succ i => exact Category.comp_id (f i.succ)
      rw [← hg, ← res_res, (mem_homSubcomplex_iff σ).1 h e, res_deg]
    · let r : MultiSimplex m := fun l => p l.succ
      let g₀ : p ⟶ (MultiSimplex.cons m).obj (⦋1⦌, r) :=
        Fin.cases (motive := fun l => p l ⟶ (MultiSimplex.cons m).obj (⦋1⦌, r) l)
          (f 0) fun l => 𝟙 (p l.succ)
      let g₁ : r ⟶ q := fun l => f l.succ
      have hg : g₀ ≫ (MultiSimplex.cons m).map (X := (⦋1⦌, r)) (Y := (⦋1⦌, q)) (𝟙 _, g₁) = f :=
        funext fun l => by
          cases l using Fin.cases with
          | zero => exact Category.comp_id (f 0)
          | succ l => exact Category.id_comp (f l.succ)
      have h₁ : res ((MultiSimplex.cons m).map (X := (⦋1⦌, r)) (Y := (⦋1⦌, q)) (𝟙 _, g₁)) σ =
          deg c _ d := (congrArg Subtype.val (h' r g₁ ⟨i, hi, e, he⟩)).trans (deg_identity_val r d)
      rw [← hg, ← res_res, h₁, res_deg]

end Peel

/-! ### Strict iterated loopings -/

/-- The strict `k`-fold looping: strict arrows from an object to itself, taken `k` times at the
successive identities. -/
def strictLooping : (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → X.Obj →
    NUpleSimplicialSpace.{u} n
  | 0, _, X, _ => X
  | k + 1, _, X, x => strictLooping k (Hom (X := X) x x) (identity (X := X) x)

/-- The functor `K ↦ (1, …, 1, K)`, with `k` entries `1`. -/
def onesIndex : (k : ℕ) → {n : ℕ} → MultiSimplex n ⥤ MultiSimplex (n + k)
  | 0, _ => 𝟭 _
  | k + 1, n => onesIndex k ⋙ (Functor.curry.obj (MultiSimplex.cons (n + k))).obj ⦋1⦌

/-- The cells under the strict loops. -/
def strictLoopingι : (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (x : X.Obj) →
    (strictLooping k X x ⟶ (onesIndex k).op ⋙ X)
  | 0, _, X, _ => 𝟙 X
  | k + 1, _, X, x => strictLoopingι k (Hom (X := X) x x) (identity (X := X) x) ≫
      Functor.whiskerLeft (onesIndex k).op (homι (X := X) x x)

private theorem strictLoopingι_injective : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k))
    (x : X.Obj) (K : (MultiSimplex n)ᵒᵖ) (d : SimplexCategoryᵒᵖ),
    Function.Injective (((strictLoopingι k X x).app K).app d)
  | 0, _, _, _, _, _ => Function.injective_id
  | k + 1, _, X, x, K, d => fun _ _ h =>
      strictLoopingι_injective k (Hom (X := X) x x) (identity (X := X) x) K d (Subtype.ext h)

/-- The cells under the strict loops are those that are constant in the first `k` directions. -/
theorem exists_strictLoopingι_eq_iff : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k))
    (x : X.Obj) (K : MultiSimplex n) (d : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ((onesIndex k).obj K))).obj d),
    (∃ τ, ((strictLoopingι k X x).app (op K)).app d τ = σ) ↔
      IsConstantAlong X x {i | i.val < k} σ
  | 0, _, _, _, _, _, σ =>
    ⟨fun _ _ _ ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _), fun _ => ⟨σ, rfl⟩⟩
  | k + 1, n, X, x, K, d, σ => by
      have hS : {i : Fin (n + k + 1) | i.val < k + 1} = insert 0 (Fin.succ '' {i | i.val < k}) := by
        ext i
        cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
      refine Iff.trans ?_ ((iff_of_eq (congrArg (fun S => IsConstantAlong X x S σ) hS)).trans
        (isConstantAlong_insert_zero_iff σ)).symm
      constructor
      · rintro ⟨τ, rfl⟩
        exact ⟨_, (exists_strictLoopingι_eq_iff k (Hom (X := X) x x) (identity (X := X) x) K d _).1
          ⟨τ, rfl⟩⟩
      · rintro ⟨h, h'⟩
        obtain ⟨τ, hτ⟩ :=
          (exists_strictLoopingι_eq_iff k (Hom (X := X) x x) (identity (X := X) x) K d _).2 h'
        exact ⟨τ, congrArg Subtype.val hτ⟩

/-! ### Strict loops -/

private theorem onesIndex_comp_eval_of_lt : ∀ (k : ℕ) {n : ℕ} (i : Fin (n + k)), i.val < k →
    onesIndex k ⋙ Pi.eval (fun _ => SimplexCategory) i = (Functor.const _).obj ⦋1⦌
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, n, i, hi => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact onesIndex_comp_eval_of_lt k i (Nat.lt_of_succ_lt_succ hi)

private theorem onesIndex_comp_eval_addNat : ∀ (k : ℕ) {n : ℕ} (i : Fin n),
    onesIndex k ⋙ Pi.eval (fun _ => SimplexCategory) (i.addNat k) = Pi.eval _ i
  | 0, _, _ => rfl
  | k + 1, _, i => onesIndex_comp_eval_addNat k i

variable {k n : ℕ}

private theorem innerIncl_eq : (MultiSimplex.innerIncl fun _ : Fin k => ⦋1⦌ : MultiSimplex n ⥤ _) =
    onesIndex k ⋙ Functor.pi' fun i : Fin (k + n) =>
      Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.cast (Nat.add_comm k n) i) := by
  refine Functor.pi_ext _ _ fun i => ?_
  refine (Functor.pi'_eval _ i).trans ?_
  cases i using Fin.addCases with
  | left i =>
    exact (Fin.addCases_left _).trans
      (onesIndex_comp_eval_of_lt k (Fin.cast (Nat.add_comm k n) (Fin.castAdd n i)) i.2).symm
  | right i =>
    exact (Fin.addCases_right _).trans ((onesIndex_comp_eval_addNat k i).symm.trans
      (congrArg (fun l => onesIndex k ⋙ Pi.eval _ l) (Fin.ext (Nat.add_comm _ _))))

/-- The strict loops are the cells that are constant in the first `k` directions. -/
theorem mem_loopsSubcomplex_iff {X : MultiSimplicialSpace.{u} (k + n)} {c : X.Object}
    {j : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k => ⦋1⦌).obj j))).obj d) :
    σ ∈ (loopsSubcomplex X c j).obj d ↔ IsConstantAlong X c {i | i.val < k} σ := by
  refine Canon.MultiSimplicialSpace.mem_loopsSubcomplex_iff_const.trans
    (forall₂_congr fun p f => imp_congr_left ?_)
  constructor
  · rintro ⟨i, e, he⟩
    exact ⟨_, i.2, e, he⟩
  · rintro ⟨i, hi, e, he⟩
    exact ⟨⟨i, hi⟩, e, he⟩

/-- The cells under the strict iterated looping, as cells of size `1` in `k` directions. -/
private def strictLoopingCells (X : MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    strictLooping k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c ⟶
      X.innerPart fun _ : Fin k => ⦋1⦌ :=
  strictLoopingι k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c ≫
    Functor.whiskerRight (NatTrans.op (eqToHom innerIncl_eq)) X

private theorem exists_strictLoopingCells_eq_iff (X : MultiSimplicialSpace.{u} (k + n))
    (c : X.Object) (j : (MultiSimplex n)ᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (σ : ((X.innerPart fun _ : Fin k => ⦋1⦌).obj j).obj d) :
    (∃ τ, ((strictLoopingCells X c).app j).app d τ = σ) ↔
      σ ∈ (loopsSubcomplex X c j.unop).obj d := by
  let ε := (eqToIso (innerIncl_eq (k := k) (n := n))).app j.unop
  let X' := (Bridge.castIndex (Nat.add_comm k n)).obj X
  refine Iff.trans ?_ (mem_loopsSubcomplex_iff σ).symm
  constructor
  · rintro ⟨τ, rfl⟩
    exact IsConstantAlong.res ε.hom ((isConstantAlong_castIndex_iff (Nat.add_comm k n) c _).1
      ((exists_strictLoopingι_eq_iff k X' c j.unop d _).1 ⟨τ, rfl⟩))
  · intro h
    obtain ⟨τ, hτ⟩ := (exists_strictLoopingι_eq_iff k X' c j.unop d _).2
      ((isConstantAlong_castIndex_iff (Nat.add_comm k n) c _).2 (h.res ε.inv))
    exact ⟨τ, (congrArg (res ε.hom) hτ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.mapIso ε.op).inv_hom_id d) σ)⟩

/-- The map from the strict iterated looping to the strict loops: it keeps the cells. -/
def strictLoopingToLoops (X : MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    strictLooping k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c ⟶ loops X c where
  app j := SSet.Subcomplex.lift (B := loopsSubcomplex X c j.unop) ((strictLoopingCells X c).app j)
    (by rintro d _ ⟨τ, rfl⟩; exact (exists_strictLoopingCells_eq_iff X c j d _).1 ⟨τ, rfl⟩)
  naturality j j' g := (cancel_mono (loopsSubcomplex X c j'.unop).ι).1
    ((strictLoopingCells X c).naturality g)

/-- The strict loops are the strict arrows, taken `k` times. -/
theorem isIso_strictLoopingToLoops (X : MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    IsIso (strictLoopingToLoops X c) := by
  suffices ∀ j d, IsIso (((strictLoopingToLoops X c).app j).app d) from
    have : ∀ j, IsIso ((strictLoopingToLoops X c).app j) := fun j => NatIso.isIso_of_isIso_app _
    NatIso.isIso_of_isIso_app _
  intro j d
  let ε := (eqToIso (innerIncl_eq (k := k) (n := n))).app j.unop
  rw [isIso_iff_bijective]
  refine ⟨fun σ τ h => ?_, fun σ => ?_⟩
  · refine strictLoopingι_injective k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c j d ?_
    have h' : res ε.hom (((strictLoopingι k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c).app
      j).app d σ) = res ε.hom (((strictLoopingι k ((Bridge.castIndex (Nat.add_comm k n)).obj X)
        c).app j).app d τ) := congrArg Subtype.val h
    have key : ∀ x : (X.obj (op ((onesIndex k ⋙ _).obj j.unop))).obj d,
        res ε.inv (res ε.hom x) = x := fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (X.mapIso ε.op).hom_inv_id d) x
    exact (key _).symm.trans ((congrArg (res ε.inv) h').trans (key _))
  · obtain ⟨τ, hτ⟩ := (exists_strictLoopingCells_eq_iff X c j d σ.1).2 σ.2
    exact ⟨τ, Subtype.ext hτ⟩

/-! ### Iterated loopings -/

private theorem objMap_homTo_comp_homSpaceMapOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (φ : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap φ x = y) :
    objMap (homTo X x x ≫ homSpaceMapOfEq φ h h) (identity (X := X) x) = Y.idHom y :=
  (congrArg (objMap (homSpaceMapOfEq φ h h)) (objMap_homTo_identity x)).trans
    (objMap_homSpaceMapOfEq_idHom φ h)

/-- Strict arrows as arrows with constant paths, `k` times. -/
noncomputable def strictLoopingMap : (k : ℕ) → {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} (n + k)} →
    (φ : X ⟶ Y) → {x : X.Obj} → {y : Y.Obj} → objMap φ x = y →
      (strictLooping k X x ⟶ iteratedLooping k Y y)
  | 0, _, _, _, φ, _, _, _ => φ
  | k + 1, _, X, _, φ, x, _, h =>
    strictLoopingMap k (homTo X x x ≫ homSpaceMapOfEq φ h h) (objMap_homTo_comp_homSpaceMapOfEq φ h)

private theorem isWeakEquivalence_strictLoopingMap : ∀ (k : ℕ) {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + k)} (φ : X ⟶ Y) {x : X.Obj} {y : Y.Obj}
    (h : objMap φ x = y), Canon.IsInjectivelyFibrant X → (∀ K, SSet.KanComplex (Y.obj K)) →
    (∀ K, IsWeakEquivalence (φ.app K)) → ∀ K, IsWeakEquivalence ((strictLoopingMap k φ h).app K)
  | 0, _, _, _, _, _, _, _, _, _, hφ, K => hφ K
  | k + 1, _, _, _, φ, x, y, h, hX, hY, hφ, K =>
    isWeakEquivalence_strictLoopingMap k _ _
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x x hX) (kanComplex_homSpace_obj hY y y)
      (fun M => (isWeakEquivalence_homTo hX x x M).comp (isWeakEquivalence_homSpaceMapOfEq_app φ h h
        (Canon.IsInjectivelyFibrant.kanComplex_obj hX) hY hφ M)) K

/-- The strict loops as points of the iterated looping, with constant paths. -/
noncomputable def loopsToIteratedLooping (X : MultiSimplicialSpace.{u} (k + n)) (c : X.Object) :
    loops X c ⟶ iteratedLooping k ((Bridge.castIndex (Nat.add_comm k n)).obj X) c :=
  have := isIso_strictLoopingToLoops X c
  inv (strictLoopingToLoops X c) ≫ strictLoopingMap k (𝟙 _) rfl

/-- **Strict loops and iterated loopings.** For an injectively fibrant space the strict loops and
the iterated looping are weakly homotopy equivalent at every multi-index. -/
theorem isWeakEquivalence_loopsToIteratedLooping {X : MultiSimplicialSpace.{u} (k + n)}
    (hX : Canon.IsInjectivelyFibrant X) (c : X.Object) (K : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence ((loopsToIteratedLooping X c).app K) := by
  have := isIso_strictLoopingToLoops X c
  have h := Bridge.isInjectivelyFibrant_castIndex (Nat.add_comm k n) hX
  exact (isWeakEquivalence_of_isIso ((inv (strictLoopingToLoops X c)).app K)).comp
    (isWeakEquivalence_strictLoopingMap k (𝟙 _) rfl h
      (Canon.IsInjectivelyFibrant.kanComplex_obj h) (fun _ => isWeakEquivalence_id _) K)

end Published2.Links.HigherCat
