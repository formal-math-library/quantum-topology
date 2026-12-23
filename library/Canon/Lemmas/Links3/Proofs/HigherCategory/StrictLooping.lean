import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.Loops.Cast
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Membership

/-!
# Strict iterated loopings

The strict endomorphisms of an object of a multi-simplicial space, taken `k` times at the
successive identities, are the `k`-fold loops at the object. They map to the `k`-fold looping of
every space under the given one, which is formed from homotopy fibres; for injectively fibrant
spaces the map is a levelwise weak homotopy equivalence.

## Main definitions and results

* `Published3.Links.StrictLooping.strictLooping`: the strict endomorphisms taken `k` times.
* `Published3.Links.StrictLooping.isIso_toLoops`: they are the loops.
* `Published3.Links.StrictLooping.isWeakEquivalence_toLooping`: they are weakly equivalent to the
  iterated looping.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (Hom identity mapHom loops loopsMapTo homι homSubcomplex degenerate)

namespace Published3.Links.StrictLooping

/-- The strict endomorphisms of an object, taken `k` times at the successive identities. -/
def strictLooping : (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → X.Obj →
    NUpleSimplicialSpace.{u} n
  | 0, _, X, _ => X
  | k + 1, _, X, c => strictLooping k (Hom (X := X) c c) (identity (X := X) c)

/-- The multi-indices with `k` ones in front. -/
def ones : (k : ℕ) → {n : ℕ} → (Fin n → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)
  | 0, _ => 𝟭 _
  | k + 1, n => ones k ⋙ (Functor.curry.obj (MultiSimplex.cons (n + k))).obj ⦋1⦌

/-- The cells of a strict looping are cells of the space. -/
def inclusion : (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (c : X.Obj) →
    (strictLooping k X c ⟶ (ones k).op ⋙ X)
  | 0, _, X, _ => 𝟙 X
  | k + 1, _, X, c => inclusion k (Hom (X := X) c c) (identity (X := X) c) ≫
      Functor.whiskerLeft (ones k).op (homι (X := X) c c)

/-- The cells of a strict looping are determined by the cells of the space. -/
theorem inclusion_injective : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (c : X.Obj)
    (j : (Fin n → SimplexCategory)ᵒᵖ) (m : SimplexCategoryᵒᵖ),
    Function.Injective (((inclusion k X c).app j).app m)
  | 0, _, _, _, _, _ => fun _ _ h => h
  | k + 1, _, X, c, j, m => fun _ _ h =>
      inclusion_injective k (Hom (X := X) c c) (identity (X := X) c) j m (Subtype.ext h)

/-- A map of multi-indices is constant in one of the first `k` directions. -/
def Collapses (k : ℕ) {N : ℕ} {p q : Fin N → SimplexCategory} (f : p ⟶ q) : Prop :=
  ∃ l : Fin N, l.val < k ∧ ∃ e, f l = SimplexCategory.const _ _ e

/-- The cell of a multi-index that is constant at an object. -/
def constCell {N : ℕ} {X : NUpleSimplicialSpace.{u} N} (c : X.Obj) (p : Fin N → SimplexCategory)
    (m : SimplexCategoryᵒᵖ) : (X.obj (op p)).obj m :=
  (X.obj (op p)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (degenerate (X := X) c p)

/-- A cell is one of the strict endomorphisms when its two ends are constant. -/
theorem mem_homSubcomplex_iff {N : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)} {c : X.Obj}
    {q : Fin N → SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op ((MultiSimplex.cons N).obj (⦋1⦌, q)))).obj m) :
    σ ∈ (homSubcomplex (X := X) c c q).obj m ↔ ∀ e : Fin 2,
      (X.map ((MultiSimplex.cons N).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)).op).app m σ =
          constCell c ((MultiSimplex.cons N).obj (⦋0⦌, q)) m := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
  have h : ∀ (p : Fin (N + 1) → SimplexCategory) (τ : (X.obj (op p)).obj m),
      τ ∈ (SSet.Subcomplex.ofSimplex (degenerate (X := X) c p)).obj m ↔ τ = constCell c p m := by
    intro p τ
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨fun ⟨a, ha⟩ => ha.symm.trans (congrArg (fun g : m.unop ⟶ ⦋0⦌ =>
        (X.obj (op p)).map g.op (degenerate (X := X) c p)) (Subsingleton.elim _ _)),
      fun h => ⟨_, h.symm⟩⟩
  rw [Fin.forall_fin_two, e₀, e₁]
  exact and_congr (h _ _) (h _ _)

/-- Restrictions of constant cells are constant. -/
theorem map_constCell {N : ℕ} {X : NUpleSimplicialSpace.{u} N} (c : X.Obj)
    {p q : Fin N → SimplexCategory} (g : p ⟶ q) (m : SimplexCategoryᵒᵖ) :
    (X.map g.op).app m (constCell c q m) = constCell c p m :=
  (NatTrans.naturality_apply (X.map g.op) _ _).trans
    (congrArg ((X.obj (op p)).map _) (Canon.MultiSimplicialSpace.map_degenerate_self c g))

/-- Restrictions along composites. -/
theorem map_comp_app {N : ℕ} (X : NUpleSimplicialSpace.{u} N) {p q r : Fin N → SimplexCategory}
    (f : p ⟶ q) (g : q ⟶ r) (m : SimplexCategoryᵒᵖ) (σ : (X.obj (op r)).obj m) :
    (X.map (f ≫ g).op).app m σ = (X.map f.op).app m ((X.map g.op).app m σ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp g.op f.op) m) σ

/-- A cell of the endomorphisms is constant at the identity when it is constant at the object. -/
theorem constCell_identity_val {N : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)} (c : X.Obj)
    (p : Fin N → SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    (constCell (X := Hom (X := X) c c) (identity (X := X) c) p m).1 =
      constCell c ((MultiSimplex.cons N).obj (⦋1⦌, p)) m :=
  congrArg ((X.obj _).map _) (Canon.MultiSimplicialSpace.map_degenerate_self c _)

/-- The cells of a strict looping are those whose restrictions along maps that are constant in one
of the looped directions are constant at the object. -/
theorem mem_range_inclusion_iff : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k))
    (c : X.Obj) (j : (Fin n → SimplexCategory)ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op ((ones k).obj j.unop))).obj m),
    σ ∈ Set.range (((inclusion k X c).app j).app m) ↔
      ∀ (p : Fin (n + k) → SimplexCategory) (f : p ⟶ (ones k).obj j.unop), Collapses k f →
        (X.map f.op).app m σ = constCell c p m
  | 0, _, _, _, _, _, σ => ⟨fun _ _ _ ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _), fun _ => ⟨σ, rfl⟩⟩
  | k + 1, n, X, c, j, m, σ => by
    let q : Fin (n + k) → SimplexCategory := (ones k).obj j.unop
    have ih := mem_range_inclusion_iff k (Hom (X := X) c c) (identity (X := X) c) j m
    have hval : ∀ (h : σ ∈ (homSubcomplex (X := X) c c q).obj m) (p : Fin (n + k) → SimplexCategory)
        (f : p ⟶ q), (NatTrans.app ((Hom (X := X) c c).map f.op) m ⟨σ, h⟩ =
          constCell (X := Hom (X := X) c c) (identity (X := X) c) p m ↔
        (X.map ((MultiSimplex.cons (n + k)).map (X := (⦋1⦌, p)) (Y := (⦋1⦌, q)) (𝟙 _, f)).op).app m
          σ = constCell c ((MultiSimplex.cons (n + k)).obj (⦋1⦌, p)) m) := fun h p f =>
      Subtype.ext_iff.trans ⟨fun e => e.trans (constCell_identity_val c p m),
        fun e => e.trans (constCell_identity_val c p m).symm⟩
    constructor
    · rintro ⟨τ, rfl⟩ p f ⟨l, hl, e, he⟩
      let ρ := ((inclusion k (Hom (X := X) c c) (identity (X := X) c)).app j).app m τ
      have hρ := (ih ρ).1 ⟨τ, rfl⟩
      change (X.map f.op).app m ρ.1 = _
      cases l using Fin.cases with
      | zero =>
        let g : p ⟶ (MultiSimplex.cons (n + k)).obj (⦋0⦌, q) :=
          Fin.cases (motive := fun i => p i ⟶ (MultiSimplex.cons (n + k)).obj (⦋0⦌, q) i)
            (SimplexCategory.const (p 0) ⦋0⦌ 0) fun i => f i.succ
        let d := (MultiSimplex.cons (n + k)).map (X := (⦋0⦌, q)) (Y := (⦋1⦌, q))
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 q)
        have hf : g ≫ d = f := funext fun i => by
          cases i using Fin.cases with
          | zero => exact he.symm
          | succ i => exact Category.comp_id (f i.succ)
        rw [← hf]
        refine (map_comp_app X g d m ρ.1).trans ?_
        exact (congrArg ((X.map g.op).app m) ((mem_homSubcomplex_iff ρ.1).1 ρ.2 e)).trans
          (map_constCell c g m)
      | succ l =>
        let r : Fin (n + k) → SimplexCategory := fun i => p i.succ
        let g : p ⟶ (MultiSimplex.cons (n + k)).obj (⦋1⦌, r) :=
          Fin.cases (motive := fun i => p i ⟶ (MultiSimplex.cons (n + k)).obj (⦋1⦌, r) i)
            (f 0) fun i => 𝟙 (p i.succ)
        let d := (MultiSimplex.cons (n + k)).map (X := (⦋1⦌, r)) (Y := (⦋1⦌, q))
          (𝟙 _, fun i => f i.succ)
        have hf : g ≫ d = f := funext fun i => by
          cases i using Fin.cases with
          | zero => exact Category.comp_id (f 0)
          | succ i => exact Category.id_comp (f i.succ)
        rw [← hf]
        refine (map_comp_app X g d m ρ.1).trans ?_
        exact (congrArg ((X.map g.op).app m) ((hval ρ.2 r fun i => f i.succ).1
          (hρ r _ ⟨l, Nat.lt_of_succ_lt_succ hl, e, he⟩))).trans (map_constCell c g m)
    · intro h
      have hσ : σ ∈ (homSubcomplex (X := X) c c q).obj m := (mem_homSubcomplex_iff σ).2 fun e =>
        h _ _ ⟨0, Nat.succ_pos k, e, rfl⟩
      obtain ⟨τ, hτ⟩ := (ih ⟨σ, hσ⟩).2 fun p f ⟨l, hl, e, he⟩ =>
        (hval hσ p f).2 (h _ _ ⟨l.succ, Nat.succ_lt_succ hl, e, he⟩)
      exact ⟨τ, congrArg Subtype.val hτ⟩

/-- The first `k` entries of the multi-indices with `k` ones in front. -/
theorem ones_comp_eval_of_lt : ∀ (k : ℕ) {n : ℕ} (l : Fin (n + k)), l.val < k →
    ones k ⋙ Pi.eval (fun _ => SimplexCategory) l =
      (Functor.const (Fin n → SimplexCategory)).obj ⦋1⦌
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, _, l, h => by
    cases l using Fin.cases with
    | zero => rfl
    | succ l => exact ones_comp_eval_of_lt k l (Nat.lt_of_succ_lt_succ h)

/-- The other entries of the multi-indices with `k` ones in front. -/
theorem ones_comp_eval_of_eq_add : ∀ (k : ℕ) {n : ℕ} (i : Fin n) (l : Fin (n + k)),
    l.val = k + i.val →
    ones k ⋙ Pi.eval (fun _ => SimplexCategory) l = Pi.eval (fun _ : Fin n => SimplexCategory) i
  | 0, _, i, l, h => by
    obtain rfl : l = i := Fin.ext (h.trans (Nat.zero_add _))
    rfl
  | k + 1, _, i, l, h => by
    cases l using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ l => exact ones_comp_eval_of_eq_add k i l (by simp at h; omega)

/-- The multi-indices of loops in the first `k` directions are those with `k` ones in front. -/
theorem innerIncl_eq (k n : ℕ) :
    (MultiSimplex.innerIncl fun _ : Fin k => ⦋1⦌ : MultiSimplex n ⥤ MultiSimplex (k + n)) =
      ones k ⋙ Functor.pi' fun i : Fin (k + n) =>
        Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (Fin.cast (Nat.add_comm k n) i) := by
  refine Functor.pi_ext _ _ fun l => ?_
  rw [Functor.assoc, Functor.pi'_eval, MultiSimplex.innerIncl, Functor.pi'_eval]
  induction l using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    exact (ones_comp_eval_of_lt k _ i.2).symm
  | right i =>
    rw [Fin.addCases_right]
    exact (ones_comp_eval_of_eq_add k i _ rfl).symm

section Loops

variable {k n : ℕ} (X : Canon.MultiSimplicialSpace.{u} (k + n)) (c : X.Object)

/-- The space with its directions renamed, in which the looped directions stay in front. -/
abbrev renamed : NUpleSimplicialSpace.{u} (n + k) := (castIndex (Nat.add_comm k n)).obj X

/-- The cells of the renamed space with `k` ones in front are the cells of size one in the first `k`
directions. -/
def onesIso : (ones k).op ⋙ renamed X ≅ X.innerPart fun _ : Fin k => ⦋1⦌ :=
  Functor.isoWhiskerRight (NatIso.op (eqToIso (innerIncl_eq k n))) X

/-- Reading cells along an equality of multi-indices does not change which restrictions are
constant. -/
private theorem forall_collapses_iff {J J' : MultiSimplex n ⥤ MultiSimplex (k + n)} (h : J = J')
    (j : MultiSimplex n) (m : SimplexCategoryᵒᵖ) (σ : (X.obj (op (J'.obj j))).obj m) :
    (∀ (p : MultiSimplex (k + n)) (f : p ⟶ J.obj j), Canon.MultiSimplicialSpace.CollapsesOuter f →
        (X.map f.op).app m ((X.map ((eqToHom h).app j).op).app m σ) =
          (X.obj (op p)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (degenerate c p)) ↔
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ J'.obj j), Canon.MultiSimplicialSpace.CollapsesOuter f →
        (X.map f.op).app m σ =
          (X.obj (op p)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (degenerate c p) := by
  subst h
  simp

/-- A cell is a loop when it is a cell of the strict looping of the renamed space. -/
theorem onesIso_mem_iff (j : (MultiSimplex n)ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (σ : ((renamed X).obj (op ((ones k).obj j.unop))).obj m) :
    ((onesIso X).hom.app j).app m σ ∈
        (Canon.MultiSimplicialSpace.loopsSubcomplex X c j.unop).obj m ↔
      σ ∈ Set.range (((inclusion k (renamed X) c).app j).app m) := by
  refine Canon.MultiSimplicialSpace.mem_loopsSubcomplex_iff_const.trans
    ((forall_collapses_iff X c (innerIncl_eq k n) j.unop m σ).trans
      (Iff.trans ?_ (mem_range_inclusion_iff k (renamed X) c j m σ).symm))
  constructor
  · rintro h p f ⟨l, hl, e, he⟩
    exact h (fun i => p (Fin.cast (Nat.add_comm k n) i)) (fun i => f (Fin.cast (Nat.add_comm k n) i))
      ⟨⟨l.val, hl⟩, e, he⟩
  · rintro h p f ⟨i, e, he⟩
    exact h (fun l => p (Fin.cast (Nat.add_comm n k) l)) (fun l => f (Fin.cast (Nat.add_comm n k) l))
      ⟨⟨i.val, by omega⟩, i.2, e, he⟩

/-- The cells of the strict looping of the renamed space as loops. -/
def toLoops : strictLooping k (renamed X) c ⟶ loops X c where
  app j := SSet.Subcomplex.lift
    (B := Canon.MultiSimplicialSpace.loopsSubcomplex X c j.unop)
    ((inclusion k (renamed X) c).app j ≫ (onesIso X).hom.app j)
    (by rintro m _ ⟨σ, rfl⟩; exact (onesIso_mem_iff X c j m _).2 ⟨σ, rfl⟩)
  naturality {j j'} g := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((inclusion k (renamed X) c ≫ (onesIso X).hom).naturality g) m) σ

/-- The loops are the strict looping of the renamed space. -/
theorem isIso_toLoops : IsIso (toLoops X c) := by
  suffices ∀ j m, IsIso (((toLoops X c).app j).app m) from
    have : ∀ j, IsIso ((toLoops X c).app j) := fun j => NatIso.isIso_of_isIso_app _
    NatIso.isIso_of_isIso_app _
  intro j m
  have hε : Function.Bijective (((onesIso X).hom.app j).app m) :=
    (isIso_iff_bijective _).1 inferInstance
  rw [isIso_iff_bijective]
  refine ⟨fun σ τ h => inclusion_injective k (renamed X) c j m
    (hε.1 (a₁ := ((inclusion k (renamed X) c).app j).app m σ)
      (a₂ := ((inclusion k (renamed X) c).app j).app m τ) (congrArg Subtype.val h)), fun τ => ?_⟩
  obtain ⟨σ, hσ⟩ := hε.2 τ.1
  obtain ⟨ρ, hρ⟩ := (onesIso_mem_iff X c j m σ).1 (hσ ▸ τ.2)
  exact ⟨ρ, Subtype.ext ((congrArg _ hρ).trans hσ)⟩

end Loops

open NUpleSimplicialSpace

/-! ### Maps -/

/-- The map of strict endomorphisms induced by a map that carries `c` to `c'`. -/
def mapHomOfEq {N : ℕ} {X X' : NUpleSimplicialSpace.{u} (N + 1)} (F : X ⟶ X') {c : X.Obj}
    {c' : X'.Obj} (h : objMap F c = c') : Hom (X := X) c c ⟶ Hom (X := X') c' c' where
  app q := SSet.Subcomplex.lift (B := homSubcomplex (X := X') c' c' q.unop)
    ((homSubcomplex (X := X) c c q.unop).ι ≫
      F.app (op ((MultiSimplex.cons N).obj (⦋1⦌, q.unop))))
    (by rintro m _ ⟨σ, rfl⟩; subst h; exact (((mapHom (X := X) (Y := X') F c c).app q).app m σ).2)
  naturality {q q'} g := by
    subst h
    exact (mapHom (X := X) (Y := X') F c c).naturality g

/-- Identities go to identities. -/
theorem objMap_mapHomOfEq {N : ℕ} {X X' : NUpleSimplicialSpace.{u} (N + 1)} (F : X ⟶ X')
    {c : X.Obj} {c' : X'.Obj} (h : objMap F c = c') :
    objMap (mapHomOfEq F h) (identity (X := X) c) = identity (X := X') c' := by
  subst h
  exact Subtype.ext (Canon.MultiSimplicialSpace.map_degenerate F c _)

/-- The map of strict loopings induced by a map that carries `c` to `c'`. -/
def strictLoopingMap : (k : ℕ) → {n : ℕ} → {X X' : NUpleSimplicialSpace.{u} (n + k)} →
    (F : X ⟶ X') → {c : X.Obj} → {c' : X'.Obj} → objMap F c = c' →
      (strictLooping k X c ⟶ strictLooping k X' c')
  | 0, _, _, _, F, _, _, _ => F
  | k + 1, _, _, _, F, _, _, h => strictLoopingMap k (mapHomOfEq F h) (objMap_mapHomOfEq F h)

/-- On cells the map of strict loopings is the given map. -/
theorem strictLoopingMap_comp_inclusion : ∀ (k : ℕ) {n : ℕ}
    {X X' : NUpleSimplicialSpace.{u} (n + k)} (F : X ⟶ X') {c : X.Obj} {c' : X'.Obj}
    (h : objMap F c = c'), strictLoopingMap k F h ≫ inclusion k X' c' =
      inclusion k X c ≫ Functor.whiskerLeft (ones k).op F
  | 0, _, _, _, F, _, _, _ => (Category.comp_id F).trans (Category.id_comp F).symm
  | k + 1, _, X, X', F, c, c', h => by
    have ih := strictLoopingMap_comp_inclusion k (mapHomOfEq F h) (objMap_mapHomOfEq F h)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans ?_)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

/-- The maps of loops and of strict loopings correspond. -/
theorem toLoops_naturality {k n : ℕ} {X X' : Canon.MultiSimplicialSpace.{u} (k + n)} (F : X ⟶ X')
    {c : X.Object} {c' : X'.Object} (h : objMap F c = c') :
    strictLoopingMap k ((castIndex (Nat.add_comm k n)).map F) h ≫ toLoops X' c' =
      toLoops X c ≫ loopsMapTo F h := by
  refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext ?_)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (strictLoopingMap_comp_inclusion k ((castIndex (Nat.add_comm k n)).map F) h) j) m) σ
  refine (congrArg (((onesIso X').hom.app j).app m) e).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality
    ((NatTrans.op (eqToHom (innerIncl_eq k n))).app j)) m) _).symm

/-! ### Comparison with the iterated loopings -/

/-- The strict endomorphisms of an object map to the space of arrows of every space under the
given one. -/
noncomputable def homToOfEq {N : ℕ} {X Y : NUpleSimplicialSpace.{u} (N + 1)} (φ : X ⟶ Y)
    {c : X.Obj} {y : Y.Obj} (h : objMap φ c = y) : Hom (X := X) c c ⟶ Y.homSpace y y :=
  homTo X c c ≫ homSpaceMapOfEq φ h h

/-- The identity goes to the identity arrow. -/
theorem objMap_homToOfEq {N : ℕ} {X Y : NUpleSimplicialSpace.{u} (N + 1)} (φ : X ⟶ Y)
    {c : X.Obj} {y : Y.Obj} (h : objMap φ c = y) :
    objMap (homToOfEq φ h) (identity (X := X) c) = Y.idHom y :=
  (congrArg (objMap (homSpaceMapOfEq φ h h)) (objMap_homTo_identity c)).trans
    (objMap_homSpaceMapOfEq_idHom φ h)

/-- The strict looping mapped to the iterated looping of every space under the given one. -/
noncomputable def toLooping : (k : ℕ) → {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} (n + k)} →
    (φ : X ⟶ Y) → {c : X.Obj} → {y : Y.Obj} → objMap φ c = y →
      (strictLooping k X c ⟶ iteratedLooping k Y y)
  | 0, _, _, _, φ, _, _, _ => φ
  | k + 1, _, _, _, φ, _, _, h => toLooping k (homToOfEq φ h) (objMap_homToOfEq φ h)

/-- Squares of maps induce squares on the endomorphisms. -/
theorem homToOfEq_naturality {N : ℕ} {X X' Y Y' : NUpleSimplicialSpace.{u} (N + 1)} {φ : X ⟶ Y}
    {φ' : X' ⟶ Y'} {F : X ⟶ X'} {Ψ : Y ⟶ Y'} (w : F ≫ φ' = φ ≫ Ψ) {c : X.Obj} {c' : X'.Obj}
    {y : Y.Obj} {y' : Y'.Obj} (hF : objMap F c = c') (h : objMap φ c = y) (h' : objMap φ' c' = y')
    (hΨ : objMap Ψ y = y') :
    mapHomOfEq F hF ≫ homToOfEq φ' h' = homToOfEq φ h ≫ homSpaceMapOfEq Ψ hΨ hΨ := by
  subst hF
  have hc : objMap (F ≫ φ') c = y' := h'
  have hc' : objMap (φ ≫ Ψ) c = y' := by rw [← w]; exact h'
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homSpaceMapOfEq φ' h' h')
    (mapHom_comp_homTo F c c)).trans ((Category.assoc _ _ _).trans
      (Eq.trans (congrArg (homTo X c c ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  refine (homSpaceMapOfEq_comp F φ' rfl rfl h' h' hc hc).symm.trans
    (Eq.trans ?_ (homSpaceMapOfEq_comp φ Ψ h h hΨ hΨ hc' hc'))
  congr 1

/-- The comparison is natural in squares of maps. -/
theorem toLooping_naturality : ∀ (k : ℕ) {n : ℕ} {X X' Y Y' : NUpleSimplicialSpace.{u} (n + k)}
    {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {F : X ⟶ X'} {Ψ : Y ⟶ Y'} (_ : F ≫ φ' = φ ≫ Ψ) {c : X.Obj}
    {c' : X'.Obj} {y : Y.Obj} {y' : Y'.Obj} (hF : objMap F c = c') (h : objMap φ c = y)
    (h' : objMap φ' c' = y') (hΨ : objMap Ψ y = y'),
    strictLoopingMap k F hF ≫ toLooping k φ' h' = toLooping k φ h ≫ iteratedLoopingMap k Ψ hΨ
  | 0, _, _, _, _, _, _, _, _, _, w, _, _, _, _, _, _, _, _ => w
  | k + 1, _, _, _, _, _, _, _, _, _, w, _, _, _, _, hF, h, h', hΨ =>
    toLooping_naturality k (homToOfEq_naturality w hF h h' hΨ) _ _ _ _

/-- Along a levelwise weak homotopy equivalence from an injectively fibrant space to one with Kan
levels the comparison is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_toLooping : ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}
    (φ : X ⟶ Y) {c : X.Obj} {y : Y.Obj} (h : objMap φ c = y), Canon.IsInjectivelyFibrant X →
    (∀ K, SSet.KanComplex (Y.obj K)) → (∀ K, IsWeakEquivalence (φ.app K)) →
      ∀ j, IsWeakEquivalence ((toLooping k φ h).app j)
  | 0, _, _, _, _, _, _, _, _, _, hφ, j => hφ j
  | k + 1, _, _, _, φ, c, y, h, hX, hY, hφ, j =>
    isWeakEquivalence_toLooping k (homToOfEq φ h) (objMap_homToOfEq φ h)
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom c c hX)
      (kanComplex_homSpace_obj hY y y)
      (fun K => (isWeakEquivalence_homTo hX c c K).comp
        (isWeakEquivalence_homSpaceMapOfEq_app φ h h
          (Canon.IsInjectivelyFibrant.kanComplex_obj hX) hY hφ K)) j

/-! ### Loops and iterated loopings -/

section Comparison

variable {k n : ℕ} {X X' : Canon.MultiSimplicialSpace.{u} (k + n)}

/-- The loops at an object mapped to the iterated looping of the renamed space. -/
noncomputable def loopsTo (c : X.Object) {y : (renamed X).Obj} (h : c = y) :
    loops X c ⟶ iteratedLooping k (renamed X) y :=
  @inv _ _ _ _ (toLoops X c) (isIso_toLoops X c) ≫ toLooping k (𝟙 (renamed X)) h

/-- The comparison of the loops with the iterated looping is natural. -/
theorem loopsTo_naturality (F : X ⟶ X') {c : X.Object} {c' : X'.Object} (hF : objMap F c = c')
    {y : (renamed X).Obj} {y' : (renamed X').Obj} (h : c = y) (h' : c' = y')
    (hy : objMap ((castIndex (Nat.add_comm k n)).map F) y = y') :
    loopsMapTo F hF ≫ loopsTo c' h' =
      loopsTo c h ≫ iteratedLoopingMap k ((castIndex (Nat.add_comm k n)).map F) hy := by
  have := isIso_toLoops X c
  have := isIso_toLoops X' c'
  have w : loopsMapTo F hF ≫ inv (toLoops X' c') =
      inv (toLoops X c) ≫ strictLoopingMap k ((castIndex (Nat.add_comm k n)).map F) hF := by
    rw [IsIso.comp_inv_eq, Category.assoc, toLoops_naturality F hF, IsIso.inv_hom_id_assoc]
  have v := toLooping_naturality k (φ := 𝟙 (renamed X)) (φ' := 𝟙 (renamed X'))
    ((Category.comp_id ((castIndex (Nat.add_comm k n)).map F)).trans (Category.id_comp _).symm)
    hF h h' hy
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) v).trans (Category.assoc _ _ _).symm)

/-- For an injectively fibrant space the loops are weakly homotopy equivalent to the iterated
looping at every level. -/
theorem isWeakEquivalence_loopsTo (hX : Canon.IsInjectivelyFibrant X) (c : X.Object)
    {y : (renamed X).Obj} (h : c = y) (j : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((loopsTo c h).app j) :=
  have := isIso_toLoops X c
  have hX' := isInjectivelyFibrant_castIndex (Nat.add_comm k n) hX
  (isWeakEquivalence_of_isIso ((inv (toLoops X c)).app j)).comp
    (isWeakEquivalence_toLooping k (𝟙 (renamed X)) h hX'
      (Canon.IsInjectivelyFibrant.kanComplex_obj hX')
      (fun _ => isWeakEquivalence_of_isIso _) j)

end Comparison

end Published3.Links.StrictLooping
