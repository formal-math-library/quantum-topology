import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# Cones into coherent diagrams of simplicial abelian groups

A coherent diagram of simplicial abelian groups on a category `P` lets the simplices of chains of
paths in a chain `σ` of `P` act additively between the groups at its objects.  A cone with
parameters in a simplicial set `B` assigns, on the chains of a simplicial subset `A` of the nerve,
a simplex of the group at an object of the chain to a simplex of `B` and a chain of paths from an
added apex, compatibly with composition.  The cones form an abelian group.  For a diagram of the
values of complexes of modules these are the coherent cones under a generator, which is what
makes the homotopy theory of such cones linear.

## Main definitions

* `CoherentNerve.AbDiagram P`, with `AbDiagram.Hom` and `AbDiagram.comap`;
* `CoherentNerve.AbDiagram.cones D A B`: the cones, with `cones.restrict`, `cones.comap` and
  `cones.map`.
-/

universe v

open CategoryTheory Simplicial Opposite

namespace CoherentNerve

/-- The vertices of a simplex of dimension `n`, in the universe `v`. -/
abbrev Level (n : ℕ) : Type v := ULift.{v} (Fin (n + 1))

/-- A map of simplices on vertices. -/
abbrev levelMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : Level.{v} m →o Level.{v} n :=
  f.toOrderHom.uliftMap

/-- The inclusion of the vertices of a simplex into those of its cone. -/
abbrev aboveApex (n : ℕ) : Level.{v} n →o Level.{v} (n + 1) :=
  levelMap (SimplexCategory.δ 0)

/-- The apex of the cone on a simplex. -/
abbrev apex (n : ℕ) : Level.{v} (n + 1) := ⟨0⟩

/-- The cone of a map of simplices. -/
def coneMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : Level.{v} (m + 1) →o Level.{v} (n + 1) where
  toFun x := ⟨Fin.cases (motive := fun _ => Fin (n + 2)) 0 (fun i => (f.toOrderHom i).succ) x.down⟩
  monotone' := by
    rintro ⟨x⟩ ⟨y⟩ (h : x ≤ y)
    refine (?_ : Fin.cases (motive := fun _ => Fin (n + 2)) 0 (fun i => (f.toOrderHom i).succ) x ≤
      Fin.cases (motive := fun _ => Fin (n + 2)) 0 (fun i => (f.toOrderHom i).succ) y)
    induction x using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction y using Fin.cases with
      | zero => exact absurd (le_antisymm h (Fin.zero_le _)) (Fin.succ_ne_zero a)
      | succ b => exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))

/-- The cone of a map fixes the apex. -/
theorem coneMap_apex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : coneMap.{v} f (apex m) = apex n := rfl

/-- The cone of a map extends it. -/
theorem coneMap_aboveApex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Level.{v} m) :
    coneMap f (aboveApex m i) = aboveApex n (levelMap f i) := rfl

variable {P Q R : Type v} [Category.{v} P] [Category.{v} Q] [Category.{v} R]

/-- A coherent diagram of simplicial abelian groups on the category `P`. -/
structure AbDiagram (P : Type v) [Category.{v} P] where
  /-- The groups. -/
  obj : P → SimplicialObject AddCommGrpCat.{v}
  /-- The action of the chains of paths in a chain of `P`. -/
  act : ∀ {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ),
    (Chains i j).obj d → ((obj (σ.obj i.down)).obj d →+ (obj (σ.obj j.down)).obj d)
  /-- The action commutes with the simplicial operators. -/
  act_map : ∀ {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{v} n) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (s : (Chains i j).obj d) (x : (obj (σ.obj i.down)).obj d),
    act σ i j d' ((Chains i j).map θ s) ((obj _).map θ x) = (obj _).map θ (act σ i j d s x)
  /-- The action is natural in the chain of `P`. -/
  act_comap : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n) (i j : Level.{v} m)
    (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d),
    act σ (levelMap f i) (levelMap f j) d (Chains.push (levelMap f) s) =
      act (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) i j d s
  /-- The identity chains act as identities. -/
  act_id : ∀ {n : ℕ} (σ : ComposableArrows P n) (i : Level.{v} n) (d : SimplexCategoryᵒᵖ),
    act σ i i d (Chains.id i d) = AddMonoidHom.id _
  /-- The action respects composition. -/
  act_comp : ∀ {n : ℕ} (σ : ComposableArrows P n) (i j l : Level.{v} n) (d : SimplexCategoryᵒᵖ)
    (s : (Chains i j).obj d) (t : (Chains j l).obj d),
    act σ i l d (Chains.comp s t) = (act σ j l d t).comp (act σ i j d s)

namespace AbDiagram

variable (D D' : AbDiagram P)

/-- A map of coherent diagrams that commutes strictly with the actions. -/
@[ext] structure Hom where
  /-- The components. -/
  app : ∀ p, D.obj p ⟶ D'.obj p
  /-- The components commute with the actions. -/
  act_app : ∀ {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ)
    (s : (Chains i j).obj d) (x : (D.obj (σ.obj i.down)).obj d),
    (app (σ.obj j.down)).app d (D.act σ i j d s x) =
      D'.act σ i j d s ((app (σ.obj i.down)).app d x)

/-- The diagram pulled back along a functor. -/
def comap (u : Q ⥤ P) : AbDiagram Q where
  obj q := D.obj (u.obj q)
  act σ := D.act (σ ⋙ u)
  act_map σ := D.act_map (σ ⋙ u)
  act_comap f σ := D.act_comap f (σ ⋙ u)
  act_id σ := D.act_id (σ ⋙ u)
  act_comp σ := D.act_comp (σ ⋙ u)

/-- Pulling back is functorial. -/
theorem comap_comap (u : Q ⥤ P) (w : R ⥤ Q) : (D.comap u).comap w = D.comap (w ⋙ u) := rfl

variable {D D'} in
/-- A map pulled back along a functor. -/
def Hom.comap (f : Hom D D') (u : Q ⥤ P) : Hom (D.comap u) (D'.comap u) where
  app q := f.app (u.obj q)
  act_app σ := f.act_app (σ ⋙ u)

/-- The type of families of simplices indexed like cones. -/
abbrev Family (A : (nerve P).Subcomplex) (B : SSet.{v}) : Type v :=
  ∀ (n : ℕ) (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n) (d : SimplexCategoryᵒᵖ),
    B.obj d → (Chains (apex n) (aboveApex n j)).obj d →
      (D.obj ((σ.1 : ComposableArrows P n).obj j.down)).obj d

/-- The cones into `D` on `A` with parameters in `B`. -/
def cones (A : (nerve P).Subcomplex) (B : SSet.{v}) : AddSubgroup (D.Family A B) where
  carrier := {h |
    (∀ (n : ℕ) (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n) (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d')
      (b : B.obj d) (s : (Chains (apex n) (aboveApex n j)).obj d),
      h n σ j d' (B.map θ b) ((Chains _ _).map θ s) = (D.obj _).map θ (h n σ j d b s)) ∧
    (∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : A.obj (op ⦋n⦌)) (j : Level.{v} m)
      (d : SimplexCategoryᵒᵖ) (b : B.obj d) (s : (Chains (apex m) (aboveApex m j)).obj d),
      h n σ (levelMap f j) d b (Chains.push (coneMap f) s) =
        h m ((A : SSet.{v}).map f.op σ) j d b s) ∧
    ∀ (n : ℕ) (σ : A.obj (op ⦋n⦌)) (i j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (b : B.obj d)
      (s : (Chains (apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d),
      h n σ j d b (Chains.comp s (Chains.push (aboveApex n) t)) =
        D.act σ.1 i j d t (h n σ i d b s)}
  add_mem' := by
    rintro g h ⟨g₁, g₂, g₃⟩ ⟨h₁, h₂, h₃⟩
    refine ⟨fun n σ j d d' θ b s => ?_, fun m n f σ j d b s => ?_, fun n σ i j d b s t => ?_⟩
    · simp only [Pi.add_apply, g₁, h₁, map_add]
    · exact congrArg₂ (· + ·) (g₂ m n f σ j d b s) (h₂ m n f σ j d b s)
    · simp only [Pi.add_apply, g₃, h₃, map_add]
  zero_mem' := by
    refine ⟨fun n σ j d d' θ b s => ?_, fun m n f σ j d b s => rfl, fun n σ i j d b s t => ?_⟩ <;>
      simp only [Pi.zero_apply, map_zero]
  neg_mem' := by
    rintro h ⟨h₁, h₂, h₃⟩
    refine ⟨fun n σ j d d' θ b s => ?_, fun m n f σ j d b s => ?_, fun n σ i j d b s t => ?_⟩
    · simp only [Pi.neg_apply, h₁, map_neg]
    · exact congrArg Neg.neg (h₂ m n f σ j d b s)
    · simp only [Pi.neg_apply, h₃, map_neg]

namespace cones

variable {D D'} {A A' : (nerve P).Subcomplex} {B B' : SSet.{v}} (h : D.cones A B)

/-- Cones commute with the simplicial operators. -/
theorem val_map {n : ℕ} (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (b : B.obj d) (s : (Chains (apex n) (aboveApex n j)).obj d) :
    h.1 n σ j d' (B.map θ b) ((Chains _ _).map θ s) = (D.obj _).map θ (h.1 n σ j d b s) :=
  h.2.1 n σ j d d' θ b s

/-- Cones are natural in the chain of `P`. -/
theorem val_comap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : A.obj (op ⦋n⦌)) (j : Level.{v} m)
    {d : SimplexCategoryᵒᵖ} (b : B.obj d) (s : (Chains (apex m) (aboveApex m j)).obj d) :
    h.1 n σ (levelMap f j) d b (Chains.push (coneMap f) s) =
      h.1 m ((A : SSet.{v}).map f.op σ) j d b s :=
  h.2.2.1 m n f σ j d b s

/-- Cones respect composition. -/
theorem val_comp {n : ℕ} (σ : A.obj (op ⦋n⦌)) (i j : Level.{v} n) {d : SimplexCategoryᵒᵖ}
    (b : B.obj d) (s : (Chains (apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d) :
    h.1 n σ j d b (Chains.comp s (Chains.push (aboveApex n) t)) =
      D.act σ.1 i j d t (h.1 n σ i d b s) :=
  h.2.2.2 n σ i j d b s t

variable (D) in
/-- Restriction to fewer chains and along a map of parameters. -/
def restrict (hA : A' ≤ A) (g : B' ⟶ B) : D.cones A B →+ D.cones A' B' where
  toFun h := ⟨fun n σ j d b s => h.1 n ⟨σ.1, hA _ σ.2⟩ j d (g.app d b) s,
    fun n σ j _ d' θ b s =>
      (congrArg (fun x => h.1 n ⟨σ.1, hA _ σ.2⟩ j d' x ((Chains _ _).map θ s))
        (NatTrans.naturality_apply g θ b)).trans (val_map h _ j θ _ s),
    fun _ _ f _ j _ _ s => val_comap h f _ j _ s,
    fun _ _ i j _ _ s t => val_comp h _ i j _ s t⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (D) in
/-- The cones pulled back along a functor, on the chains that land in `A`. -/
def comap (u : Q ⥤ P) {A'' : (nerve Q).Subcomplex} (hA : A'' ≤ A.preimage (nerveMap u)) :
    D.cones A B →+ (D.comap u).cones A'' B where
  toFun h := ⟨fun n σ j d b s => h.1 n ⟨(nerveMap u).app _ σ.1, hA _ σ.2⟩ j d b s,
    fun _ _ _ _ _ θ _ s => val_map h _ _ θ _ s,
    fun _ _ f _ j _ _ s => val_comap h f _ j _ s,
    fun _ _ i j _ _ s t => val_comp h _ i j _ s t⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The image of cones under a map of diagrams. -/
def map (f : Hom D D') : D.cones A B →+ D'.cones A B where
  toFun h := ⟨fun n σ j d b s => (f.app _).app d (h.1 n σ j d b s),
    fun _ σ j _ d' θ b s =>
      (congrArg (fun x => (f.app _).app d' x) (val_map h σ j θ b s)).trans
        (NatTrans.naturality_apply (f.app _) θ _),
    fun _ _ g σ j d b s => congrArg (fun x => (f.app _).app d x) (val_comap h g σ j b s),
    fun _ σ i j d b s t =>
      (congrArg (fun x => (f.app _).app d x) (val_comp h σ i j b s t)).trans
        (f.act_app _ i j d t _)⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun d =>
    funext fun _ => funext fun _ => map_zero ((f.app _).app d).hom)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun d =>
    funext fun _ => funext fun _ => map_add ((f.app _).app d).hom _ _)

end cones

end AbDiagram

end CoherentNerve
