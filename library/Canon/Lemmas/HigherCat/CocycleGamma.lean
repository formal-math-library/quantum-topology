import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.EssentiallyConstantComplete
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The double delooping of a commutative group, completed

A commutative group `A` gives a symmetric monoidal 2-category with one object, one 1-morphism and
the elements of `A` as 2-morphisms, the `Γ`-object `barGamma`.  It is not complete, because its
2-morphisms are invertible and its spaces of lower morphisms do not see them.  The 2-cocycles with
values in `A` on the ordered sets of grid vertices form a complete one, which is essentially
constant, and a 2-morphism gives the cocycle that is the cup product of its two directions.

## Main definitions

* `HigherCat.cocycleGamma k A`: the `Γ`-object of 2-cocycles, with `k` directions.
* `HigherCat.barToCocycle φ`: the map to it from the double bar construction of a group that `φ`
  maps to `A`.
* `HigherCat.cocycleGamma.integral`: the element of `A` that a 2-morphism of it gives.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_cocycleGamma`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

namespace HigherCat

section OrderCocycles

variable (P Q : Type) [Preorder P] [Preorder Q] (A : Type u) [AddCommGroup A]

/-- The 2-cocycles of an ordered set, as functions of the chains of three elements. -/
def orderCocycles : AddSubgroup ((Fin 3 →o P) → A) where
  carrier := {c | ∀ y : Fin 4 →o P,
    c (y.comp (Fin.succAboveOrderEmb 0).toOrderHom) +
      c (y.comp (Fin.succAboveOrderEmb 2).toOrderHom) =
    c (y.comp (Fin.succAboveOrderEmb 1).toOrderHom) +
      c (y.comp (Fin.succAboveOrderEmb 3).toOrderHom)}
  zero_mem' _ := rfl
  add_mem' {a b} ha hb y := by
    simp only [Pi.add_apply]
    rw [add_add_add_comm, ha y, hb y, add_add_add_comm]
  neg_mem' {a} ha y := by
    simp only [Pi.neg_apply]
    rw [← neg_add, ha y, neg_add]

variable {P Q}

/-- Restriction of cocycles along a monotone map. -/
def orderCocycles.comap (f : P →o Q) : orderCocycles Q A →+ orderCocycles P A where
  toFun c := ⟨fun e => c.1 (f.comp e), fun y => c.2 (f.comp y)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end OrderCocycles

variable (k : ℕ) (A : Type u) [AddCommGroup A]

/-- The action of a morphism of multi-indices on grid vertices, as a monotone map. -/
def GridVertex.mapHom {m m' : Fin k → SimplexCategory} (θ : m ⟶ m') :
    GridVertex m →o GridVertex m' :=
  ⟨GridVertex.map θ, fun _ _ h i => (θ i).toOrderHom.monotone (h i)⟩

/-- The simplicial groups of 2-cocycles on the products of grids and simplices. -/
def cocycleMon : (Fin k → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u} where
  obj m :=
    { obj := fun n => AddCommMonCat.of (orderCocycles (GridVertex m.unop × Fin (n.unop.len + 1)) A)
      map := fun φ => AddCommMonCat.ofHom
        (orderCocycles.comap A (OrderHom.prodMap OrderHom.id φ.unop.toOrderHom))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ => AddCommMonCat.ofHom
        (orderCocycles.comap A (OrderHom.prodMap (GridVertex.mapHom k θ.unop) OrderHom.id))
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `Γ`-object of 2-cocycles on the products of grids and simplices. -/
def cocycleGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} k :=
  (cocycleMon k A ⋙ (Functor.whiskeringRight _ _ _).obj gammaSet ⋙ flipFunctor _ _ _).flip

variable {k A}

/-- The levels are Kan complexes, as simplicial groups. -/
theorem kanComplex_cocycleGamma (m : SegalGamma) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((cocycleGamma k A).obj m).obj K) :=
  let : ∀ n, AddCommGroup ((((cocycleGamma k A).obj m).obj K).obj n) := fun n =>
    inferInstanceAs (AddCommGroup
      (Fin (show ℕ from m) → orderCocycles (GridVertex K.unop × Fin (n.unop.len + 1)) A))
  SSet.kanComplex_of_addCommGroup _ fun _ _ _ => rfl

/-- The part of a grid times a simplex that a map of the simplex to the interval sends to `0`,
pushed to the first vertex of the grid. -/
def GridVertex.collapse (K : Fin k → SimplexCategory) {n : SimplexCategory} (t : n ⟶ ⦋1⦌) :
    GridVertex K × Fin (n.len + 1) →o GridVertex K × Fin (n.len + 1) where
  toFun p := (if t.toOrderHom p.2 = 0 then 0 else p.1, p.2)
  monotone' p q h := by
    refine ⟨?_, h.2⟩
    dsimp only
    split_ifs with hp hq hq
    · exact le_rfl
    · exact fun _ => Fin.zero_le _
    · exact absurd (le_antisymm (hq ▸ t.toOrderHom.monotone h.2) (Fin.zero_le _)) hp
    · exact h.1

/-- A level is contracted to the level `(0, …, 0)`. -/
theorem isEssentiallyConstant_cocycleGamma (m : SegalGamma) :
    IsEssentiallyConstant ((cocycleGamma k A).obj m) := by
  intro K
  let X := (cocycleGamma k A).obj m
  let v : zeroIndex k ⟶ K := fun i => SimplexCategory.const ⦋0⦌ (K i) 0
  refine isWeakEquivalence_of_homotopyInverse _ (X.map v.op) ?_ ?_
  · rw [← X.map_comp, ← op_comp, show v ≫ toZero K = 𝟙 _ from
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _]
    exact congrArg _ (X.map_id _)
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := { app := fun n => ↾fun z i => orderCocycles.comap A
                  (GridVertex.collapse K (SSet.stdSimplex.objEquiv z.2)) (z.1 i)
               naturality := fun _ _ _ => rfl }
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }
    · exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => rfl)
    · exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => rfl)
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- The `Γ`-object of 2-cocycles is a symmetric monoidal complete fold Segal space. -/
theorem isSymmetricMonoidalComplete_cocycleGamma :
    IsSymmetricMonoidalComplete (cocycleGamma k A) := by
  have hc : ∀ m, IsCompleteNFoldSegal ((cocycleGamma k A).obj m) := fun m =>
    (isEssentiallyConstant_cocycleGamma m).isCompleteNFoldSegal (kanComplex_cocycleGamma m)
  refine ⟨⟨fun m => (hc m).1, fun m K => ?_⟩, hc⟩
  let Y := ((cocycleGamma k A).obj (1 : ℕ)).obj K
  let r := Pi.lift fun β : Fin m => ((cocycleGamma k A).map (SegalGamma.segalMorphism m β)).app K
  let s : (∏ᶜ fun _ : Fin m => Y) ⟶ ((cocycleGamma k A).obj m).obj K :=
    { app := fun n => ↾fun x β => (Pi.π (fun _ : Fin m => Y) β).app n x 0
      naturality := fun n n' θ => ConcreteCategory.hom_ext _ _ fun x => funext fun β =>
        congrFun (NatTrans.naturality_apply (Pi.π (fun _ : Fin m => Y) β) θ x) 0 }
  have hrs : r ≫ s = 𝟙 _ := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => funext fun β => ?_)
    refine (congrFun (congr($(NatTrans.congr_app (Pi.lift_π
      (fun β : Fin m => ((cocycleGamma k A).map (SegalGamma.segalMorphism m β)).app K) β) n) x))
        0).trans ?_
    exact gammaPush_segalMorphism m β _ _
  have hsr : s ≫ r = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_)
    refine (gammaPush_segalMorphism m β _ _).trans ?_
    exact congrArg ((Pi.π (fun _ : Fin m => Y) β).app n x) (Subsingleton.elim 0 j)
  have : IsIso r := ⟨s, hrs, hsr⟩
  exact isWeakEquivalence_of_isIso r

section Cup

variable {K K' : Fin (1 + 1) → SimplexCategory}

/-- The vertex of a grid with two directions that has the first coordinate of one vertex and the
second coordinate of another. -/
def GridVertex.corner (p q : GridVertex K) : GridVertex K :=
  fun i => if i = 0 then p i else q i

/-- Morphisms of multi-indices respect corners. -/
theorem GridVertex.map_corner (θ : K ⟶ K') (p q : GridVertex K) :
    GridVertex.map θ (corner p q) = corner (GridVertex.map θ p) (GridVertex.map θ q) :=
  funext fun i => apply_ite (θ i).toOrderHom (i = 0) (p i) (q i)

/-- Changing the first coordinate of a corner. -/
theorem GridVertex.update_corner_zero (p q r : GridVertex K) :
    Function.update (corner p q) 0 (r 0) = corner r q := by
  funext i
  fin_cases i <;> rfl

/-- Changing the second coordinate of a corner. -/
theorem GridVertex.update_corner_one (p q r : GridVertex K) :
    Function.update (corner p q) 1 (r 1) = corner p r := by
  funext i
  fin_cases i <;> rfl

variable {B : Type} [AddCommGroup B] (φ : B →+ A)

/-- The image in `A` of the cup product of the two directions of a box function, as a 2-cocycle: at
a chain of three vertices it takes the box between the first two in the first direction and between
the last two in the second. -/
def boxSubmonoid.cup (K : Fin (1 + 1) → SimplexCategory) (n : ℕ) :
    boxSubmonoid B K →+ orderCocycles (GridVertex K × Fin (n + 1)) A where
  toFun f := ⟨fun e => φ (f.1 (.corner (e 0).1 (e 1).1) (.corner (e 1).1 (e 2).1)), fun y => by
    have h₀ := f.2.2 0 (.corner (y 0).1 (y 2).1) (.corner (y 2).1 (y 3).1) ((y 1).1 0)
      ((y.monotone (by decide : (0 : Fin 4) ≤ 1)).1 0)
      ((y.monotone (by decide : (1 : Fin 4) ≤ 2)).1 0)
    have h₁ := f.2.2 1 (.corner (y 0).1 (y 1).1) (.corner (y 1).1 (y 3).1) ((y 2).1 1)
      ((y.monotone (by decide : (1 : Fin 4) ≤ 2)).1 1)
      ((y.monotone (by decide : (2 : Fin 4) ≤ 3)).1 1)
    rw [GridVertex.update_corner_zero, GridVertex.update_corner_zero] at h₀
    rw [GridVertex.update_corner_one, GridVertex.update_corner_one] at h₁
    change φ (f.1 (.corner (y 1).1 (y 2).1) (.corner (y 2).1 (y 3).1)) +
      φ (f.1 (.corner (y 0).1 (y 1).1) (.corner (y 1).1 (y 3).1)) =
        φ (f.1 (.corner (y 0).1 (y 2).1) (.corner (y 2).1 (y 3).1)) +
          φ (f.1 (.corner (y 0).1 (y 1).1) (.corner (y 1).1 (y 2).1))
    rw [← map_add, ← map_add, h₀, h₁, add_comm, add_assoc, add_comm]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)

/-- The map from the double bar construction of a commutative group `B`, lifted to the universe of
`A`, to the `Γ`-object of 2-cocycles with values in `A`. -/
def barToCocycle : (barGamma (1 + 1)).obj (AddCommMonCat.of B) ⋙
    (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ cocycleGamma (1 + 1) A where
  app m :=
    { app := fun K =>
        { app := fun n => ↾fun c : ULift (Fin (show ℕ from m) → boxSubmonoid B K.unop) =>
            fun i => boxSubmonoid.cup φ K.unop n.unop.len (c.down i)
          naturality := fun _ _ _ => rfl }
      naturality := fun K K' θ => by
        refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_)
        refine funext fun i : Fin (show ℕ from m) => ?_
        refine Subtype.ext (funext fun e : Fin 3 →o GridVertex K'.unop × Fin (n.unop.len + 1) => ?_)
        exact congrArg φ (congrArg₂ (c.down i).1 (GridVertex.map_corner θ.unop _ _)
          (GridVertex.map_corner θ.unop _ _)) }
  naturality m m' f := by
    refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun n =>
      ConcreteCategory.hom_ext _ _ fun c => ?_))
    let ψ := boxSubmonoid.cup φ K.unop n.unop.len
    have h (x : Fin (show ℕ from m) → boxSubmonoid B K.unop) (j : Fin (show ℕ from m')) :
        ψ (gammaPush f.hom.toFun x j) = gammaPush f.hom.toFun (fun i => ψ (x i)) j := by
      simp only [gammaPush, map_sum, apply_ite ψ, map_zero]
    exact funext (h c.down)

/-- The chain from the first vertex of a grid through a given one to the last. -/
def GridVertex.chain (v : GridVertex K) : Fin 3 →o GridVertex K × Fin 1 where
  toFun := ![(0, 0), (v, 0), (fun _ => Fin.last _, 0)]
  monotone' := Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
    ⟨⟨fun _ => Fin.zero_le _, le_rfl⟩, ⟨fun _ => Fin.le_last _, le_rfl⟩⟩)

/-- The integral over the whole grid of a 2-cocycle, as a 2-morphism of the `Γ`-object: the
difference of its values at the two triangles. -/
def cocycleGamma.integral (c : (((cocycleGamma (1 + 1) A).obj (1 : ℕ)).obj (op K)) _⦋0⦌) : A :=
  let c : Fin 1 → orderCocycles (GridVertex K × Fin 1) A := c
  (c 0).1 (GridVertex.chain (.corner (fun _ => Fin.last _) 0)) -
    (c 0).1 (GridVertex.chain (.corner 0 fun _ => Fin.last _))

/-- The integral of the cocycle of a box function is the image of its value at the whole grid. -/
theorem integral_barToCocycle (c : Fin 1 → boxSubmonoid B K) :
    cocycleGamma.integral
        ((((barToCocycle φ).app (1 : ℕ)).app (op K)).app (op ⦋0⦌) (ULift.up c)) =
      φ ((c 0).1 0 fun _ => Fin.last _) := by
  let v : GridVertex K := fun _ => Fin.last _
  have h₁ : GridVertex.corner 0 (.corner v 0) = 0 := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h₂ : GridVertex.corner (.corner v 0) v = v := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h₃ : (c 0).1 (.corner 0 (.corner 0 v)) (.corner (.corner 0 v) v) = 0 :=
    (c 0).2.1 _ _ ⟨0, le_rfl⟩
  exact (congrArg₂ (· - ·) (congrArg φ (congrArg₂ (c 0).1 h₁ h₂))
    ((congrArg φ h₃).trans (map_zero φ))).trans (sub_zero _)

end Cup

end HigherCat
