/-
Simplicial spaces on which all maps of finite sets act, and the maps from their values to lifts of
families of elements along a completion.
-/
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# Simplicial spaces on finite sets

A functor `A` from the finite sets `{0, …, n}` with all maps to simplicial sets restricts to a
simplicial space with a diagonal, its realisation. If `B` stands for `A {0}` and `W` for the
realisation, a simplex of `A S` gives a map from the families of elements of `S` to `W` with lifts
to `B` of its values at the constant families.

## Main definitions

* `FurtherProofs.FiniteSets`: the finite sets `{0, …, n}` with all maps;
* `FurtherProofs.FiniteSets.toLifts`: the map to the families with lifts.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open CobordismProgram.Bisimplicial (diag)

namespace FurtherProofs

/-- The finite sets `{0, …, n}`. -/
@[ext]
structure FiniteSets where
  /-- The last element. -/
  last : ℕ

namespace FiniteSets

/-- The morphisms are all maps. -/
instance : Category FiniteSets where
  Hom S T := Fin (S.last + 1) → Fin (T.last + 1)
  id _ := id
  comp f g := g ∘ f

/-- The monotone maps among all maps. -/
def ofSimplex : SimplexCategory ⥤ FiniteSets where
  obj n := ⟨n.len⟩
  map f := f.toOrderHom

/-- The simplicial set of all families of elements of `S`. -/
abbrev codiscrete (S : FiniteSets) : SSet.{u} :=
  ofSimplex.op ⋙ yoneda.obj S ⋙ uliftFunctor.{u}

/-- The elements of `S`, as a discrete simplicial set. -/
abbrev points (S : FiniteSets) : SSet.{u} := (Functor.const _).obj (ULift.{u} (Fin (S.last + 1)))

/-- The constant families. -/
def constants (S : FiniteSets) : points.{u} S ⟶ codiscrete S where
  app _ := ↾fun s => ⟨fun _ => s.down⟩
  naturality _ _ _ := rfl

/-- An element of `S`, as a map. -/
abbrev point {S : FiniteSets} (s : Fin (S.last + 1)) : (⟨0⟩ : FiniteSets) ⟶ S := fun _ => s

/-- The map to `{0}`. -/
abbrev toZero (S : FiniteSets) : S ⟶ ⟨0⟩ := fun _ => 0

variable (A : FiniteSetsᵒᵖ ⥤ SSet.{u})

/-- Restrictions along composites. -/
theorem map_map_apply {S T U : FiniteSets} (f : S ⟶ T) (g : T ⟶ U) (m : SimplexCategoryᵒᵖ)
    (x : (A.obj (op U)).obj m) :
    (A.map f.op).app m ((A.map g.op).app m x) = (A.map (f ≫ g).op).app m x := by
  rw [op_comp, A.map_comp]
  rfl

/-- The realisation of a simplicial space on which all maps of finite sets act. -/
noncomputable abbrev realisation : SSet.{u} := diag.obj (ofSimplex.op ⋙ A)

/-- A simplex of `A S` and a family of elements of `S` give a simplex of the realisation. -/
def familyValue (S : FiniteSets) : codiscrete.{u} S ⊗ A.obj (op S) ⟶ realisation A where
  app m := ↾fun x => (A.map x.1.down.op).app m x.2
  naturality m m' θ := by
    ext ⟨⟨t⟩, x⟩
    refine (NatTrans.naturality_apply (A.map _) θ x).trans (congrArg ((A.obj _).map θ) ?_)
    exact (map_map_apply A (ofSimplex.map θ.unop) t m x).symm

/-- The values of a simplex of `A S` at the elements of `S`. -/
def pointValue (S : FiniteSets) : points.{u} S ⊗ A.obj (op S) ⟶ A.obj (op ⟨0⟩) where
  app m := ↾fun x => (A.map (point x.1.down).op).app m x.2
  naturality m m' θ := by
    ext ⟨⟨s⟩, x⟩
    exact NatTrans.naturality_apply (A.map (point s).op) θ x

/-- The constant simplices of the realisation. -/
def ofPoint : A.obj (op ⟨0⟩) ⟶ realisation A where
  app m := ↾fun x => (A.map (toZero (ofSimplex.obj m.unop)).op).app m x
  naturality m m' θ := by
    ext x
    refine (NatTrans.naturality_apply (A.map _) θ x).trans (congrArg ((A.obj _).map θ) ?_)
    exact (map_map_apply A (ofSimplex.map θ.unop) (toZero _) m x).symm

variable {A} {B W : SSet.{u}} (v : A.obj (op ⟨0⟩) ⟶ B) (j : realisation A ⟶ W) (Br : B ⟶ W)

/-- The values at the elements lift those at the constant families. -/
theorem toLifts_condition (h : v ≫ Br = ofPoint A ≫ j) (S : FiniteSets) :
    MonoidalClosed.curry (pointValue A S ≫ v) ≫ (ihom (points.{u} S)).map Br =
      MonoidalClosed.curry (familyValue A S ≫ j) ≫
        (MonoidalClosed.pre (constants.{u} S)).app W := by
  rw [← MonoidalClosed.curry_natural_right, MonoidalClosed.curry_pre_app, Category.assoc, h,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (fun f => MonoidalClosed.curry (f ≫ j)) ?_
  ext m ⟨⟨s⟩, x⟩
  exact map_map_apply A (toZero _) (point s) m x

/-- The map from `A S` to the maps from the families of elements of `S` to `W` with a lift to `B` of
their restriction to the constant families. -/
noncomputable def toLifts (h : v ≫ Br = ofPoint A ≫ j) (S : FiniteSets) :
    A.obj (op S) ⟶ pullback ((ihom (points.{u} S)).map Br)
      ((MonoidalClosed.pre (constants.{u} S)).app W) :=
  pullback.lift _ _ (toLifts_condition v j Br h S)

end FiniteSets

end FurtherProofs
