/-
Discrete simplicial sets with an action of a discrete monoid or group, and constant functors
from Segal's category on them.
-/
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Algebra.Group.Action.Defs

/-!
# Discrete simplicial monoids and their actions

The constant simplicial set on a type; a monoid gives a monoid object of simplicial sets, a
group gives a group object, and an action of the monoid on a type gives a module object.
These are the examples against which the equivariant mapping spaces and the homotopy fixed
points are tested.

The functor from Segal's category `Γ` to n-uple simplicial spaces that is constant at the
constant n-uple simplicial space on a type carries, for an action of a monoid on the type, an
action of the constant simplicial monoid on every level, for which all structure maps are
equivariant. These are examples against which actions on spaces of functors are tested.
-/

open CategoryTheory MonoidalCategory

universe u

namespace HigherCat

/-- The constant simplicial set on a type: every simplex is a point of the type and every
simplicial operator is the identity. -/
def discreteSSet (S : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj S

/-- Constant simplicial sets are Kan complexes. -/
instance discreteSSet.instKanComplex (S : Type u) : SSet.KanComplex (discreteSSet S) :=
  discrete_kanComplex S

/-- A simplex of the constant simplicial set, as a point of the type. -/
def discreteSSet.toPoint {S : Type u} {n : SimplexCategoryᵒᵖ} (x : (discreteSSet S).obj n) : S :=
  x

/-- A point of the type, as a simplex of the constant simplicial set. -/
def discreteSSet.ofPoint {S : Type u} (n : SimplexCategoryᵒᵖ) (s : S) : (discreteSSet S).obj n :=
  s

/-- The simplicial operators of a constant simplicial set are identities. -/
theorem discreteSSet.map_apply {S : Type u} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (x : (discreteSSet S).obj n) : (discreteSSet S).map θ x = x :=
  rfl

/-- A monoid, as a constant simplicial monoid. -/
instance discreteSSet.instMonObj (M : Type u) [Monoid M] : MonObj (discreteSSet M) where
  one := { app := fun n => ↾fun _ => discreteSSet.ofPoint n (1 : M) }
  mul := { app := fun n => ↾fun x =>
    discreteSSet.ofPoint n (discreteSSet.toPoint x.1 * discreteSSet.toPoint x.2) }
  one_mul := by
    ext n x
    exact one_mul (discreteSSet.toPoint x.2)
  mul_one := by
    ext n x
    exact mul_one (discreteSSet.toPoint x.1)
  mul_assoc := by
    ext n x
    exact mul_assoc (discreteSSet.toPoint x.1.1) (discreteSSet.toPoint x.1.2)
      (discreteSSet.toPoint x.2)

/-- A group, as a constant simplicial group. -/
instance discreteSSet.instGrpObj (Γ : Type u) [Group Γ] : GrpObj (discreteSSet Γ) where
  inv := { app := fun n => ↾fun x => discreteSSet.ofPoint n (discreteSSet.toPoint x)⁻¹ }
  left_inv := by
    ext n x
    exact inv_mul_cancel (discreteSSet.toPoint x)
  right_inv := by
    ext n x
    exact mul_inv_cancel (discreteSSet.toPoint x)

/-- An action of a monoid on a type, as an action of the constant simplicial monoid on the
constant simplicial set. -/
instance discreteSSet.instModObj (M S : Type u) [Monoid M] [MulAction M S] :
    ModObj (discreteSSet M) (discreteSSet S) where
  smul := { app := fun n => ↾fun x =>
    discreteSSet.ofPoint n (discreteSSet.toPoint x.1 • discreteSSet.toPoint x.2) }
  one_smul := by
    ext n x
    exact one_smul M (discreteSSet.toPoint x.2)
  mul_smul := by
    ext n x
    exact mul_smul (discreteSSet.toPoint x.1.1) (discreteSSet.toPoint x.1.2)
      (discreteSSet.toPoint x.2)

/-- The map of constant simplicial sets attached to a function. -/
def discreteSSetMap {S T : Type u} (f : S → T) : discreteSSet S ⟶ discreteSSet T where
  app n := ↾fun s => discreteSSet.ofPoint n (f (discreteSSet.toPoint s))

/-- The simplex of the internal hom into a constant simplicial set that is constant at a
point. -/
def ihomConst (S : Type u) (P : SSet.{u}) (n : SimplexCategoryᵒᵖ) (s : S) :
    ((ihom P).obj (discreteSSet S)).obj n :=
  Functor.HomObj.ofNatTrans { app := fun c => ↾fun _ => discreteSSet.ofPoint c s }

/-- The constant simplex of the internal hom takes its value everywhere. -/
theorem ihomConst_app (S : Type u) (P : SSet.{u}) (n : SimplexCategoryᵒᵖ) (s : S)
    (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (x : P.obj c) :
    discreteSSet.toPoint ((ihomConst S P n s).app c b x) = s :=
  rfl

/-- A simplex of the internal hom into a constant simplicial set takes the same value on a
simplex of the source and on its images under the simplicial operators. -/
theorem ihom_discreteSSet_app_map (S : Type u) {P : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (a : ((ihom P).obj (discreteSSet S)).obj n) {c d : SimplexCategoryᵒᵖ} (b : n ⟶ c)
    (θ : c ⟶ d) (x : P.obj c) :
    discreteSSet.toPoint (a.app d (b ≫ θ) (P.map θ x)) = discreteSSet.toPoint (a.app c b x) :=
  congrArg (fun f => discreteSSet.toPoint (f x)) (a.naturality θ b)

section ConstGamma

/-- The functor from Segal's category `Γ` to n-uple simplicial spaces that is constant at the
constant n-uple simplicial space on a type. -/
def constGamma (n : ℕ) (S : Type u) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (discreteSSet S))

variable (n : ℕ) (M S : Type u) [Monoid M] [MulAction M S]

/-- A monoid acting on a type acts on every level of the constant `Γ`-object on the type. -/
instance constGamma.instModObj (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj (discreteSSet M) (((constGamma n S).obj m).obj k) :=
  discreteSSet.instModObj M S

/-- The structure maps of the levels of a constant `Γ`-object are equivariant. -/
instance constGamma.instIsModHom_map (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ)
    (g : k ⟶ k') : IsModHom (discreteSSet M) (((constGamma n S).obj m).map g) :=
  inferInstanceAs (IsModHom (discreteSSet M) (𝟙 (discreteSSet S)))

/-- The structure maps of a constant `Γ`-object are equivariant. -/
instance constGamma.instIsModHom_app (m m' : SegalGamma) (f : m ⟶ m')
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsModHom (discreteSSet M) (((constGamma n S).map f).app k) :=
  inferInstanceAs (IsModHom (discreteSSet M) (𝟙 (discreteSSet S)))

end ConstGamma

end HigherCat
