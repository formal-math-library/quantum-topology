/-
The source of a 1-morphism of the underlying n-fold Segal space.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.PairFibre
import Canon.Published2.NFoldSegal.OneMorphism

/-!
# The source of a 1-morphism

The proofs take a 1-morphism of the underlying (n+1)-fold Segal space of an (n+1)-uple simplicial
space `X` and restrict its image in `X` to the vertex `0`.  This is the official source of the
1-morphism that it gives in `X`.  It is also the object of `X` that its official source in the
underlying Segal space gives.  There are 1-morphisms only in this case, with at least one direction.

## Main results

* `Published2.Links.HigherCat.sourceObject_eq_source`: the source in `X`.
* `Published2.Links.HigherCat.sourceObject_eq_objMap`: the source in the underlying Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CobordismProgram Published2.NFoldSegal

noncomputable section

namespace Published2.Links.HigherCat

variable {n : ℕ}

/-- The two indices of the 1-morphisms are equal to `(1, 0, …, 0)`. -/
theorem cellIndexFunctor_one :
    (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) = (consFunctor n).obj (⦋1⦌, zeroIndex n) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [cellIndexFunctor, Functor.pi'_obj, Fin.val_succ]
    rw [if_neg (by omega), if_neg (by omega)]
    split_ifs <;> rfl

/-- The vertex `0` does not depend on the way the index of the 1-morphisms is written. -/
private theorem const_comp_eqToHom {K K' : Fin n → SimplexCategory} (h : K = K') :
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 : zeroIndex n ⟶ K) ≫ eqToHom h =
      fun _ => SimplexCategory.const ⦋0⦌ _ 0 := by
  subst h
  exact Category.comp_id _

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The points of the level of the 1-morphisms that the proofs use, as official 1-morphisms. -/
def toOneMorphism (f : (((X.cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) : (oneMorphisms X) _⦋0⦌ :=
  (X.map (eqToHom (cellIndexFunctor_one (n := n)).symm).op).app (op ⦋0⦌) f

/-- The official source of such a 1-morphism is its restriction to the vertex `0`. -/
private theorem source_toOneMorphism (f : (((X.cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (source X).app (op ⦋0⦌) (toOneMorphism X f) =
      (X.map (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
        zeroIndex (n + 1) ⟶ (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) f := by
  have h := congrArg (fun g => X.map (Quiver.Hom.op g))
    (const_comp_eqToHom (cellIndexFunctor_one (n := n)).symm)
  rw [op_comp, X.map_comp] at h
  exact ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t (op ⦋0⦌)) h) _

variable (f : (((((underlyingSegal (n + 1)).obj X).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)

/-- **The source of a 1-morphism `f` of the underlying Segal space is the official source** of the
1-morphism of `X` that `f` gives. -/
theorem sourceObject_eq_source : sourceObject f = (source X).app (op ⦋0⦌) (toOneMorphism X
    ((((cellsMap 1 ((underlyingSegalCounit (n + 1)).app X)).app (op ⦋1⦌)).app (op ⦋0⦌)).app
      (op ⦋0⦌) f)) :=
  (source_toOneMorphism X _).symm

/-- **The source of a 1-morphism `f` of the underlying Segal space is the object of `X`** that the
official source of `f` gives. -/
theorem sourceObject_eq_objMap : sourceObject f = objMap ((underlyingSegalCounit (n + 1)).app X)
    ((source ((underlyingSegal (n + 1)).obj X)).app (op ⦋0⦌) (toOneMorphism _ f)) := by
  rw [source_toOneMorphism]
  exact (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t (op ⦋0⦌))
    (((underlyingSegalCounit (n + 1)).app X).naturality _)) f).symm

end Published2.Links.HigherCat

end
