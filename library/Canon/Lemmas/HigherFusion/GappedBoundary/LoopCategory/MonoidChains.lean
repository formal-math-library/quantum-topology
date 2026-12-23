/-
The category of endomorphisms of the object of a monoid.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.ChainProjections
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.MonoidEndomorphisms

/-!
# Chains in a monoid as a category with one object

The chains of endomorphisms of the object are the simplices of the nerve, and the elements of the
monoid form the category of endomorphisms, the first factor of a product being composed last.

* `HigherFusion.MonoidEndomorphisms.endComparisons`: the comparisons.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

namespace MonoidEndomorphisms

variable {M : Type u} [Monoid M]

/-- The map from the chains of endomorphisms to the simplices. -/
def chainFst (a : SimplexCategory) :
    endChainSpace (space M) (point M) a ⟶
      discreteSpace.obj (discrete.obj ((simplices M).obj (op a))) :=
  chainsFst (point M) a ≫ (levelIso M a).hom

/-- The simplex of a chain of endomorphisms. -/
def chainSimplex {a : SimplexCategory} (T : hoCat (endChainSpace (space M) (point M) a)) :
    (simplices M).obj (op a) :=
  discreteEl _ ((hoCat.map (chainFst a)).obj T)

/-- The value at an edge of a chain is the element of that edge of its simplex. -/
theorem deg_edge {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (endChainSpace (space M) (point M) a)) :
    ((edgeFunctor (space M) (point M) (realizeEndomorphisms M) f).obj T).as =
      chainElement (chainSimplex T) (f.toOrderHom 0) (f.toOrderHom 1)
        (f.toOrderHom.monotone (Fin.zero_le _)) := by
  have e : chainEdge (Y := space M) (point M) f ≫ arrowFst M =
      chainFst a ≫ discreteSpace.map (discrete.map ((simplices M).map f.op)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (levelIso M ⦋1⦌).hom)
      (chainEdge_comp_fst (point M) f)).trans ((Category.assoc _ _ _).trans
        ((congrArg (chainsFst (point M) a ≫ ·) (levelIso_naturality M f)).trans
          (Category.assoc _ _ _).symm)))
  have h := Functor.congr_obj (congrArg hoCat.map e) T
  rw [hoCat.map_comp, hoCat.map_comp] at h
  unfold edgeFunctor realizeEndomorphisms
  simp only [Functor.comp_obj] at h ⊢
  rw [h]
  rfl

/-- Every simplex is the simplex of a chain. -/
theorem exists_chainSimplex_eq (a : SimplexCategory) (F : (simplices M).obj (op a)) :
    ∃ T, chainSimplex T = F := by
  have h₁ : IsIso (chainsFst (Y := space M) (point M) a) :=
    isIso_hoPullbackFunctor_fst
      (fun j => IsTerminal.isTerminalObj ((evaluation _ SSet.{u}).obj j) _
        (isTerminalPi _ fun _ => isTerminalOfLevels (isTerminalFirst M))) _ _
  have h₂ : IsIso (chainFst (M := M) a) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ inferInstance
  refine ⟨(hoCat.map (inv (chainFst a))).obj
    (hoCat.mk (X := discreteSpace.obj (discrete.obj ((simplices M).obj (op a)))) F), ?_⟩
  rw [chainSimplex, ← Functor.comp_obj (hoCat.map _), ← hoCat.map_comp, IsIso.inv_hom_id,
    hoCat.map_id]
  rfl

/-- The elements of a monoid are the category of endomorphisms of the object of its category with
one object, the first factor of a product being composed last. -/
def endComparisons : EndComparisons (space M) (point M) (Discrete M) where
  realize := realizeEndomorphisms M
  isEquivalence := isEquivalence_realizeEndomorphisms M
  tensorIso := NatIso.ofComponents
    (fun T => Discrete.eqToIso (by
      change _ * _ = _
      simp only [Functor.prod'_obj, deg_edge]
      exact chainElement_comp _ _ _))
    fun _ => Subsingleton.elim _ _
  unitIso := NatIso.ofComponents
    (fun T => Discrete.eqToIso (by
      simp only [Functor.const_obj_obj, deg_edge]
      exact (chainElement_refl _ _).symm))
    fun _ => Subsingleton.elim _ _
  associator_eq _ := Subsingleton.elim _ _
  leftUnitor_eq _ := Subsingleton.elim _ _
  rightUnitor_eq _ := Subsingleton.elim _ _

end MonoidEndomorphisms

end HigherFusion

end
