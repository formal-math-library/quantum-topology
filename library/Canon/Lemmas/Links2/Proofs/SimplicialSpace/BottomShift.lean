/-
The functor that adds a first vertex to simplices.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSlice
import Canon.InfinityCat.BeckChevalleyDescent

/-!
# Adding a first vertex

`HigherCat.shiftUp` adds a first vertex to the objects of the simplex category.  The official
`InfinityCat.AugDelta.bottomShift` is the ordinal sum with `[0]` on the left on the augmented
simplex category.  The first is the restriction of the second to the full subcategory of the
nonempty simplices, and the face that omits the new vertex is the official coface.

## Main results

* `Published2.Links.SimplicialSpace.shiftUpIso`
* `Published2.Links.SimplicialSpace.bottomCoface_shiftUpIso`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial InfinityCat

namespace Published2.Links.SimplicialSpace

/-- The inclusion of the simplex category in the augmented one, in a larger universe. -/
abbrev augInclusion : SimplexCategory ⥤ AugDelta.{u} :=
  AugmentedSimplexCategory.inclusion ⋙ AsSmall.up

/-- The ordinal sum with `[0]` has one more vertex. -/
theorem tensorObjOf_zero (a : SimplexCategory) :
    AugmentedSimplexCategory.tensorObjOf ⦋0⦌ a = HigherCat.shiftUp.obj a :=
  congrArg SimplexCategory.mk (congrArg (· + 1) (Nat.zero_add a.len))

/-- The ordinal sum `[0] ⋆ [n]` is `[n + 1]`. -/
def sumIso (a : SimplexCategory) :
    AugmentedSimplexCategory.tensorObjOf ⦋0⦌ a ≅ HigherCat.shiftUp.obj a :=
  eqToIso (tensorObjOf_zero a)

/-- The isomorphism does not change the number of a vertex. -/
theorem val_sumIso_hom (a : SimplexCategory)
    (i : Fin ((AugmentedSimplexCategory.tensorObjOf ⦋0⦌ a).len + 1)) :
    ((sumIso a).hom.toOrderHom i).val = i.val := by
  have h {b c : SimplexCategory} (h : b = c) (i : Fin (b.len + 1)) :
      ((eqToHom h).toOrderHom i).val = i.val := by
    subst h
    rfl
  exact h (tensorObjOf_zero a) i

/-- The new vertex of the ordinal sum is the first one. -/
theorem inl_sumIso (a : SimplexCategory) :
    AugmentedSimplexCategory.inl' ⦋0⦌ a ≫ (sumIso a).hom = SimplexCategory.const _ _ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  refine (val_sumIso_hom a _).trans ?_
  rw [AugmentedSimplexCategory.inl'_eval]
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) i 0)

/-- The inclusion of the old vertices in the ordinal sum is the face that omits the first one. -/
theorem inr_sumIso (a : SimplexCategory) :
    AugmentedSimplexCategory.inr' ⦋0⦌ a ≫ (sumIso a).hom = SimplexCategory.δ (n := a.len) 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  refine (val_sumIso_hom a _).trans ?_
  rw [AugmentedSimplexCategory.inr'_eval]
  exact Nat.add_comm _ _

open AugmentedSimplexCategory in
/-- Adding a first vertex is the official ordinal sum with `[0]` on the left, restricted to the
simplex category. -/
def shiftUpIso : augInclusion.{u} ⋙ AugDelta.bottomShift ≅ HigherCat.shiftUp ⋙ augInclusion :=
  NatIso.ofComponents (fun a => AsSmall.up.mapIso (inclusion.mapIso (sumIso a)))
    fun {a b} f => by
      refine congrArg (fun g => AsSmall.up.map g) (tensorObj_hom_ext _ _ ?_ ?_)
      · refine (inl_comp_tensorHom_assoc (𝟙 _) (inclusion.map f) _).trans ?_
        refine (Category.id_comp _).trans ?_
        refine (congrArg inclusion.map (inl_sumIso b)).trans ?_
        refine .trans ?_ (Category.assoc _ _ _)
        exact (congrArg (fun g => inclusion.map (g ≫ HigherCat.shiftUp.map f)) (inl_sumIso a)).symm
      · refine (inr_comp_tensorHom_assoc (𝟙 _) (inclusion.map f) _).trans ?_
        refine (congrArg (fun g => inclusion.map (f ≫ g)) (inr_sumIso b)).trans ?_
        refine .trans ?_ (Category.assoc _ _ _)
        exact (congrArg (fun g => inclusion.map (g ≫ HigherCat.shiftUp.map f)) (inr_sumIso a)).symm

/-- The face that omits the new first vertex is the official coface. -/
theorem bottomCoface_shiftUpIso (a : SimplexCategory) :
    AugDelta.bottomCoface (augInclusion.{u}.obj a) ≫ shiftUpIso.hom.app a =
      augInclusion.map (SimplexCategory.δ (n := a.len) 0) :=
  congrArg augInclusion.map (inr_sumIso a)

end Published2.Links.SimplicialSpace
