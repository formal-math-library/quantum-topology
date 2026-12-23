import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces

/-!
# Directions of injectively fibrant spaces

The directions of an injectively fibrant multisimplicial space are injectively fibrant.  So
restriction along monomorphisms of discrete simplicial spaces is a Kan fibration of maps into them.

## Main results

* `FurtherTheorems.TangleHypothesis.isInjectivelyFibrant_direction`
* `FurtherTheorems.TangleHypothesis.isDiscretelyFibrant_direction`
-/

open CategoryTheory Simplicial Opposite

namespace FurtherTheorems.TangleHypothesis

open Canon Canon.MultiSimplicialSpace

variable {n : ℕ} {U : MultiSimplicialSpace.{0} n}

/-- A direction of an injectively fibrant space is injectively fibrant. -/
theorem isInjectivelyFibrant_direction (hU : IsInjectivelyFibrant U) (i : Fin n)
    (k : MultiSimplex n) : IsInjectivelyFibrant (U.direction i k) := by
  let a {l : (MultiSimplex n)ᵒᵖ} (x : l.unop ⟶ (directionFunctor i k).obj ⦋0⦌) :
      l.unop ⟶ (directionFunctor i k).obj (l.unop i) := fun j =>
    if h : j = i then eqToHom (by subst h; rw [directionFunctor_obj_self])
    else x j ≫ eqToHom (by rw [directionFunctor_obj_of_ne h, directionFunctor_obj_of_ne h])
  refine isInjectivelyFibrant_comp (T := (directionFunctor i k).op) (R := (Pi.eval _ i).op)
    (yoneda.obj ((directionFunctor i k).obj ⦋0⦌)) (fun x => (a x).op) (fun f x => ?_)
    { app := fun b => (eqToHom (directionFunctor_obj_self b.unop)).op
      naturality := fun b b' f => ?_ }
    (fun b => (directionFunctor i k).map (SimplexCategory.isTerminalZero.from b.unop)) (fun f => ?_)
    (fun b => ?_) hU
  · refine congrArg Quiver.Hom.op (funext fun j => ?_)
    change a (f.unop ≫ x) j ≫ (directionFunctor i k).map (f.unop i) j = f.unop j ≫ a x j
    by_cases h : j = i
    · subst h
      simp only [a, dif_pos, directionFunctor_map_self, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · simp only [a, dif_neg h, directionFunctor_map_of_ne h, eqToHom_trans]
      change ((f.unop j ≫ x j) ≫ _) ≫ _ = _
      simp only [Category.assoc, eqToHom_trans]
  · refine congrArg Quiver.Hom.op ?_
    change eqToHom (directionFunctor_obj_self b'.unop) ≫ f.unop =
      (directionFunctor i k).map f.unop i ≫ eqToHom (directionFunctor_obj_self b.unop)
    rw [directionFunctor_map_self]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · refine ((directionFunctor i k).map_comp _ _).symm.trans (congrArg _ ?_)
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  · refine congrArg Quiver.Hom.op (funext fun j => ?_)
    change a ((directionFunctor i k).map (SimplexCategory.isTerminalZero.from b.unop)) j ≫
      (directionFunctor i k).map (eqToHom (directionFunctor_obj_self b.unop)) j =
        𝟙 ((directionFunctor i k).obj b.unop j)
    by_cases h : j = i
    · subst h
      simp only [a, dif_pos, directionFunctor_map_self, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    · simp only [a, dif_neg h, directionFunctor_map_of_ne h, eqToHom_trans, eqToHom_refl]

/-- Restriction along a monomorphism of discrete simplicial spaces is a Kan fibration of maps into a
direction of an injectively fibrant space. -/
theorem isDiscretelyFibrant_direction (hU : IsInjectivelyFibrant U) (i : Fin n)
    (k : MultiSimplex n) : (U.direction i k).IsDiscretelyFibrant := fun _ _ c _ =>
  have (a : SimplexCategoryᵒᵖ) : Mono ((Functor.const SimplexCategoryᵒᵖ).map (c.app a)) :=
    have (b : SimplexCategoryᵒᵖ) : Mono (((Functor.const SimplexCategoryᵒᵖ).map (c.app a)).app b) :=
      inferInstanceAs (Mono (c.app a))
    NatTrans.mono_of_mono_app _
  have : Mono (Functor.whiskerRight c (Functor.const SimplexCategoryᵒᵖ)) :=
    NatTrans.mono_of_mono_app _
  fibration_precomp_of_mono _ (isInjectivelyFibrant_direction hU i k)

end FurtherTheorems.TangleHypothesis
