import Canon.Lemmas.HigherCat.UniversalFibration
import Canon.Lemmas.InfinityCat.NerveAsSmall

/-!
# Chains of spaces in the universal family

A chain of weak equivalences between spaces moves the points of its first space through all of its
spaces.  So the product of the first space with a simplex maps to the universal family.

## Main definitions

* `HigherCat.pointedSpaces`: the pointed spaces as points of the universal family.
* `HigherCat.pointedCell`: the product of the first space of a chain of pointed spaces with a
  simplex, in the universal family.

## Main results

* `HigherCat.pointedCell_toNerve`, `HigherCat.pointedCell_reindex`, `HigherCat.point_pointedCell`:
  this product over the spaces, its part over a part of the chain, and its base points.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

namespace homotopyColimit

variable {J : Type u} [SmallCategory J] (F : J ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows J n)

/-- The cell of a chain lies over this chain. -/
theorem cell_toNerve : cell F σ ≫ toNerve F = snd _ _ ≫ SSet.yonedaEquiv.symm σ :=
  SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => toNerve_cell F σ k z

/-- The cell of a chain, restricted to a part of it. -/
theorem cell_reindex {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    F.obj (σ.obj 0) ◁ SSet.stdSimplex.map θ ≫ cell F σ =
      F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ Δ[m] ≫
        cell F ((nerve J).map θ.op σ) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
  let i := (SSet.stdSimplex.objEquiv z.2).toOrderHom 0
  have h : F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom i)))) =
      F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
        F.map (σ.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le i)))) := by
    rw [← F.map_comp, ← σ.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h k) z.1

/-- The cell of an object. -/
theorem cell_zero (j : J) : cell F (ComposableArrows.mk₀ j) = fst _ _ ≫ ι F j := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine elements_chain_ext _ _ rfl ?_
  exact pushChain_obj_of_eq_zero F _ z.1 (Subsingleton.elim (α := Fin 1) _ _)

end homotopyColimit

/-- The pointed spaces, as points of the universal family. -/
def pointedSpaces : nerve PointedSpace ⟶ universalFamily :=
  InfinityCat.nerveToAsSmall _ ≫ universalPoint

/-- The nerve of the pointed spaces is the universal family. -/
theorem isWeakEquivalence_pointedSpaces : IsWeakEquivalence pointedSpaces :=
  (isWeakEquivalence_of_isIso _).comp isWeakEquivalence_universalPoint

variable {n : ℕ} (c : ComposableArrows PointedSpace n)

/-- The points of the first space of a chain move through the universal family. -/
def pointedCell : SSet.uliftFunctor.{1, 0}.obj (c.obj 0).space ⊗ Δ[n] ⟶ universalFamily :=
  homotopyColimit.cell (AsSmall.down ⋙ KanSpace.toSSet) (c ⋙ PointedSpace.forget ⋙ AsSmall.up)

/-- It lies over the chain of spaces. -/
theorem pointedCell_toNerve : pointedCell c ≫ homotopyColimit.toNerve _ =
    snd _ _ ≫ SSet.yonedaEquiv.symm (c ⋙ PointedSpace.forget ⋙ AsSmall.up : ComposableArrows _ n) :=
  homotopyColimit.cell_toNerve _ _

/-- Its part over a part of the chain starts at a later space. -/
theorem pointedCell_reindex {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    _ ◁ SSet.stdSimplex.map θ ≫ pointedCell c =
      SSet.uliftFunctor.{1, 0}.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).1 ▷ Δ[m] ≫
        pointedCell ((nerve PointedSpace).map θ.op c) :=
  homotopyColimit.cell_reindex _ _ θ

/-- Its base points are the chain of pointed spaces. -/
theorem point_pointedCell :
    lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (ULift.up (c.obj 0).point))
      (𝟙 Δ[n]) ≫ pointedCell c = SSet.yonedaEquiv.symm (pointedSpaces.app (op ⦋n⦌) c) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine homotopyColimit.elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
  let i := (SSet.stdSimplex.objEquiv z).toOrderHom 0
  let f : c.obj 0 ⟶ c.obj i := c.map (homOfLE (Fin.zero_le i))
  refine congrArg ULift.up ((NatTrans.naturality_apply f.1 _ _).trans
    ((congrArg ((c.obj i).space.map _) f.2.1).trans (Eq.trans ?_
      (Functor.map_comp_apply (c.obj i).space _ _ _))))
  exact congrArg (fun a => (c.obj i).space.map a (c.obj i).point)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

end HigherCat

end
