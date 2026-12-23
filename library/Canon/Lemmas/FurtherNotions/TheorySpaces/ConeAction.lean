import Canon.Lemmas.CobordismProgram.SequentialTelescope
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.FurtherNotions.TheorySpaces.FixedPoints
import Mathlib.CategoryTheory.Action.Limits

/-!
# The cone of the universal space of a group

For a simplicial set `K` the end `1` of the cylinder on the product of `K` with the universal space
of a group `G` is projected to `K`. An equivariant map from the resulting simplicial set is a family
of paths of equivariant maps that ends at a family of fixed points. It is contractible when `K` is.

## Main definitions

* `FurtherNotions.TheorySpaces.coneAction G K`: this simplicial set, with its action of `G`.

## Main statements

* `FurtherNotions.TheorySpaces.isWeakEquivalence_toUnit_coneAction`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits HigherCat
open HigherCat.homotopyFixedPoints (universalSpace)

noncomputable section

namespace FurtherNotions.TheorySpaces

variable (G : Type) [Group G] (K : SSet.{0})

/-- The projection from the product with the universal space. -/
def universalProjection : (universalAction G).obj K ⟶ Action.trivial G K where
  hom := fst K (universalSpace (discreteSSet G))
  comm _ := rfl

/-- The cylinder on the product of `K` with the universal space, its end `1` projected to `K`. -/
def coneAction : Action SSet.{0} G :=
  pushout ((universalAction G).map (pathSpace.incl K 1)) (universalProjection G K)

/-- The cylinder in the cone. -/
def coneAction.cylinder : (universalAction G).obj (Δ[1] ⊗ K) ⟶ coneAction G K :=
  pushout.inl _ _

/-- The end of the cone. -/
def coneAction.base : Action.trivial G K ⟶ coneAction G K :=
  pushout.inr _ _

theorem coneAction.isPushout : IsPushout ((universalAction G).map (pathSpace.incl K 1))
    (universalProjection G K) (cylinder G K) (base G K) :=
  .of_hasPushout _ _

variable {K}

/-- The end of a cylinder is an anodyne extension. -/
theorem anodyneExtensions_incl (i : Fin 2) : SSet.anodyneExtensions (pathSpace.incl K i) := by
  have e : pathSpace.incl K i =
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ (β_ K Δ[1]).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [pathSpace.incl]) (by simp [pathSpace.incl])
  rw [e]
  exact SSet.anodyneExtensions.comp_mem _ _ (CobordismProgram.anodyne_lift_id_const K i)
    (SSet.anodyneExtensions.of_isIso _)

/-- **The cone is contractible** when the parameters are. -/
theorem isWeakEquivalence_toUnit_coneAction (hK : IsWeakEquivalence (toUnit K)) :
    IsWeakEquivalence (toUnit (coneAction G K).V) := by
  have h := (coneAction.isPushout G K).map (Action.forget SSet.{0} G)
  have hb : SSet.anodyneExtensions (coneAction.base G K).hom :=
    SSet.anodyneExtensions.of_isPushout h.flip
      ((anodyneExtensions_incl 1).whiskerRight (universalSpace (discreteSSet G)))
  refine (IsWeakEquivalence.of_anodyneExtensions hb).of_comp_left ?_
  rw [toUnit_unique ((coneAction.base G K).hom ≫ toUnit _) (toUnit K)]
  exact hK

end FurtherNotions.TheorySpaces
