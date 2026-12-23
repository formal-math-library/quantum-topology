import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveInitial
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Descent to an initial object

CoCartesian sections over the nerve of a category with an initial object descend to that object:
its inclusion is left anodyne, the category deforming onto it.

## Main results

* `InfinityCat.leftAnodyne_initialObject`, `InfinityCat.MarkedPair.descends_initialObject`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : Type u} [SmallCategory C]

/-- The inclusion of an initial object into the nerve is left anodyne. -/
theorem leftAnodyne_initialObject {x : C} (hx : IsInitial x) :
    leftAnodyne (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C) := by
  have := mono_of_point (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C)
  let α : (Functor.const C).obj x ⟶ 𝟭 C :=
    { app := fun y => hx.to y
      naturality := fun _ _ _ => hx.hom_ext _ _ }
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) (nerveHomotopy α)
    (stdSimplex.isTerminalObj₀.from _) ?_ ?_ ?_
  · rw [ι₀_nerveHomotopy, nerveMap_const]
    exact (comp_const _ _).symm
  · rw [ι₁_nerveHomotopy]
    rfl
  · ext d ⟨o, t⟩
    refine CategoryTheory.Functor.ext (fun a => ?_) fun a b g => ?_
    · have key : ∀ e : Fin 2, x = (transformationFunctor α).obj (e, x) := fun e => by
        fin_cases e <;> rfl
      exact key _
    · exact (hx.ofIso (eqToIso rfl)).hom_ext _ _

/-- **Sections descend to an initial object.** -/
theorem MarkedPair.descends_initialObject {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]
    (hq : IsCoCartesianFibration q) (v : nerve C ⟶ S) {x : C} (hx : IsInitial x) :
    Descends q v (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C) := by
  have := mono_of_point (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C)
  exact descends_of_leftAnodyne hq (leftAnodyne_initialObject hx) _

end InfinityCat
