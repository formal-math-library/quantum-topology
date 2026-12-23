import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosureRetract
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Operators
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Section
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.LocalObjects

/-!
# The diagram of a closed braid over its toric variety

The space of the diagram of a closed braid is a fibrewise retract over the space of the closed
braid. So inverse images of sheaves commute with sections supported in closed subsets.
-/

universe v v'

open CategoryTheory WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Inverse images along a fibrewise retract commute with sections supported in closed subsets. -/
theorem IsFibrewiseRetract.preservesLocal {R : Type} [Ring R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X]
    [∀ X : TopCat.{0}, HasDerivedCategory.{v} (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory.{v'} (ModuleCat.{0} R)] {h : C(Y, X)} (hh : IsFibrewiseRetract h) :
    PreservesLocal R (TopCat.ofHom h) := by
  obtain ⟨N, _, _, A, r, i, hA, hr, h₁, h₂⟩ := hh
  exact preservesLocal_of_retract (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom h) ⟨A, hA⟩ i
    ⟨_, hr.domRestrict⟩ (fun y ↦ (h₂ y).1) (fun y ↦ (h₂ y).2) fun a ↦ h₁ a.1 a.2

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The space of the diagram is a fibrewise retract over that of the closed braid. -/
theorem isFibrewiseRetract_toClosedBraid :
    IsFibrewiseRetract (toClosedBraid : C(DiagramSpace w, ClosedBraid w)) := by
  refine .of_quotient (p := ClosedBraid.mk) (q := DiagramSpace.mk) ClosedBraid.isOpenQuotientMap_mk
    DiagramSpace.isOpenQuotientMap_mk.isQuotientMap toClosedBraid
    (r := fun p ↦ DiagramSpace.mk (pointOf p.1 p.2))
    (i := ⟨fun x ↦ operators (DiagramPoint.normalise x),
      continuous_operators.comp DiagramPoint.continuous_normalise⟩) isOpen_regular
    (DiagramSpace.mk.continuous.comp_continuousOn continuousOn_pointOf) ?_ ?_ ?_ ?_
  · intro x y h
    obtain ⟨t, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    obtain ⟨s, hs⟩ := DiagramPoint.normalise_smul t y
    exact (congrArg operators hs).trans (operators_smul s _)
  · intro x y T h hx
    obtain ⟨t, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    refine ⟨fun a q hy ↦ hx a q ?_, (congrArg DiagramSpace.mk (pointOf_smul t y T)).trans
      (DiagramSpace.mk_smul _ _)⟩
    change T.1 a q (level (t • y.1) a q) = 0
    rw [level_smul, map_smul, hy, smul_zero]
  · intro p _
    exact (DiagramSpace.toClosedBraid_mk (funext fun a ↦
      Matrix.SpecialLinearGroup.coeToGL_det _)).trans (congrArg ClosedBraid.mk (lower_pointOf _ _))
  · intro y
    refine ⟨DiagramPoint.normalForm y, rfl, fun a q h ↦ ?_,
      (congrArg DiagramSpace.mk (pointOf_operators (congrFun (DiagramPoint.det_normalise y)))).trans
        (DiagramSpace.mk_smul _ _)⟩
    exact ((DiagramPoint.normalise y).2 a q).2
      ((carry_apply (level_ne_zero (DiagramPoint.normalForm y).1 a q) _).symm.trans h)

/-- The space of the diagram is a Hausdorff space. -/
instance : T2Space (DiagramSpace w) := (isFibrewiseRetract_toClosedBraid w).t2Space

end FurtherNotions.WebsterWilliamson
