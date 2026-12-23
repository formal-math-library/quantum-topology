/-
The category with duals of plane tangles is free on one object.
-/
import Canon.Lemmas.PlaneTangle.Universal
import Canon.FurtherTheorems.NormalTangle.Duals

/-!
# Plane tangles form the free monoidal category with duals on one object

## Main definitions

* `FurtherTheorems.plane`: the monoidal category with duals of words of cups and caps.

## Main results

* `FurtherTheorems.isFreeOn_plane`: it is free on the strand that points up.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat PlaneTangle

namespace FurtherTheorems

/-- The monoidal category with duals of plane tangles: words of cups and caps. -/
abbrev plane : CategoryWithDuals.{0, 0} 0 where
  carrier := Obj strandSig
  braidedCategory hk := absurd hk (Nat.lt_irrefl 0)
  isUnitary_braiding hk := absurd hk (Nat.lt_irrefl 0)
  isUnitary_balancing hk := absurd hk (Nat.lt_irrefl 0)
  symmetry hk := absurd hk (Nat.not_lt_zero 1)

/-- The monoidal category with duals of plane tangles is free on the strand that points up. -/
theorem isFreeOn_plane : plane.IsFreeOn (Obj.mk [true] : Obj strandSig) := by
  intro D
  refine ⟨fun X => ?_, fun F G _ _ hF hG e he => ?_⟩
  · have h := isUnitaryPivotal_functor X
    exact ⟨(valuation X).functor, (inferInstance : (valuation X).functor.Monoidal),
      ⟨h.map_dagger, h.isUnitary_ε, h.isUnitary_μ, h.isPivotal,
        fun hk => absurd hk (Nat.lt_irrefl 0)⟩, ρ_ X, IsDaggerMonoidal.isUnitary_rightUnitor X⟩
  · have hF' : IsUnitaryPivotal (D := D) F := ⟨hF.2.2.2.1, hF.1, hF.2.1, hF.2.2.1⟩
    exact hF'.existsUnique_iso ⟨hG.2.2.2.1, hG.1, hG.2.1, hG.2.2.1⟩ e he

end FurtherTheorems
