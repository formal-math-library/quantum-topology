import Canon.FiniteTypeFoundations.JacobiCategory.Strutless
import Canon.Lemmas.FurtherTheory.JacobiStruts.Ideal

/-!
# Series without struts of one internal degree

The space `A^Y(C)` is the image of the `Y`-reduction, and its part of internal degree `i` is the
image of the `Y`-reduction followed by the part of that degree.

## Main results

* `FurtherTheory.JacobiStruts.range_yPart`: the image of the `Y`-reduction.
* `FurtherTheory.JacobiStruts.map_iDegreePart_strutless`: the part of one internal degree.
-/

noncomputable section

namespace FurtherTheory.JacobiStruts

open Jacobi FiniteTypeFoundations FiniteTypeFoundations.JacobiSeries

universe u

variable {k : Type u} [CommRing k] {C : Type}

/-- A series has no strut exactly when the `Y`-reduction leaves it as it is. -/
theorem mem_strutless_iff_yPart {x : JacobiSeries k C} :
    x ∈ strutless k C ↔ yPart k C x = x := by
  rw [strutless, mem_substantial]
  simp only [mem_substantialPart_iff_keep]
  refine ⟨fun h => GradedCompletion.ext fun d => ?_, fun h d => ?_⟩
  · rw [yPart, GradedCompletion.component_mapL, h]
  · conv_rhs => rw [← h, yPart, GradedCompletion.component_mapL]

/-- The `Y`-reduction maps onto the space of series without struts. -/
theorem range_yPart : LinearMap.range (yPart k C) = strutless k C := by
  ext x
  rw [mem_strutless_iff_yPart]
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  exact GradedCompletion.ext fun d => by
    simp only [yPart, GradedCompletion.component_mapL, keep_keep_self]

/-- The part of internal degree `i` of the space of series without struts is its image under the
projection to that degree. -/
theorem map_iDegreePart_strutless (i : ℕ) :
    (strutless k C).map (iDegreePart k C i) = strutlessPart k C i := by
  rw [← range_yPart, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext fun x => GradedCompletion.ext fun d => by
    simp only [LinearMap.comp_apply, yPart, iDegreePart, GradedCompletion.component_mapL]
    exact keep_keep_comm _ _ _)

end FurtherTheory.JacobiStruts

end
