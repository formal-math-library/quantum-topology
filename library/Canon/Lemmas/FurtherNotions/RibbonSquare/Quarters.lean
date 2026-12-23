/-
Tensor products of coloured ribbon diagrams over the square with the factors in opposite quarters.
-/
import Canon.Lemmas.FurtherNotions.RibbonSquare.Placements

/-!
# Two objects in opposite quarters of the square

In the tensor product of coloured ribbon diagrams over the square each factor is shrunk in the
coordinate `y` alone.  If both coordinates are shrunk, the two factors stand in opposite quarters of
the square.  The two placements give isomorphic objects.

## Main definitions

* `Supplements.RibbonSquare.quartersIso`: the isomorphism of the tensor product of two objects with
  the object that has them in opposite quarters.
-/

open CategoryTheory RibbonGraphB FurtherNotions.RibbonSquare

universe w v u

noncomputable section

namespace Supplements.RibbonSquare

open Block in
/-- Two opposite quarters of the square form a block configuration. -/
theorem isConfig_quarters :
    IsConfig ![rect 0 (1 / 2) 0 (1 / 2), rect (1 / 2) (1 / 2) (1 / 2) (1 / 2)] := by
  refine isConfig_of_isRect (fun j => ?_) fun i j hij => ?_
  · fin_cases j <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨2, by norm_num [Separated, XBelow, rect]⟩
    · exact ⟨3, by norm_num [Separated, XBelow, rect]⟩

open Block in
/-- The halves `y < 1 / 2` and `y > 1 / 2` of the square shrink to two opposite quarters. -/
theorem exists_isPath_quarters : ∃ P : ℝ → Fin 2 → Block, IsPath P ∧ P 0 = ![lHalf, rHalf] ∧
    P 1 = ![rect 0 (1 / 2) 0 (1 / 2), rect (1 / 2) (1 / 2) (1 / 2) (1 / 2)] := by
  let q : Fin 2 → Block := ![rect 0 (1 / 2) 0 (1 / 2), rect (1 / 2) (1 / 2) (1 / 2) (1 / 2)]
  refine ⟨fun t j => slide (![lHalf, rHalf] j) (q j) t, isPath_slide fun u hu =>
    isConfig_segment (fun j => ?_) (fun j => ?_) (fun i j hij => ?_) hu, ?_, ?_⟩
  · fin_cases j <;> norm_num [IsRect, lHalf, rHalf, rect]
  · fin_cases j <;> norm_num [q, IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨0, by norm_num [Separated, YBelow, lHalf, rHalf, rect, q]⟩
    · exact ⟨1, by norm_num [Separated, YBelow, lHalf, rHalf, rect, q]⟩
  · exact funext fun j => slide_of_le (by norm_num)
  · exact funext fun j => slide_of_ge (by norm_num)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The tensor product of two objects is isomorphic to the object with the first in the quarter
`x, y < 1 / 2` of the square and the second in the quarter `x, y > 1 / 2`. -/
def quartersIso (k : Type w) [CommRing k] (A B : Boundary C) :
    @Iso (RibbonCat k C) _ (Boundary.tensor A B) (placed isConfig_quarters A B) :=
  placedIso k exists_isPath_quarters.choose_spec.1 exists_isPath_quarters.choose_spec.2.1
    isConfig_quarters exists_isPath_quarters.choose_spec.2.2 A B

end Supplements.RibbonSquare

end
