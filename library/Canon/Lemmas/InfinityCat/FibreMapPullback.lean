import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Fibres of a map over a base

For a map `F` over a base the fibre of its source over a vertex is the pullback along `F` of the
fibre of its target.

## Main results

* `InfinityCat.isPullback_fibreMap_ι`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

/-- The fibres of a map over a base are pulled back from the map. -/
theorem isPullback_fibreMap_ι {X Y S : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S} (F : X ⟶ Y)
    (hF : F ≫ p' = p) (x : S _⦋0⦌) :
    IsPullback (fibre p x).ι (fibreMap F hF x) F (fibre p' x).ι := by
  refine IsPullback.mk' (Subcomplex.lift_ι _ _).symm (fun C a b h₁ _ => (cancel_mono _).1 h₁)
    fun C a b w => ?_
  have hr : a ≫ p = SSet.const x := by
    rw [← hF, ← Category.assoc, w, Category.assoc, fibre_ι_comp, comp_const]
  refine ⟨Subcomplex.lift a (range_le_fibre p x _ hr), Subcomplex.lift_ι _ _, ?_⟩
  rw [← cancel_mono (fibre p' x).ι, ← w, Category.assoc, fibreMap, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc]

end InfinityCat
