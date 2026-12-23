/-
The décalage of a bisimplicial space.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.MarkedDecalage
import Canon.Published2.Decalage.Projection

/-!
# The décalage of a bisimplicial space

The levels of a bisimplicial space after a first vertex, `FusionFieldTheory.MarkedDecalage.shifted`,
are its décalage `Published2.Decalage.dec`, and the face opposite to the first vertex is the
projection of the décalage.

## Main results

* `Published2.Links.Decalage.coneFunctor_eq_shift`
* `Published2.Links.Decalage.shifted_eq_dec`
* `Published2.Links.Decalage.outerFace_eq_proj`
-/

universe u

open CategoryTheory

namespace Published2.Links.Decalage

open Published2.Decalage FusionFieldTheory

/-- Adjoining a first vertex to the finite ordinals is the shift functor. -/
theorem coneFunctor_eq_shift : coneFunctor = shift := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun m n θ => ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  obtain ⟨_ | i, hi⟩ := i <;> rfl

variable (W : SimplicialObject (SimplicialObject SSet.{u}))

/-- The levels of a bisimplicial space after a first vertex are its décalage. -/
theorem shifted_eq_dec : MarkedDecalage.shifted W = (dec _).obj W :=
  congrArg (fun F => F.op ⋙ W) coneFunctor_eq_shift

/-- The face opposite to the first vertex is the projection of the décalage. -/
theorem outerFace_eq_proj :
    MarkedDecalage.outerFace W = eqToHom (shifted_eq_dec W) ≫ (proj _).app W := by
  refine NatTrans.ext (funext fun n => ?_)
  rw [NatTrans.comp_app, eqToHom_app]
  exact (Category.id_comp (((proj _).app W).app n)).symm

end Published2.Links.Decalage
