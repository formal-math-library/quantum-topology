/-
The reduced cube modulo two: the proofs and the official notions.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Standard
import Canon.Published2.ReducedCube

/-!
# The reduced cube modulo two

The proofs use the reduced cube of a link diagram with a marked arc over the field with two
elements.  Its spaces, the exterior degree of a labelling and its maps are the official ones, with
coefficients in this field, for every diagram and every two states.

## Main statements

* `Published2.Links.ReducedCube.stdEquiv`: the spaces.
* `Published2.Links.ReducedCube.exteriorDegree_eq`: the degree.
* `Published2.Links.ReducedCube.stdEquiv_stdMap`: the maps.
-/

open FloerAnalysis

namespace Published2.Links.ReducedCube

variable {E : Diagram.PD} (p : E.Edge)

/-- The space of a state of the reduced cube in the proofs is the official module of the vertex over
the field with two elements. -/
def stdEquiv (s : E.State) : Rigidity.Std p s ≃ₗ[ZMod 2] ReducedCube.VertexModule (ZMod 2) E p s :=
  LinearEquiv.refl (ZMod 2) (Rigidity.Std p s)

/-- A vector has the same coordinates in both spaces. -/
theorem stdEquiv_apply (s : E.State) (f : Rigidity.Std p s)
    (ℓ : {ℓ : E.Circle s → Bool // ℓ (E.circleOf s p) = false}) : stdEquiv p s f ℓ = f ℓ := rfl

/-- The degree of a labelling in the proofs is the official exterior degree. -/
theorem exteriorDegree_eq {s : E.State} (ℓ : E.Circle s → Bool) :
    Rigidity.degree ℓ = ReducedCube.exteriorDegree ℓ := rfl

/-- **The maps of the reduced cube agree.**  The maps of the cube in the proofs are the official
edge maps over the field with two elements, for every two states. -/
theorem stdEquiv_stdMap (s t : E.State) (f : Rigidity.Std p s) :
    stdEquiv p t (Rigidity.stdMap p s t f) =
      ReducedCube.edgeMap (ZMod 2) E p s t (stdEquiv p s f) := by
  unfold Rigidity.stdMap ReducedCube.edgeMap
  simp only [Int.cast_sum]
  rfl

end Published2.Links.ReducedCube
