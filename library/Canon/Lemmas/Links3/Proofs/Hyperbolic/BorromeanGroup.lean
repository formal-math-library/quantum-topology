import Canon.Lemmas.Hyperbolic.Borromean.Group
import Canon.Published3.Hyperbolic.BorromeanGroup

/-!
# The group of the Borromean rings

`Hyperbolic.Borromean.group` and the official `Published3.Hyperbolic.borromeanGroup` are the same
group of isometries of hyperbolic 3-space.  The first takes the signs of the colours along with the
products of reflections, the second takes the words in the six reflections whose signs are trivial.
The three great spheres of the official planes are the colours in the opposite order.

## Main results

* `Published3.Links.BorromeanGroup.refl_face`: the reflections are the same.
* `Published3.Links.BorromeanGroup.group_eq`: the groups are equal.
-/

namespace Published3.Links.BorromeanGroup

open _root_.Hyperbolic.Borromean
open Published3.Hyperbolic (OrientedPlane borromeanFace borromeanGroup)

/-- The number of each official face. -/
def face : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun i := ![![0, 1], ![2, 5], ![3, 4]] i.1 i.2
  invFun f := ![(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (1, 1)] f
  left_inv := by decide
  right_inv := by decide

/-- The reflections in the official planes are the reflections of the library. -/
theorem refl_face (i : Fin 3 × Fin 2) : refl (face i) = (borromeanFace i).reflection := by
  refine congrArg (_root_.Hyperbolic.moebius · * _root_.Hyperbolic.reflection) (Subtype.ext ?_)
  ext j l
  refine (GaussianInt.toComplex_def (reflMatrix (face i) j l)).trans ?_
  obtain ⟨c, a⟩ := i
  fin_cases c <;> fin_cases a <;> fin_cases j <;> fin_cases l <;>
    simp [OrientedPlane.reflectionMatrix, borromeanFace, face, reflMatrix, Complex.ext_iff]

/-- The two groups are equal. -/
theorem group_eq : group = borromeanGroup := by
  let r := FreeGroup.lift fun i => (borromeanFace i).reflection
  let s := FreeGroup.lift fun i : Fin 3 × Fin 2 => (Pi.mulSingle i.1 (-1) : Fin 3 → ℤˣ)
  let e : (Fin 3 → ℤˣ) ≃* (Fin 3 → ℤˣ) := MulEquiv.arrowCongr Fin.revPerm (MulEquiv.refl _)
  have he (i : Fin 3 × Fin 2) : e (Pi.mulSingle i.1 (-1)) = sign (colour (face i)) := by
    revert i
    decide
  have h : labelled = (r.prod (e.toMonoidHom.comp s)).range := by
    rw [labelled, ← face.surjective.range_comp, ← FreeGroup.range_lift_eq_closure]
    exact congrArg _ (FreeGroup.ext_hom _ _ fun i => by simp [r, s, he, refl_face])
  ext g
  change (g, 1) ∈ labelled ↔ ∃ w, s w = 1 ∧ r w = g
  simp [h, and_comm]

end Published3.Links.BorromeanGroup
