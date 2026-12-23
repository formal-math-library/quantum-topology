import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Published3.CombinatorialMap.Tetrahedron

/-!
# The darts of a tetrahedron in the proofs and officially

The proofs number the heads of the darts at a corner of a tetrahedron by `0`, `1`, `2` and turn them
clockwise around the corner, seen from outside.  The official rotation is anticlockwise, so that the
one of the proofs is its inverse.

## Main definitions and results

* `dartEquiv`: the darts.
* `rotFun_eq`, `rot_eq`: the rotations.
-/

namespace Published3.Links.Tetrahedron

open NormalSurfaces.Knottedness Published3.CombinatorialMap

/-- The darts of the proofs as the darts of the complete graph on the four corners. -/
def dartEquiv : Simplicial.EdgeDart ≃ (⊤ : SimpleGraph (Fin 4)).Dart where
  toFun x := ⟨(x.1, Simplicial.far x), (Simplicial.ends_ne x).1⟩
  invFun d := (d.fst, TruncatedTetrahedron.otherIndex d.fst d.snd)
  left_inv := by decide
  right_inv := by decide

/-- **The rotation** on a dart. -/
theorem rotFun_eq : ∀ x, dartEquiv (Simplicial.rotFun x) = tetrahedron.rot⁻¹ (dartEquiv x) := by
  decide

/-- **The rotation** as a permutation of the darts. -/
theorem rot_eq : dartEquiv.permCongr Simplicial.rot = tetrahedron.rot⁻¹ :=
  Equiv.ext fun d => (rotFun_eq (dartEquiv.symm d)).trans
    (congrArg _ (dartEquiv.apply_symm_apply d))

end Published3.Links.Tetrahedron
