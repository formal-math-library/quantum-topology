import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Published3.Coxeter.EulerForm

/-!
# The orbits of the projective roots under a Coxeter element

The proofs about affine Coxeter groups use the translates of the projective roots by the powers of
the Coxeter element.  The translates are those of the official projective roots.
-/

namespace Published3.Links.OrbitRoots

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (l : List B) (s : B)

/-- The translates are those of the official projective roots. -/
theorem orbitRoot_eq (m : ℤ) : GarsideBaxter.orbitRoot M l m s =
    M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) (Coxeter.projectiveRoot M l s) :=
  rfl

/-- The translates by the power zero are the official projective roots. -/
theorem orbitRoot_zero : GarsideBaxter.orbitRoot M l 0 s = Coxeter.projectiveRoot M l s := by
  rw [orbitRoot_eq, zpow_zero, map_one, Module.End.one_apply]

end Published3.Links.OrbitRoots
