import Canon.Lemmas.GarsideBaxter.DualArtin.Lift
import Canon.Published3.Coxeter.DualArtin

/-!
# The length, the projection and the simple elements of a dual Artin group, twice

The proofs on dual Artin groups have their own length and projection, and their own lift of the
interval. These are the official homomorphisms and the official simple elements.

## Main results

* `Published3.Links.DualArtinMaps.dualDegree_eq`
* `Published3.Links.DualArtinMaps.dualProj_eq`
* `Published3.Links.DualArtinMaps.dualLift_eq`
-/

namespace Published3.Links.DualArtinMaps

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)

/-- The degree of the proofs is the official length. -/
theorem dualDegree_eq : GarsideBaxter.dualDegree cs w = DualArtin.length cs w := rfl

/-- The projection of the proofs is the official projection. -/
theorem dualProj_eq : GarsideBaxter.dualProj cs w = DualArtin.projection cs w := rfl

/-- The lift of an element of the interval is the official simple element over it. -/
theorem dualLift_eq (u : GarsideBaxter.reflectionInterval cs w) :
    GarsideBaxter.dualLift cs w u = DualArtin.simple u := by
  obtain ⟨hl, hn⟩ := (DualArtin.exists_factorization u.2).choose_spec
  have h := GarsideBaxter.dualLift_intervalWordProd (hl.symm ▸ u.2) (hn.trans (by rw [hl]))
  rwa [hl] at h

end Published3.Links.DualArtinMaps
