import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters

/-!
# The relation of generators in the signs of triangles

The signs of triangles sort the generators of two tori by the existence of a Whitney disk between
them.

## Main results

* `Published2.Links.FloerAnalysis.joinedSetoid_iff`
-/

open HeegaardFloer

namespace Published2.Links.FloerAnalysis

/-- **Joined generators**: two generators are in one class of `FarFloer.Signs.joinedSetoid` exactly
when there is an official class of Whitney disks from the one to the other. -/
theorem joinedSetoid_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a c : Fin d → Set S}
    (v v' : ↥(torus a ∩ torus c)) :
    FarFloer.Signs.joinedSetoid a c v v' ↔ Nonempty (WhitneyClass (torus a) (torus c) v.1 v'.1) :=
  Iff.rfl

end Published2.Links.FloerAnalysis
