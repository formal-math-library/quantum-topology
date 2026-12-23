import Canon.Lemmas.Links3.Garside.IntervalCover

/-!
# The interval complex as an orbit space

The interval complex is homeomorphic to the space of orbits of a group on the realisation of a
complex of translated chains.  Under this homeomorphism the official covering map of the interval
complex sends a point to its orbit.

## Main result

* `Published3.Links.IntervalOrbits.isIntervalCoverMap_iff`
-/

open GarsideBaxter GarsideBaxter.Polyhedron

namespace Published3.Links.IntervalOrbits

/-- **The interval complex as an orbit space.**  A map from the universal cover to the interval
complex is the covering map exactly if, after the homeomorphism of the interval complex with the
orbit space, it sends every point to its orbit. -/
theorem isIntervalCoverMap_iff {B W G : Type*} [Group W] [Group G] [DecidableEq G]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W} {φ : W → G} {deg : G → ℤ}
    (hφ : IsGradedMap cs w φ deg)
    (p : (Published3.intervalCover fun u : reflectionInterval cs w => φ u).realization.space →
      IntervalComplex cs w) :
    IsIntervalCoverMap _ p ↔
      ∀ z, orbitHomeomorph hφ (p z) = Quotient.mk'' (IntervalCover.toRealization z) := by
  have h := IntervalCover.isIntervalCoverMap hφ
  refine ⟨fun hp z => ?_, fun hp => ?_⟩
  · rw [IntervalCover.isIntervalCoverMap_unique hp h]
    exact (orbitHomeomorph hφ).apply_symm_apply _
  · have : p = _ := funext fun z => ((orbitHomeomorph hφ).eq_symm_apply).2 (hp z)
    exact this ▸ h

end Published3.Links.IntervalOrbits
