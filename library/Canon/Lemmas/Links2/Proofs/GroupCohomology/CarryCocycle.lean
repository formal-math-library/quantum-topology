import Canon.Published3.GroupCohomology.CyclicThreeCocycle

/-!
# The carry cocycle of a finite cyclic group

For an element `ζ` with `ζ ^ n = 1` the function `groupCohomology.carryCocycle₃` is the standard
3-cocycle `Published3.cyclicThreeCocycle` of the cyclic group `ℤ/n`.
-/

namespace Published2.Links.GroupCohomology

/-- The carry cocycle of an element of a commutative group whose `n`-th power is `1` is the standard
3-cocycle of `ℤ/n` that belongs to this element. -/
theorem carryCocycle₃_eq_cyclicThreeCocycle (n : ℕ) [NeZero n] {M : Type*} [CommGroup M] (ζ : M)
    (h : ζ ^ n = 1) :
    groupCohomology.carryCocycle₃ n ζ = (Published3.cyclicThreeCocycle n ζ h).1 :=
  rfl

end Published2.Links.GroupCohomology
