import Canon.Bridge.Proofs.Knot.Satellite

/-!
# Satellite knots

`Canon.IsSatelliteKnot` asks for a tube about the companion that extends to an open embedding of
`S¹ × ℂ`, the official `Knot.IsSatellite` for any embedded solid torus. The two notions, and those
of a pattern and of a non-trivial companion that they use, agree for all subsets.

## Main results

* `Published2.Links.Satellite.isSatelliteKnot_iff`
* `Published2.Links.Satellite.isSatellitePattern_iff`
* `Published2.Links.Satellite.isTameKnot_and_not_isUnknotInSphere_iff`
-/

namespace Published2.Links.Satellite

/-- A subset of the `3`-sphere is a satellite knot in the sense of `Canon.IsSatelliteKnot` exactly
when it is one in the official sense `Knot.IsSatellite`. -/
theorem isSatelliteKnot_iff {K : Set Canon.SphereThree} :
    Canon.IsSatelliteKnot K ↔ Knot.IsSatellite K :=
  Knot.isSatellite_iff_isSatelliteKnot.symm

/-- A subset of the solid torus is a satellite pattern in the sense of `Canon.IsSatellitePattern`
exactly when it is an official pattern. -/
theorem isSatellitePattern_iff {P : Set Canon.SolidTorus} :
    Canon.IsSatellitePattern P ↔ Knot.IsPattern P :=
  Knot.isPattern_iff_isSatellitePattern.symm

/-- A subset of the `3`-sphere is a companion of the proof, a tame knot that is no unknot, exactly
when it is an official non-trivial knot. -/
theorem isTameKnot_and_not_isUnknotInSphere_iff {C : Set Canon.SphereThree} :
    Canon.IsTameKnot C ∧ ¬ Canon.IsUnknotInSphere C ↔ Knot.IsKnotted C :=
  Knot.isKnotted_iff_not_isUnknotInSphere.symm

end Published2.Links.Satellite
