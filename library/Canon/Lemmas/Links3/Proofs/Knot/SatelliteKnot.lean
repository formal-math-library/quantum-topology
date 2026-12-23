/-
Satellite knots and their patterns, with the triple of pattern, companion and satellite.
-/
import Canon.Bridge.Proofs.Knot.Satellite
import Canon.Topology.ThreeManifold.KnotComplement.Classes

/-!
# Patterns and satellites

`Canon.IsSatellitePattern` and `Knot.IsPattern` are the same condition on a subset of the solid
torus. `Canon.IsSatelliteOf P C K` names the pattern `P` and the companion `C` of the satellite `K`,
while `KnotTube.IsSatellite f` is about a knot given by a map of the circle and names neither; a
knot is a satellite exactly when its image is one for some pattern and some companion, and every
`K` of the first notion is the image of such a map.

## Main results

* `Published3.Links.SatelliteKnot.isSatellitePattern_iff_isPattern`
* `Published3.Links.SatelliteKnot.isSatelliteOf_iff`
* `Published3.Links.SatelliteKnot.isSatellite_iff_exists_isSatelliteOf`
* `Published3.Links.SatelliteKnot.exists_isSatelliteOf_iff_exists_isSatellite`
-/

open Set Topology

namespace Published3.Links.SatelliteKnot

/-- The two notions of a pattern in the solid torus agree: a tame knot that lies in no ball of the
solid torus and is not isotopic there to the core. -/
theorem isSatellitePattern_iff_isPattern {P : Set Canon.SolidTorus} :
    Canon.IsSatellitePattern P ↔ Knot.IsPattern P :=
  Knot.isPattern_iff_isSatellitePattern.symm

/-- The triple of pattern, companion and satellite in terms of the notions beneath
`Knot.IsSatellite`: the pattern is a pattern, the companion is a non-trivial knot, and a tube of the
companion that extends beyond its boundary carries the pattern onto the satellite. -/
theorem isSatelliteOf_iff {P : Set Canon.SolidTorus} {C K : Set Canon.SphereThree} :
    Canon.IsSatelliteOf P C K ↔ Knot.IsPattern P ∧ Knot.IsKnotted C ∧
      ∃ e : Canon.SolidTorus → Canon.SphereThree,
        Knot.IsTube C e ∧ Canon.IsTube e ∧ e '' P = K := by
  constructor
  · rintro ⟨hP, hC, τ, hτ, rfl, rfl⟩
    exact ⟨isSatellitePattern_iff_isPattern.1 hP,
      Knot.isKnotted_iff_not_isUnknotInSphere.2 ⟨⟨τ, hτ, rfl⟩, hC⟩,
      τ, Knot.isTube_of_isTube hτ, hτ, rfl⟩
  · rintro ⟨hP, hC, e, he, he', rfl⟩
    exact ⟨isSatellitePattern_iff_isPattern.2 hP, (Knot.isKnotted_iff_not_isUnknotInSphere.1 hC).2,
      e, he', (Knot.tubeCore_eq_image e).trans he.2.1, rfl⟩

/-- A knot `f : S¹ → S³` is a satellite knot exactly when it is a simple closed curve whose image is
the satellite of some companion by some pattern. -/
theorem isSatellite_iff_exists_isSatelliteOf {f : Circle → Canon.SphereThree} :
    KnotTube.IsSatellite f ↔ Continuous f ∧ Function.Injective f ∧
      ∃ (P : Set Canon.SolidTorus) (C : Set Canon.SphereThree),
        Canon.IsSatelliteOf P C (range f) :=
  and_congr_right fun _ => and_congr_right fun _ => Knot.isSatellite_iff_isSatelliteKnot

/-- A subset of the 3-sphere is the satellite of some companion by some pattern exactly when it is
the image of a satellite knot `S¹ → S³`. -/
theorem exists_isSatelliteOf_iff_exists_isSatellite {K : Set Canon.SphereThree} :
    (∃ (P : Set Canon.SolidTorus) (C : Set Canon.SphereThree), Canon.IsSatelliteOf P C K) ↔
      ∃ f : Circle → Canon.SphereThree, KnotTube.IsSatellite f ∧ range f = K := by
  constructor
  · rintro ⟨P, C, h⟩
    obtain ⟨τ, hτ, -, hK⟩ := h.isTubeImageOf
    obtain ⟨σ, hσ, hP⟩ := h.isSatellitePattern.isTameKnot
    have hr : range (τ ∘ σ ∘ Canon.SolidTorus.core) = K := by
      rw [range_comp, ← hK, ← hP, Canon.tubeCore]
    have hcore : Continuous Canon.SolidTorus.core := continuous_id.prodMk continuous_const
    refine ⟨τ ∘ σ ∘ Canon.SolidTorus.core, isSatellite_iff_exists_isSatelliteOf.2
      ⟨hτ.isEmbedding.continuous.comp (hσ.isEmbedding.continuous.comp hcore),
        hτ.isEmbedding.injective.comp (hσ.isEmbedding.injective.comp fun z w hzw =>
          (Prod.ext_iff.1 hzw).1), P, C, hr.symm ▸ h⟩, hr⟩
  · rintro ⟨f, hf, rfl⟩
    exact (isSatellite_iff_exists_isSatelliteOf.1 hf).2.2

end Published3.Links.SatelliteKnot
