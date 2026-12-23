/-
Elements of the set of integral homology 3-spheres: underlying spaces, and the Poincaré sphere.
-/
import Canon.HomologySphere.HomeoClass
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.SphereQuotientOrientation

/-!
# Lemmas on the set of integral homology spheres

* `HomologySphere.HomeoClass.nonempty_homeomorph_of_mk_eq`: two integral homology spheres which
  give the same element of the set `𝓜` are homeomorphic.
* `HomologySphere.isIntegralHomologySphere_poincare`: the Poincaré homology sphere is an
  integral homology sphere.
* `HomologySphere.HomeoClass.mk_poincare_ne_mk_unitSphere`: with any orientations, the Poincaré
  homology sphere and the 3-sphere give two elements of `𝓜`.
-/

open scoped Manifold ContDiff

namespace HomologySphere

open Manifold3

/-- Two integral homology spheres which give the same element of the set `𝓜` are
homeomorphic. -/
theorem HomeoClass.nonempty_homeomorph_of_mk_eq {M N : BordismB.ClosedOrientedManifold 3}
    {h : IsIntegralHomologySphere (𝓡 3) M.carrier}
    {h' : IsIntegralHomologySphere (𝓡 3) N.carrier}
    (e : HomeoClass.mk M h = HomeoClass.mk N h') : Nonempty (M.carrier ≃ₜ N.carrier) := by
  have key : ∀ a b : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier},
      Relation.EqvGen (fun M N : {M : BordismB.ClosedOrientedManifold 3 //
        IsIntegralHomologySphere (𝓡 3) M.carrier} =>
          ∃ f : M.1.carrier ≃ₜ N.1.carrier,
            M.1.orientation.HomeomorphPreserves N.1.orientation f) a b →
        Nonempty (a.1.carrier ≃ₜ b.1.carrier) := by
    intro a b hab
    induction hab with
    | rel a b hr => exact ⟨hr.choose⟩
    | refl a => exact ⟨Homeomorph.refl _⟩
    | symm a b _ ih => exact ih.map Homeomorph.symm
    | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩
  exact key ⟨M, h⟩ ⟨N, h'⟩ (Quot.eqvGen_exact e)

/-- The Poincaré homology sphere, the orbit space of the unit quaternions under the binary
icosahedral group, is an integral homology sphere: its fundamental group is perfect. -/
theorem isIntegralHomologySphere_poincare : IsIntegralHomologySphere (𝓡 3) PoincareSphere :=
  ⟨by simp, inferInstance, inferInstance, PoincareSphere.boundarylessManifold, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (PoincareSphere.mk 1)).mpr
      inferInstance⟩

/-- The Poincaré homology sphere has an orientation. -/
theorem nonempty_orientation_poincare :
    Nonempty (Manifold.Orientation (𝓡 3) PoincareSphere) :=
  SphereQuotient.isOrientable Quaternion.binaryIcosahedral

/-- With any orientations, the Poincaré homology sphere and the 3-sphere give two elements of
the set `𝓜`: they are not homeomorphic. -/
theorem HomeoClass.mk_poincare_ne_mk_unitSphere
    (o : Manifold.Orientation (𝓡 3) PoincareSphere)
    (o' : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    HomeoClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincare ≠
      HomeoClass.mk
        { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o' }
        isIntegralHomologySphere_unitSphere :=
  fun e => PoincareSphere.not_nonempty_homeomorph_sphere
    (HomeoClass.nonempty_homeomorph_of_mk_eq e)

end HomologySphere
