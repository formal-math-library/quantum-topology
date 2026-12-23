/-
The four rigid holomorphic disks between two great circles of the sphere, in the symmetric product.
-/
import Canon.Lemmas.Links2.LinkFloer.SphereTurns

/-!
# Rigid disks between two great circles

Each of the four bigons of two great circles is a holomorphic disk of Maslov index one, and up to
translation the only one in its class.

## Main result

* `Published2.LinkFloer.Sphere.exists_rigid_bigon`
-/

open Set FloerAnalysis OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open FloerAnalysis.SpherePair
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

namespace Published2.LinkFloer.Sphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- The class of a bigon has index one only, multiplicity one in the bigon and zero in the other
three, and one holomorphic disk. -/
theorem exists_rigid_bigon {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = unitCircle) (i : Fin 4) {p q : Fin 1 → OnePoint ℂ} (hp : p = pt (corner i))
    (hq : q = pt (-corner i)) :
    ∃ φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p)
        (SymmetricProductSpace.mk q),
      (∀ μ, IsMaslovIndex A B φ μ ↔ μ = 1) ∧
        (∀ j n, IsClassMultiplicity A B (regionMark j) φ n ↔ n = if j = i then 1 else 0) ∧
        ∃ O, unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ)
          (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1)) (torus A) (torus B) _ _ φ =
            {O} := by
  subst hA hB hp hq
  refine ⟨MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _
    (bigonClass i (isWhitneyDisk_bigon i)), fun μ => ?_, fun j n => ?_, ncard_eq_one.1 ?_⟩
  · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ μ).trans
      (hasClassMaslovIndex_bigonClass_iff _ μ)
  · exact (ComplexTransport.hasClassMultiplicity_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _ n).trans
      (hasClassMultiplicity_bigonClass_iff _ (im_regionPoint_ne_zero j)
        (norm_regionPoint_ne_one j) (sameRegion_regionPoint_iff.2 rfl) n)
  · refine (ComplexTransport.ncard_unparametrizedModuli_classEquiv
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _
      (ModuliTransport.intertwines_smul_I _) _ _ _).trans ?_
    exact (congrArg Set.ncard (unparametrizedModuli_bigon (isWhitneyDisk_bigon i))).trans
      (Set.ncard_singleton _)

end Published2.LinkFloer.Sphere
