/-
The odd steps of Y-equivalence to the 3-sphere, from those of homology cylinders over the disc.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.CapTransfer
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Capping
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Chain
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Proofs.TreeSurgery
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere

/-!
# From homology cylinders over the disc to homology spheres

The punctured manifold reads `Y_k`-equivalence to the 3-sphere in the Y-filtration of the homology
cylinders over the disc.  So an inclusion of two terms of that filtration gives one for closed
3-manifolds.

## Main results

* `FurtherTheorems.HomologySphereFiltration.ydEquivalent_sphere_of_yTerm_subset`.
* `FurtherTheorems.HomologySphereFiltration.step_of_yTerm_subset`: the same with the set of classes.
-/

open Set Topology Manifold Manifold3 Metric
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations

/-- **From homology cylinders to closed manifolds**: if the term `k` of the Y-filtration of the
homology cylinders over the disc lies in the term `l`, a connected closed 3-manifold which is
`Y_k`-equivalent to the sphere is `Y_l`-equivalent to it. -/
theorem ydEquivalent_sphere_of_yTerm_subset {k l : ℕ}
    (hkl : CylinderLie.yTerm 0 k ⊆ CylinderLie.yTerm 0 l) {M : OrientedManifold.{0} (𝓡 3)}
    [hM : CompactSpace M.carrier] [ConnectedSpace M.carrier]
    (h : YdEquivalent k M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩) :
    YdEquivalent l M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩ := by
  obtain ⟨i, hi, -⟩ := exists_isReversedBall M.orientation isOpen_univ univ_nonempty
  obtain ⟨j, hj, -⟩ := exists_isReversedBall (sphereOrientation 3) isOpen_univ univ_nonempty
  obtain ⟨hc, hk⟩ := exists_mem_yTerm h hi
  have h1 : YkEquivalent l (Quot.mk _ hi.puncture) (Quot.mk _ hj.puncture) := by
    rw [← Quot.sound (equivalent_cube_puncture_sphere hj),
      ← Quot.sound identity_zero_equivalent_cube]
    exact hkl hk
  exact ydEquivalent_of_yEquivalent (FiniteTypeHomologySphere.yEquivalent_of_ykEquivalent
    hi.isCappedBy_puncture hj.isCappedBy_puncture h1)

/-- The same for integral homology spheres, with the set of classes: it has one element. -/
theorem step_of_yTerm_subset {k l : ℕ} (hkl : CylinderLie.yTerm 0 k ⊆ CylinderLie.yTerm 0 l) :
    (∀ M : OrientedManifold.{0} (𝓡 3), IsIntegralHomologySphere (𝓡 3) M.carrier →
      YdEquivalent k M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩ →
      YdEquivalent l M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩) ∧
    Nat.card (Quot fun M N : {M : OrientedManifold.{0} (𝓡 3) //
      IsIntegralHomologySphere (𝓡 3) M.carrier ∧ YdEquivalent k M
        ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩} =>
      YdEquivalent l M.1 N.1) = 1 := by
  have key : ∀ M : OrientedManifold.{0} (𝓡 3), IsIntegralHomologySphere (𝓡 3) M.carrier →
      YdEquivalent k M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩ →
      YdEquivalent l M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩ :=
    fun M hM h => by
      obtain ⟨-, -, _, -, _, -⟩ := hM
      exact ydEquivalent_sphere_of_yTerm_subset hkl h
  refine ⟨key, Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quot.mk _ ⟨_, ?_, .refl _⟩⟩⟩⟩
  · rintro ⟨M⟩ ⟨N⟩
    exact Quot.sound (.trans _ _ _ (key M.1 M.2.1 M.2.2) (.symm _ _ (key N.1 N.2.1 N.2.2)))
  · have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

end FurtherTheorems.HomologySphereFiltration

end
