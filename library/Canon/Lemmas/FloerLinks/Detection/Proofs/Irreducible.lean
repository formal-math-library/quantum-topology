/-
Smooth spheres in the complement of a link of the sphere that is not split bound balls.
-/
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageImage

/-!
# Non-split links of the sphere

In the complement of a link of the 3-sphere that is isotopic to no split link of three-space
smooth spheres bound smooth balls: the link is a rotated link of three-space, for which this is
`Knot.Link.spheresBoundBalls_complement`.

## Main results

* `FloerLinks.Detection.spheresBoundBalls_complement_of_not_split`
-/

open Set Metric
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- In the complement of a link of the sphere isotopic to no split link smooth spheres bound
smooth balls. -/
theorem spheresBoundBalls_complement_of_not_split (hn : 0 < n)
    (h : ¬ ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) :
    Canon.Chartwise.SpheresBoundBalls
      (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, A, hA, hiso⟩ := L.exists_rotate_eq_toSphere
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top }
  have hk : ∀ i t, k.toSphere i t = Φ (L i t) := fun i t => by
    rw [← hA]
    rfl
  have hset : (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Φ.symm '' (k.toSphere.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    ext x
    have hx : x ∈ L.complement ↔ Φ x ∈ k.toSphere.complement := by
      rw [L.mem_complement, k.toSphere.mem_complement]
      refine forall₂_congr fun i t => ?_
      rw [hk i t]
      exact (Φ.injective.ne_iff).symm
    exact ⟨fun h => ⟨Φ x, hx.1 h, Φ.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ => hx.2 (by
      rwa [← hyx, Φ.apply_symm_apply])⟩
  rw [hset]
  exact (k.spheresBoundBalls_complement hn fun hs => h ⟨k, hA ▸ hiso, hs⟩).image Φ.symm

end FloerLinks.Detection
