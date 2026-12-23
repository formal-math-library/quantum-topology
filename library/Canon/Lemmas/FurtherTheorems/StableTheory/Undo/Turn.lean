/-
Two joins of the four-sphere turned into one another near a point.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Join
import Canon.Manifold.Orientation.Sphere

/-!
# Turning one join into another

The four-sphere is the join of two points and a three-sphere, and also that of a two-sphere and a
circle.  Near a point the two kinds of coordinates correspond under a diffeomorphism.

## Main results

* `FurtherTheorems.StableTheory.exists_turn`: the diffeomorphism.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- Euclidean space. -/
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The unit sphere. -/
private abbrev S (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The dimension of Euclidean space. -/
private instance (k : ℕ) : Fact (Module.finrank ℝ (E (k + 1)) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Two joins are turned into one another** near a point. -/
theorem exists_turn (L : (E 1 × E 4) ≃L[ℝ] E 5) (v : S 3) (b : S 1) :
    ∃ (L₁ : (E 3 × E 2) ≃L[ℝ] E 5) (Λ : S 4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S 4),
      ∀ᶠ p : E 1 × E 3 in 𝓝 0, Λ (joinRay L (p.1, Manifold.sphereBall v p.2)) =
        joinRay L₁ (p.2, Manifold.sphereBall' b p.1) := by
  have : ConnectedSpace (S 4) := Manifold.connectedSpace_sphere 4
  let φ : E 4 ≃L[ℝ] E 1 × E 3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let M : (E 3 × E 2) ≃L[ℝ] E 5 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ν : (E 1 × E 3) ≃L[ℝ] E 1 × E 3 :=
    (ContinuousLinearEquiv.refl ℝ (E 1)).prodCongr (ContinuousLinearEquiv.neg ℝ)
  let f : E 4 → S 4 := fun x => joinRay L ((φ x).1, Manifold.sphereBall v (φ x).2)
  let g : ((E 3 × E 2) ≃L[ℝ] E 5) → E 4 → S 4 := fun L₁ x =>
    joinRay L₁ ((φ x).2, Manifold.sphereBall' b (φ x).1)
  have hφ : IsLocalDiffeomorph (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ φ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact φ.toDiffeomorph.isLocalDiffeomorph
  have hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hφ x)
      (((Diffeomorph.refl (𝓡 1) (E 1) ∞).isLocalDiffeomorph _).prodMap
        (Manifold.isLocalDiffeomorph_sphereBall v _))) (isLocalDiffeomorph_joinRay (L := L) _)
  have hg : ∀ L₁, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (g L₁) := fun L₁ x =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (hφ x) ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph _))
      (((Diffeomorph.refl (𝓡 3) (E 3) ∞).isLocalDiffeomorph _).prodMap
        (Manifold.isLocalDiffeomorph_sphereBall' b _))) (isLocalDiffeomorph_joinRay (L := L₁) _)
  -- both have one sign after a reflection
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 4) (S 4),
      (Manifold.Orientation.euclidean 4).PreservesAt o f 0 := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
      (Manifold.sphereOrientation 4)
      ((hf 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, (Manifold.Orientation.euclidean 4).PreservesAt o (g L₁) 0 := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o
      ((hg M 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
    · exact ⟨M, h1⟩
    · let ρ : E 4 ≃L[ℝ] E 4 := (φ.trans ν).trans φ.symm
      have hρ :
          (Manifold.Orientation.euclidean 4).Reverses (Manifold.Orientation.euclidean 4) ρ := by
        rw [Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff]
        have h2 : (ρ.toLinearEquiv : E 4 →ₗ[ℝ] E 4) =
            (φ.symm.toLinearEquiv : (E 1 × E 3) →ₗ[ℝ] E 4) ∘ₗ
              ((LinearMap.id : E 1 →ₗ[ℝ] E 1).prodMap ((-1 : ℝ) • LinearMap.id : E 3 →ₗ[ℝ] E 3)) ∘ₗ
                (φ.symm.toLinearEquiv.symm : E 4 →ₗ[ℝ] E 1 × E 3) :=
          LinearMap.ext fun x => by simp [ρ, ν]
        rw [h2, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul]
        norm_num
      have hg' : g (((ContinuousLinearEquiv.neg ℝ).prodCongr
          (ContinuousLinearEquiv.refl ℝ (E 2))).trans M) = g M ∘ ρ := by
        funext x
        simp [g, ρ, ν, joinRay]
      refine ⟨_, hg' ▸ Manifold.Orientation.PreservesAt.comp
        (o' := -Manifold.Orientation.euclidean 4) ?_ (hρ 0) ?_ ?_⟩
      · rw [map_zero]
        exact h1.of_neg_right
      · exact (hg M _).contMDiffAt.mdifferentiableAt (by simp)
      · exact ρ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨Φ, -, hΦ⟩ := Manifold.exists_isPush_comp_eventuallyEq (o := o) isOpen_univ
    isPreconnected_univ hf.contMDiff (hg L₁).contMDiff ho hL₁ (mem_univ _) (mem_univ _)
  refine ⟨L₁, Φ, ?_⟩
  have h1 : Tendsto φ.symm (𝓝 0) (𝓝 0) := by
    simpa using φ.symm.continuous.tendsto 0
  filter_upwards [h1.eventually hΦ] with p hp
  simpa [f, g] using hp

end FurtherTheorems.StableTheory

end
