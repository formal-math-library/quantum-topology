import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Marked

/-!
# The sphere and the bent sphere are a regular pair

The Lagrangian submanifold of one arc is the sphere of Hermitian matrices.  With the bent sphere, to
which the motion joins it, and with multiplication by `i`, it is a regular pair.

## Main results

* `FurtherNotions.AbouzaidSmith.Sphere.exists_isSpherePair`: this pair.
-/

open Set Function EmbeddedKahler HeegaardFloer SeidelSmith SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov FurtherProofs.SeidelSmith
open SeidelSmith.Transport
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-- The Lagrangian submanifolds of one arc are the sphere of Hermitian matrices. -/
theorem eq_roundSphere {L : Set (Slice 1)}
    (hL : IsNestedMatchingLagrangian 1 (symmetricPoints 1) L) : L = roundSphere := by
  have h : symmetricPoints 1 0 = -1 ∧ symmetricPoints 1 1 = 1 := by simp [symmetricPoints]
  rw [(isNestedMatchingLagrangian_one_iff (by norm_num [h]) L).1 hL, h.1, h.2]
  norm_num

/-- **The sphere and the bent sphere** are a regular pair for multiplication by `i`. -/
theorem exists_isSpherePair {A : GradedSubmanifold 1}
    (hA : IsNestedMatchingLagrangian 1 (symmetricPoints 1) A.carrier) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin (2 * 1) → ℂ) M)
      (_ : IsManifold 𝓘(ℂ, Fin (2 * 1) → ℂ) ω M) (_ : IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M)
      (ι : M → Slice 1) (b : Slice 1 → ℝ), range ι = fibre 1 (fun k => (symmetricPoints 1 k : ℂ)) ∧
        AreJoined (fibreVolume 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) A.carrier
          A.grading bentSphere b ∧
        IsSpherePair 1 (fibreVolume 1) A.carrier A.grading bentSphere b ι
          (complexStructurePath (d := 2 * 1) M) (fun x => poleDegree (ι x)) := by
  have hi := injective_symmetricPoints 1
  obtain ⟨M, i₁, i₂, i₃, i₄, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre le_rfl hi
  have hE := A.isExactPath
  have hg := A.isGrading
  have hs := A.isSpherePower
  rw [eq_roundSphere hA] at hE hg hs ⊢
  have hM := isExactPath_motion hE.isCompact hE.isSubmanifold
  obtain ⟨θ, hθ, h0⟩ := IsExactPath.exists_isGradedPath (isTameFamily_fibreEquation le_rfl)
    (isVolumeFamily_fibreEquation le_rfl) (β := fun _ k => (symmetricPoints 1 k : ℂ))
    (fun _ _ => hi) (by simpa only [level_fibreEquation le_rfl] using hM) hg
  simp only [level_fibreEquation le_rfl] at hθ
  obtain ⟨ρ, -, hρ⟩ := hM.exists_leftInverse (right_mem_Icc.2 zero_le_one)
  have hj : AreJoined (fibreVolume 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ))
      roundSphere A.grading bentSphere fun z => θ (ρ z) 1 :=
    ⟨motion, θ, hθ, h0, rfl, fun y hy => congrArg (θ · 1) (hρ y hy)⟩
  have hη := hr ▸ isVolumeFormOn_fibre le_rfl hi
  have h₀ := hr ▸ hθ.isGradedLagrangian h0
  have h₁ := hr ▸ isGradedLagrangian_of_areJoined hj
  have hdeg : ∀ z, ι z ∈ roundSphere ∩ bentSphere → HasMaslovDegree (range ι) (ι z)
      (tangent roundSphere (ι z)) (A.grading (ι z)) (tangent bentSphere (ι z)) (θ (ρ (ι z)) 1)
        (poleDegree (ι z)) := fun z hz => by
    have h2 : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ι z = pole σ → (poleDegree (pole σ) : ℝ) = 1 - σ →
        HasMaslovDegree (range ι) (ι z) (tangent roundSphere (ι z)) (A.grading (ι z))
          (tangent bentSphere (ι z)) (θ (ρ (ι z)) 1) (poleDegree (ι z)) := fun {σ} hσ h h3 => by
      have h4 := hρ _ (pole_mem_roundSphere hσ)
      rw [motion_pole hσ] at h4
      rw [h, hr, h4, ← h0 _ (pole_mem_roundSphere hσ)]
      exact hasMaslovDegree_pole hσ hθ h3
    obtain h | h := mem_both_iff.1 hz
    · exact h2 (.inl rfl) h (by norm_num [poleDegree_one])
    · exact h2 (.inr rfl) h (by norm_num [poleDegree_neg_one])
  obtain ⟨hI, hJ, -⟩ := isFloerPath_complexStructurePath hι
  refine ⟨M, i₁, i₂, i₃, i₄, ι, _, hr, hj, ⟨⟨hι, rfl, ⟨∅, isCompact_empty, hI,
    fun s hs p v hv => ?_, fun _ _ _ _ => rfl⟩, fun Q hQ => ?_,
    isRegularFor_spheres hι hr hM hη h₀ h₁ hdeg, fun z h h' => hdeg z ⟨h, h'⟩⟩, rfl, hη, h₀, h₁, hs,
    isSpherePower_of_areJoined hj hs⟩⟩
  · exact (hJ s hs p v v).2 hv
  · obtain ⟨z, rfl⟩ := h₀.1 hQ.1
    obtain ⟨d, e, α, he, h⟩ := hdeg z hQ
    exact SeidelSmith.HasAngleDegree.inf_eq_bot ⟨d, e, α, he.linearIndependent, h⟩

end FurtherNotions.AbouzaidSmith.Sphere
