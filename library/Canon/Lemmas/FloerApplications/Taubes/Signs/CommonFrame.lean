/-
One section of the contact planes that is the given frame along each of finitely many orbits.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.EmbeddedContact.Index.Push
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One frame for finitely many orbits

Closed Reeb orbits are disjoint compact sets.  So one smooth section of the contact planes agrees
near each of finitely many orbits with the frame that orientation data give there.

## Main result

* `FarFloer.Taubes.OrientationData.exists_commonFrame`
-/

open EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **One section of the contact planes is the frame of the data near finitely many orbits.** -/
theorem OrientationData.exists_commonFrame [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (d : OrientationData α J) {𝒪 : Set (Set M)} (h𝒪 : 𝒪.Finite) (h : 𝒪 ⊆ reebOrbits α) :
    ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, α x (fun _ => ψ x) = 0) ∧ ∀ C ∈ 𝒪, ∀ᶠ y in 𝓝ˢ C, ψ y = d.frame C y := by
  classical
  lift 𝒪 to Finset (Set M) using h𝒪
  have hK (C) (hC : C ∈ 𝒪) : IsClosed C := (isCompact_of_mem_reebOrbits hα (h hC)).isClosed
  have hχ (C) (hC : C ∈ 𝒪) : ∃ χ : C^∞⟮𝓡 3, M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (⋃ C' ∈ 𝒪.erase C, C'), χ x = 0) ∧ ∀ᶠ x in 𝓝ˢ C, χ x = 1 := by
    obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
      (isClosed_biUnion_finset fun C' hC' => hK C' (Finset.mem_of_mem_erase hC')) (hK C hC) (by
        refine disjoint_iUnion₂_left.2 fun C' hC' => disjoint_left.2 fun x hx hx' => ?_
        exact Finset.ne_of_mem_erase hC'
          (eq_of_mem_reebOrbits hα (h (Finset.mem_of_mem_erase hC')) (h hC) hx hx'))
    exact ⟨χ, h0, h1⟩
  choose! χ h0 h1 using hχ
  refine ⟨fun x => ∑ C ∈ 𝒪, χ C x • d.frame C x, ContMDiff.sum_section fun C hC =>
    (χ C).contMDiff.smul_section (d.isFrame C (h hC)).1, fun x => ?_, fun C hC => ?_⟩
  · let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm (α x)
    refine (map_sum A (fun C => χ C x • (show EuclideanSpace ℝ (Fin 3) from d.frame C x))
      𝒪).trans (Finset.sum_eq_zero fun C hC => ?_)
    rw [map_smul, show A (d.frame C x) = 0 from (d.isFrame C (h hC)).2.1 x, smul_zero]
  · have h2 : ∀ C' ∈ 𝒪.erase C, ∀ᶠ x in 𝓝ˢ C, χ C' x = 0 := fun C' hC' =>
      (h0 C' (Finset.mem_of_mem_erase hC')).filter_mono (nhdsSet_mono
        (subset_biUnion_of_mem (u := fun C => C) (Finset.mem_erase.2
          ⟨(Finset.ne_of_mem_erase hC').symm, hC⟩)))
    filter_upwards [h1 C hC, (Finset.eventually_all _).2 h2] with x h3 h4
    rw [← Finset.add_sum_erase _ _ hC, h3, one_smul, Finset.sum_eq_zero, add_zero]
    intro C' hC'
    rw [h4 C' hC', zero_smul]

end FarFloer.Taubes
