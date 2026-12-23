/-
The fibred faces are the faces whose open cones fill the set of fibred classes.
-/
import Canon.Lemmas.Convexity.DisjointCones
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Fibred
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.OpenCone

/-!
# The fibred faces of the Thurston norm ball

A real class is fibred when a non-degenerate closed one-form represents it.  The fibred classes fill
the open cones over some top-dimensional faces of the Thurston norm ball, which are the fibred faces
of the survey of Aschenbrenner, Friedl and Wilton.  They are the top-dimensional faces with a fibred
integral class in the open cone over them.

## Main result

* `FurtherTheorems.FibredClass.isFibredFace_iff_mem`
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

/-- **The fibred faces are those whose open cones fill the set of fibred classes.**  Let `p` be the
Thurston seminorm and let `𝓕` be a set of top-dimensional faces such that the classes represented by
non-degenerate closed one-forms are those in the open cones over the faces in `𝓕`.  Then the fibred
faces are the elements of `𝓕`.  If `p` is not zero, there is such a set, by
`isFibred_of_mem_openConeOver` and `setOf_isFibred_eq_iUnion_of_subset`. -/
theorem isFibredFace_iff_mem {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {x₀ : N} {p : Seminorm ℝ (RealFirstCohomology N x₀)}
    (hp : IsThurstonSeminorm p) {𝓕 : Set (Set (RealFirstCohomology N x₀))}
    (h𝓕 : ∀ F ∈ 𝓕, p.IsTopDimensionalFace F)
    (h : {v : RealFirstCohomology N x₀ | IsFibred v} = ⋃ F ∈ 𝓕, Seminorm.openConeOver F)
    (F : Set (RealFirstCohomology N x₀)) : IsFibredFace p F ↔ F ∈ 𝓕 := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨_, b, -⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  refine ⟨fun hF => ?_, fun hF => ?_⟩
  · obtain ⟨-, -, hFtop, φ, -, hφ⟩ := id hF
    obtain ⟨G, hG, hφG⟩ := Set.mem_iUnion₂.1 (h.subset (isFibred_of_mem_openConeOver hF hφ))
    exact hFtop.eq_of_mem_openConeOver (h𝓕 G hG) hφ hφG ▸ hG
  · have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
    obtain ⟨v, hv⟩ := (h𝓕 F hF).1.nonempty_openConeOver
    obtain ⟨ℓ, -, hpos, -⟩ := (h𝓕 F hF).exists_linear_on_openConeOver
    have hne : p ≠ 0 := fun h0 => (hpos v hv).2.ne (by rw [← (hpos v hv).1, h0]; rfl)
    obtain ⟨G, hG, hvG⟩ := exists_isFibredFace o hp hne (h.superset (Set.mem_biUnion hF hv))
    exact (h𝓕 F hF).eq_of_mem_openConeOver hG.2.2.1 hv hvG ▸ hG

end FurtherTheorems.FibredClass
