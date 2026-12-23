/-
The kernel of filling for the tube of a knot.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Kernel
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.KnotTube

/-!
# The kernel of filling in a knot

The skeins of the complement of a knot in an oriented three-manifold `M` which vanish in `M` are the
combinations of the differences of core crossings of any tube of the knot, for either orientation
of `M`: the reflection of the second normal coordinate does not change the core crossings.

## Main results

* `FurtherProofs.SkeinFloer.ker_map_val_le_coreCrossingSpan`: the kernel.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The kernel of filling in a knot.**  The skeins of the complement of a knot in an oriented
three-manifold which vanish in the manifold are combinations of differences of core crossings of
any tube of the knot. -/
theorem ker_map_val_le_coreCrossingSpan (oM : Manifold.Orientation (𝓡 3) M) (N : Knot.Tube L)
    (R : Type*) [CommRing R] (A : Rˣ) :
    LinearMap.ker (SkeinModule.map (oM.restrictOpens L.complement) oM R A
      (Subtype.val : L.complement → M)) ≤ coreCrossingSpan oM L.complement R A (knotTube N) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hπ := isLatticeCover_knotTube N
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (knotTube N) z := hπ.isLocalDiffeomorphAt hE
  have hU : (L.complement : Set M) = (tubeCircle (knotTube N) 0)ᶜ := by
    rw [tubeCircle_knotTube]
    rfl
  intro x hx
  rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg oM (by simp)
    isPreconnected_univ (fun z _ => hloc z) with ho | ho
  · exact mem_coreCrossingSpan_of_map_eq_zero hE hπ (fun z => ho z (mem_univ z)) hU hx
  · have hspan : coreCrossingSpan oM L.complement R A (knotTube N ∘ normalReflection) ≤
        coreCrossingSpan oM L.complement R A (knotTube N) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨K₁, K₂, h, rfl⟩
      exact ⟨K₁, K₂, h.of_comp_normalReflection, rfl⟩
    refine hspan ?_
    refine mem_coreCrossingSpan_of_map_eq_zero hE (isLatticeCover_comp_normalReflection hπ)
      (fun z => ?_) (by rw [tubeCircle_comp_normalReflection, hU]) hx
    have h1 := Manifold.Orientation.euclidean_reverses_reflection
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) (by simp) z
    have hρ : ContDiff ℝ ∞ normalReflection := normalReflection.toContinuousLinearEquiv.contDiff
    exact (ho _ (mem_univ _)).of_neg_right.comp h1 (hπ.1.mdifferentiableAt (by simp))
      (hρ.contMDiff.mdifferentiableAt (by simp))

end FurtherProofs.SkeinFloer
