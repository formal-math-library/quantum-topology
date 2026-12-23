/-
Smooth functions of parameters which are one near a closed set.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutoff functions of parameters

## Main result

* `FurtherProofs.InstantonKnot.exists_cutoff`: a smooth function on a finite dimensional space
  which is one near a closed set and zero off a neighbourhood of it.
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.InstantonKnot

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- A smooth function that is one near a closed set and zero off a neighbourhood of it. -/
theorem exists_cutoff {K O : Set Λ} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f : Λ → ℝ, ContDiff ℝ ∞ f ∧ (∀ l, f l ∈ Icc (0 : ℝ) 1) ∧ tsupport f ⊆ O ∧
      ∀ l ∈ K, f =ᶠ[𝓝 l] 1 := by
  obtain ⟨t, ht, hKt, htO⟩ := normal_exists_closure_subset hK hO hKO
  obtain ⟨f, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Λ) (n := ⊤) hK
    (hKt.trans_eq ht.interior_eq.symm)
  have hft : Function.support f ⊆ t := fun l hl => by_contra fun h => hl (h0 l h)
  exact ⟨f, f.contMDiff.contDiff, h01, (closure_mono hft).trans htO,
    fun l hl => h1.filter_mono (nhds_le_nhdsSet hl)⟩

end FurtherProofs.InstantonKnot
