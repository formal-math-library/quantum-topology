/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkeinMap
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.FramingTwistAt

/-!
# Links of manifolds that lie in space

At `(a, z, δ) = (i, 2 i, 1)` no link of an oriented manifold which embeds in space vanishes in the
framed HOMFLYPT skein: the power `i ^ ν` of the total linking number is a linear form of the skein
of space.

## Main results

* `Homfly.FramedSkein.mk_ne_zero_of_embedding`: no link vanishes.
* `Skein.isFramingTwistAt_plane`: a flat band about a circle of the plane and the band which turns
  once more.
-/

open Skein
open scoped Manifold ContDiff

namespace Skein

open KauffmanSphere.Unlink

/-- In the thickened plane the band about a circle which makes one right-handed turn is the flat
band with one more positive twist. -/
theorem isFramingTwistAt_plane {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hφ : φ = fun p => (!₂[p 0, p 1], p 2)) :
    IsFramingTwistAt (thickenedOrientation (Manifold.Orientation.euclidean 2))
      (fun i p => φ (flatBands 1 i p)) 0 fun p => φ (turnedBand 0 p) := by
  have h1 : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ := hφ ▸ contMDiff_splitEuclidean
  have h2 : Function.Injective φ := hφ ▸ injective_splitEuclidean
  have h3 : (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ := hφ ▸ preserves_splitEuclidean
  have hb := (isBandFamily_flatBands 1).comp_of_preserves h1 h2 h3
  have hc := (isBandFamily_update_flatBands 1 0).comp_of_preserves h1 h2 h3
  have hset := bandSet_comp φ (Function.update (flatBands 1) 0 (turnedBand 0))
  rw [← update_comp_left φ] at hc hset
  exact ⟨hb, hc, ⟨id, strictMono_id, fun s => congrArg φ (turnedBand_zero 1 0 s)⟩,
    ⟨_, 1, _, hb, rfl⟩, ⟨_, 1, _, hc, rfl⟩, rfl, rfl,
    (isFramingTwist_update_flatBands 1 0 (L := ⟨_, 1, _, isBandFamily_flatBands 1, rfl⟩)
      (L' := ⟨_, 1, _, isBandFamily_update_flatBands 1 0, rfl⟩) rfl rfl).image h1 h2 h3
      (bandSet_comp φ (flatBands 1)) hset⟩

end Skein

namespace Homfly.FramedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- At `(a, z, δ) = (i, 2 i, 1)` no link vanishes in a manifold that lies in space. -/
theorem mk_ne_zero_of_embedding {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves (Manifold.Orientation.euclidean 3) j) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    mk o Complex.I (2 * Complex.I) 1 b hb ≠ 0 := fun h => by
  obtain ⟨Ψ, hΨ⟩ := exists_linking_hom
  have hb' := hb.comp_of_preserves hj hinj ho
  obtain ⟨k, hk⟩ := hb'.exists_int_totalLinkingIntegral
  have h' := congrArg (Ψ ∘ map Complex.I (2 * Complex.I) 1 hj hinj ho) h
  simp only [Function.comp_apply, map_mk, map_zero, hΨ n _ hb' k hk] at h'
  exact zpow_ne_zero k Complex.I_ne_zero h'

end Homfly.FramedSkein
