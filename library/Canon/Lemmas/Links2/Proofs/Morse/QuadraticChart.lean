/-
Quadratic charts of a function on a surface and Morse charts.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEuler
import Canon.Lemmas.FloerAnalysis.IND.RegionHeight
import Canon.Published2.Morse.GradientLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Quadratic charts on a surface are Morse charts

The proofs that count the critical points of a function on a surface use charts with values in `ℂ`
in which the function is a constant plus or minus the squares of the real and of the imaginary part.
With the imaginary part as first and the real part as second coordinate these are the Morse charts.

## Main results

* `Published2.Links.Morse.isQuadraticAt_iff_isMorseChart`: a given chart.
* `Published2.Links.Morse.isQuadraticAt_iff_exists_isMorseChart`: some chart near the point.
-/

open FloerAnalysis Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Morse

/-- The imaginary and the real part of a complex number as coordinates in the plane. -/
def imReIsometry : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.reindex (Equiv.swap 0 1)).repr

@[simp]
theorem imReIsometry_zero (z : ℂ) : imReIsometry z 0 = z.im := by
  simp [imReIsometry, OrthonormalBasis.repr_reindex, Complex.orthonormalBasisOneI_repr_apply]

@[simp]
theorem imReIsometry_one (z : ℂ) : imReIsometry z 1 = z.re := by
  simp [imReIsometry, OrthonormalBasis.repr_reindex, Complex.orthonormalBasisOneI_repr_apply]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : S → ℝ}
  {p : S}

/-- A chart of a surface with values in `ℂ`, as a chart with values in the plane. -/
theorem isCentredChart_complex_iff {ψ : OpenPartialHomeomorph S ℂ} :
    Published2.Morse.IsCentredChart 𝓘(ℝ, ℂ) p
        (ψ.transHomeomorph imReIsometry.toHomeomorph) ↔
      ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ ψ.source ∧ ψ p = 0 := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ imReIsometry :=
    imReIsometry.toContinuousLinearEquiv.contDiff.contMDiff
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ imReIsometry.symm :=
    imReIsometry.symm.toContinuousLinearEquiv.contDiff.contMDiff
  refine ⟨fun h => ⟨ψ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, h.mem_source, ?_⟩,
    fun ⟨h, hp, h0⟩ => ⟨?_, ?_, hp, ?_⟩⟩
  · exact (h2.comp_contMDiffOn h.contMDiffOn).congr fun x _ => by simp
  · refine (h.contMDiffOn_symm.comp h1.contMDiffOn fun z hz => ?_).congr fun z _ => ?_
    · simpa using hz
    · simp
  · exact imReIsometry.map_eq_zero_iff.1 h.apply_eq_zero
  · exact h1.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas h)
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas h).comp h2.contMDiffOn fun z hz => ?_).congr
      fun z _ => ?_
    · simpa using hz
    · simp
  · simp [h0]

/-- The Morse charts on a surface, by the three values of the index. -/
theorem isMorseChart_complex_iff {ψ : OpenPartialHomeomorph S ℂ} {k : ℕ} :
    Published2.Morse.IsMorseChart 𝓘(ℝ, ℂ) f p k (ψ.transHomeomorph imReIsometry.toHomeomorph) ↔
      k ≤ 2 ∧ (ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ ψ.source ∧ ψ p = 0) ∧
        ∀ x ∈ ψ.source, f x = f p + (if 1 < k then -1 else 1) * (ψ x).re ^ 2 +
          (if 0 < k then -1 else 1) * (ψ x).im ^ 2 := by
  have key : ∀ z : ℂ, (∑ i : Fin 2, if (i : ℕ) < k then -imReIsometry z i ^ 2 else
      imReIsometry z i ^ 2) = (if 1 < k then -1 else 1) * z.re ^ 2 +
        (if 0 < k then -1 else 1) * z.im ^ 2 := fun z => by
    rw [Fin.sum_univ_two, imReIsometry_zero, imReIsometry_one, Fin.val_zero, Fin.val_one]
    split_ifs <;> ring
  simp only [add_assoc, ← key]
  exact ⟨fun h => ⟨h.index_le, isCentredChart_complex_iff.1 h.toIsCentredChart, h.apply_eq⟩,
    fun ⟨h1, h2, h3⟩ => ⟨isCentredChart_complex_iff.2 h2, h1, h3⟩⟩

/-- A chart in which a function is a constant plus `ε₁` times the square of the real part plus `ε₂`
times that of the imaginary part is a Morse chart, and the signs are those of its index. -/
theorem isQuadraticAt_iff_isMorseChart {ψ : OpenPartialHomeomorph S ℂ} {ε₁ ε₂ : ℝ} :
    RegionIndex.IsQuadraticAt f p ψ ε₁ ε₂ ↔
      ∃ k : ℕ, ε₁ = (if 1 < k then -1 else 1) ∧ ε₂ = (if 0 < k then -1 else 1) ∧
        Published2.Morse.IsMorseChart 𝓘(ℝ, ℂ) f p k
          (ψ.transHomeomorph imReIsometry.toHomeomorph) := by
  simp only [isMorseChart_complex_iff]
  refine ⟨fun ⟨h, hp, h0, hs, hf⟩ => ?_, ?_⟩
  · simp only [RegionIndex.IsSignPair, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs
    · exact ⟨0, by simp, by simp, by simp, ⟨h, hp, h0⟩, by simpa using hf⟩
    · exact ⟨2, by simp, by simp, by simp, ⟨h, hp, h0⟩, by simpa using hf⟩
    · exact ⟨1, by simp, by simp, by simp, ⟨h, hp, h0⟩, by simpa using hf⟩
  · rintro ⟨k, rfl, rfl, hk, ⟨h, hp, h0⟩, hf⟩
    refine ⟨h, hp, h0, ?_, hf⟩
    interval_cases k <;> simp [RegionIndex.IsSignPair]

/-- The signs of the two squares, in the two forms of the proofs. -/
theorem isSignPair_iff_isModel {a b : ℝ} :
    RegionIndex.IsSignPair a b ↔ MorseCount.IsModel a b := by
  simp [RegionIndex.IsSignPair, MorseCount.IsModel]

/-- A function is quadratic near a point, with `s` the product of the two signs, if and only if it
has a Morse chart there, and `s` is `-1` for an odd index and `1` for an even one. -/
theorem isQuadraticAt_iff_exists_isMorseChart {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : S → ℝ} {p : S} {s : ℤ} :
    MorseCount.IsQuadraticAt f p s ↔
      ∃ (k : ℕ) (φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))), s = (-1) ^ k ∧
        Published2.Morse.IsMorseChart 𝓘(ℝ, ℂ) f p k φ := by
  constructor
  · rintro ⟨ψ, hψ, hp, h0, a, b, hab, hs, hf⟩
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hf
    have h : RegionIndex.IsQuadraticAt f p (ψ.restr U) a b := by
      refine ⟨restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) hψ hUo, ?_, h0, ?_, ?_⟩
      · exact ψ.restr_source' U hUo ▸ ⟨hp, hpU⟩
      · exact isSignPair_iff_isModel.2 hab
      · intro x hx
        rw [ψ.restr_source' U hUo] at hx
        rw [hU x hx.2, MorseCount.quad, ← add_assoc, ψ.restr_apply]
    obtain ⟨k, ha, hb, hk⟩ := isQuadraticAt_iff_isMorseChart.1 h
    refine ⟨k, _, ?_, hk⟩
    have hk2 := hk.index_le
    rw [ha, hb] at hs
    interval_cases k <;> simp at hs ⊢ <;> exact_mod_cast hs
  · rintro ⟨k, φ, rfl, hk⟩
    have e : φ = (φ.transHomeomorph imReIsometry.symm.toHomeomorph).transHomeomorph
        imReIsometry.toHomeomorph :=
      OpenPartialHomeomorph.ext _ _ (fun x => by simp) (fun x => by simp) rfl
    rw [e] at hk
    obtain ⟨h, hp, h0, hs, hf⟩ := isQuadraticAt_iff_isMorseChart.2 ⟨k, rfl, rfl, hk⟩
    refine ⟨_, h, hp, h0, _, _, isSignPair_iff_isModel.1 hs, ?_,
      eventually_of_mem (OpenPartialHomeomorph.open_source _ |>.mem_nhds hp) fun x hx => by
        rw [hf x hx, MorseCount.quad, add_assoc]⟩
    have hk2 := hk.index_le
    interval_cases k <;> simp

end Published2.Links.Morse
