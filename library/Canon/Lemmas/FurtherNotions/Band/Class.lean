/-
Bands of loops and the band elements of the skein algebra.
-/
import Canon.Lemmas.FurtherNotions.Band.Exists
import Canon.Lemmas.FurtherNotions.Band.Value
import Canon.Lemmas.FurtherNotions.Bracelet.Class

/-!
# Bands and Chebyshev polynomials

The `k`-th band of a simple loop is an average of diagrams, over the permutations of `k` parallel
strands.  It is the band `MarkedSurface.band` of the loop with the weight `k`, which is defined by a
Chebyshev polynomial of the second kind.

* `FurtherNotions.isBand_iff`: on an oriented surface every simple loop has exactly one `k`-th band.
* `FurtherNotions.band_tmul_one_eq_prod`: the band of a weighted collection of curves is the product of
  the bands of its loops and of the powers of its arcs.
-/

open MarkedSurface
open scoped TensorProduct

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M L : Set S} {k : ℕ}
  {x : SkeinAlgebra M ⊗[ℤ] ℚ}

/-- The `k`-th band of a loop is the band of the loop with the weight `k`. -/
theorem eq_band_single_of_isBand (hM : IsClosed M) (h : IsBand M L k x) :
    x = band M (Finsupp.single L k) ⊗ₜ[ℤ] (1 : ℚ) := by
  rw [eq_of_isBand hM h, band, Finsupp.prod_single_index (by simp), if_pos h.1.2.2.1]

open Classical in
/-- **The band of a weighted collection of curves** is the product of the bands `x C` of its loops
`C`, each of the order that is the weight of the loop, and of the powers of its arcs. -/
theorem band_tmul_one_eq_prod (hM : IsClosed M) {μ : Set S →₀ ℕ}
    {x : Set S → SkeinAlgebra M ⊗[ℤ] ℚ}
    (hx : ∀ C ∈ μ.support, C ∩ M = ∅ → IsBand M C (μ C) (x C)) :
    band M μ ⊗ₜ[ℤ] (1 : ℚ) = μ.prod fun C a =>
      if C ∩ M = ∅ then x C else (SkeinAlgebra.mk M C ⊗ₜ[ℤ] (1 : ℚ)) ^ a := by
  change Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := SkeinAlgebra M) (B := ℚ)
    (band M μ) = _
  rw [band, map_finsuppProd]
  refine Finset.prod_congr rfl fun C hC => ?_
  dsimp only
  split_ifs with h
  · exact (eq_of_isBand hM (hx C hC h)).symm
  · rw [map_pow]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I 1 S]

/-- **The band of a simple loop.**  On an oriented surface every simple loop has exactly one `k`-th
band, the band of the loop with the weight `k`. -/
theorem isBand_iff (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2) (hM : IsClosed M)
    (hL : IsSimpleLoop M L) :
    IsBand M L k x ↔ x = band M (Finsupp.single L k) ⊗ₜ[ℤ] (1 : ℚ) := by
  refine ⟨eq_band_single_of_isBand hM, ?_⟩
  rintro rfl
  obtain ⟨φ, hφ⟩ := Bracelet.exists_isAnnularNeighbourhood o hE hM hL
  obtain ⟨y, hy⟩ := BandExists.exists_isBand hL hφ k
  exact eq_band_single_of_isBand hM hy ▸ hy

end FurtherNotions
