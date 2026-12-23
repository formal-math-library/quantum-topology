/-
The band of an integer lamination as a product of averages of diagrams.
-/
import Canon.Lemmas.MarkedSurface.SimpleLoops
import Canon.Lemmas.FurtherNotions.Band.Class
import Canon.FurtherNotions.Agreement.LaminationBand

/-!
# The band of an integer lamination

The band of an integer lamination is the product of the bands of its loops, which are averages of
diagrams, and of the powers of its arcs.  It is the element `MarkedSurface.band` of the skein
algebra, in which the loops enter with Chebyshev polynomials of the second kind.

* `FurtherNotions.IsLaminationBand.eq_band`: every band of a lamination is that element.
* `FurtherNotions.isLaminationBand_iff`: on an oriented surface every integer lamination has exactly one
  band.
-/

open MarkedSurface
open scoped TensorProduct

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] {M C : Set S} {μ : Set S →₀ ℕ}
  {x : SkeinAlgebra M ⊗[ℤ] ℚ}

/-- A connected irreducible diagram without marked points is a simple loop. -/
theorem isSimpleLoop_of_isIrreducible (h : IsIrreducible M C) (hc : IsConnected (C \ M))
    (hM : C ∩ M = ∅) : IsSimpleLoop M C := by
  refine ⟨h.1, by rwa [(Set.disjoint_iff_inter_eq_empty.2 hM).sdiff_eq_left] at hc, hM,
    fun p hp => not_isCrossing_of_planarAt_line (h.2.1 p hp.1 hp.2.1) hp, ?_⟩
  rintro ⟨B, hB, hBM⟩
  exact h.2.2.1 ∅ ⟨B, C, hB, by simp, by simp, hBM, by simp⟩

/-- **Every band of an integer lamination is the element `MarkedSurface.band`.** -/
theorem IsLaminationBand.eq_band [T2Space S] (hM : IsClosed M) (h : IsLaminationBand M μ x) :
    x = band M μ ⊗ₜ[ℤ] (1 : ℚ) := by
  classical
  obtain ⟨-, b, hb, rfl⟩ := h
  rw [band_tmul_one_eq_prod hM fun C hC h0 => (hb C hC).resolve_right fun h => h.1.ne_empty h0]
  refine Finset.prod_congr rfl fun C hC => ?_
  rcases hb C hC with h | h
  · exact (if_pos h.1.2.2.1).symm
  · exact h.2.trans (if_neg h.1.ne_empty).symm

variable [T2Space S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I 1 S]

/-- **The band of an integer lamination.**  On an oriented surface every integer lamination has
exactly one band, the element `MarkedSurface.band` of the skein algebra. -/
theorem isLaminationBand_iff (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    (hM : IsClosed M) :
    IsLaminationBand M μ x ↔ IsIntegerLamination M μ ∧ x = band M μ ⊗ₜ[ℤ] (1 : ℚ) := by
  classical
  refine ⟨fun h => ⟨h.1, h.eq_band hM⟩, fun ⟨h, hx⟩ => ⟨h, fun C => if C ∩ M = ∅ then
    band M (Finsupp.single C (μ C)) ⊗ₜ[ℤ] (1 : ℚ) else (SkeinAlgebra.mk M C ⊗ₜ[ℤ] (1 : ℚ)) ^ μ C,
    ?_⟩⟩
  have hb : ∀ C ∈ μ.support, C ∩ M = ∅ →
      IsBand M C (μ C) (band M (Finsupp.single C (μ C)) ⊗ₜ[ℤ] (1 : ℚ)) := fun C hC h0 =>
    (isBand_iff o hE hM (isSimpleLoop_of_isIrreducible (h.1 C hC).1 (h.1 C hC).2 h0)).2 rfl
  refine ⟨fun C hC => ?_, hx.trans (band_tmul_one_eq_prod hM hb)⟩
  by_cases h0 : C ∩ M = ∅
  · simpa only [if_pos h0] using .inl (hb C hC h0)
  · exact .inr ⟨Set.nonempty_iff_ne_empty.2 h0, if_neg h0⟩

end FurtherNotions
