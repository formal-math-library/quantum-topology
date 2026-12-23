/-
Sharp sup bounds for sections over orbifolds by their covariant derivatives in square mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SobolevBound
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SupBound

/-!
# Sup bounds by half of the derivatives

Let the dimension be less than `2 k`.  On a compact set in the interior of `K'` the covariant
derivatives of a section up to the order `m` are bounded by those up to the order `m + k`, in `L²`
over `K'`.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_orderSize_le_eLpNorm_of_lt`
-/

open scoped ENNReal NNReal
open Set MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K K' : Set X}

/-- **Sup bounds by half of the derivatives** for sections. -/
theorem exists_orderSize_le_eLpNorm_of_lt (F : MetricBundle T V) (hK : IsCompact K)
    (hKK : K ⊆ interior K') {k : ℕ} (hk : finrank ℝ E < 2 * k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F.orderSize m u x ≤ C * eLpNorm (F.orderSize (m + k) u) 2 (T.volume.restrict K') := by
  obtain ⟨L, L', hL, -, hLL, -, hKL, -, C, hC1, hC⟩ := T.exists_compact_pair hK hKK
  obtain ⟨D, hD⟩ := F.cover.exists_orderSize_le_eLpNorm_of_lt hL hLL hk m
  refine ⟨D * C, fun u hu x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  rw [hu.orderSize_proj, ENNReal.coe_mul, mul_assoc]
  exact (hD _ hu y hy).trans
    (mul_le_mul' le_rfl (hu.eLpNorm_orderSize_comp_proj_le hC1 hC one_le_two))

end FurtherProofs.Orbifold.MetricBundle
