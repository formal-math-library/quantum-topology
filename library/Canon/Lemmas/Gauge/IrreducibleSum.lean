/-
Irreducible connections on a disjoint union of manifolds.
-/
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Gauge.DisjointUnion

/-!
# Irreducible connections on a disjoint union

The connection on a disjoint union `M ⊕ M'` that restricts to `A` on `M` and to `A'` on `M'` is
irreducible exactly when `A` and `A'` are: a gauge transformation of the union fixes it exactly
when its restrictions fix `A` and `A'`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A connection on a disjoint union that restricts to `A` and to `A'` is irreducible exactly when
`A` and `A'` are irreducible: its stabiliser is the product of the stabilisers of `A` and of
`A'`. -/
theorem Connection.isIrreducible_sum_iff (A : Connection I M G) (A' : Connection I M' G) :
    (A.sum A').IsIrreducible ↔ A.IsIrreducible ∧ A'.IsIrreducible := by
  constructor
  · intro h
    refine ⟨fun g => ?_, fun g => ?_⟩
    · have key := h (g.sum GaugeTransformation.one)
      rw [GaugeTransformation.carries_sum_iff, isLocallyConstant_sum_iff, Sum.forall] at key
      have h1 : (g.sum (GaugeTransformation.one : GaugeTransformation I M' G)).restrictLeft = g :=
        rfl
      have h2 : (g.sum (GaugeTransformation.one : GaugeTransformation I M' G)).restrictRight =
          GaugeTransformation.one := rfl
      rw [h1, h2] at key
      constructor
      · intro hg
        obtain ⟨⟨hloc, -⟩, hc, -⟩ := key.mp ⟨hg, GaugeTransformation.one_carries A'⟩
        exact ⟨hloc, hc⟩
      · rintro ⟨hloc, hc⟩
        refine (key.mpr ⟨⟨hloc, IsLocallyConstant.const _⟩, hc, fun y b _ => ?_⟩).1
        change (1 : 𝔸) * b = b * 1
        rw [one_mul, mul_one]
    · have key := h ((GaugeTransformation.one : GaugeTransformation I M G).sum g)
      rw [GaugeTransformation.carries_sum_iff, isLocallyConstant_sum_iff, Sum.forall] at key
      have h1 : ((GaugeTransformation.one : GaugeTransformation I M G).sum g).restrictLeft =
          GaugeTransformation.one := rfl
      have h2 : ((GaugeTransformation.one : GaugeTransformation I M G).sum g).restrictRight = g :=
        rfl
      rw [h1, h2] at key
      constructor
      · intro hg
        obtain ⟨⟨-, hloc⟩, -, hc⟩ := key.mp ⟨GaugeTransformation.one_carries A, hg⟩
        exact ⟨hloc, hc⟩
      · rintro ⟨hloc, hc⟩
        refine (key.mpr ⟨⟨IsLocallyConstant.const _, hloc⟩, fun y b _ => ?_, hc⟩).2
        change (1 : 𝔸) * b = b * 1
        rw [one_mul, mul_one]
  · rintro ⟨h1, h2⟩ g
    rw [GaugeTransformation.carries_sum_iff, isLocallyConstant_sum_iff, Sum.forall, h1, h2]
    constructor
    · rintro ⟨⟨hl, hcl⟩, hr, hcr⟩
      exact ⟨⟨hl, hr⟩, hcl, hcr⟩
    · rintro ⟨⟨hl, hr⟩, hcl, hcr⟩
      exact ⟨⟨hl, hcl⟩, hr, hcr⟩

end Gauge
