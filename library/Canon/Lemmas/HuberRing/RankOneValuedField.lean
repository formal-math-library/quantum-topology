import Canon.Lemmas.HuberRing.NonarchimedeanField
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Fields with a rank one valuation as Tate rings

A field `L` with a valuation of rank one is a nonarchimedean field for the norm that the
valuation induces, with the same topology. The statements of
`Canon.Lemmas.HuberRing.NonarchimedeanField` are restated here in terms of the valuation: the
power-bounded elements are those of valuation at most one, the pseudo-uniformizers are the nonzero
elements of valuation less than one, and `L` is a uniform Tate ring.
-/

open Filter Topology

namespace RankOneValuedField

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [val : Valued L Γ₀] [hv : Valuation.RankOne val.v]

open scoped Valued

/-- In a field with a rank one valuation, the power-bounded elements are those of valuation at
most one. -/
theorem mem_powerBounded_iff {x : L} : x ∈ powerBounded L ↔ val.v x ≤ 1 := by
  rw [NonarchimedeanField.mem_powerBounded_iff, Valued.toNormedField.norm_le_one_iff]

/-- In a field with a rank one valuation, the pseudo-uniformizers are the nonzero elements of
valuation less than one. -/
theorem isPseudoUniformizer_iff {ϖ : L} : IsPseudoUniformizer ϖ ↔ ϖ ≠ 0 ∧ val.v ϖ < 1 := by
  rw [NonarchimedeanField.isPseudoUniformizer_iff, Valued.toNormedField.norm_lt_one_iff]

/-- In a field with a rank one valuation, if `y ^ p = ϖ ^ p * c` with `ϖ ≠ 0`, `p ≠ 0` and `c`
power-bounded, then `y = ϖ * d` with `d` power-bounded. -/
theorem exists_powerBounded_eq_mul_of_pow_eq {ϖ y c : L} {p : ℕ} (hp : p ≠ 0) (h0 : ϖ ≠ 0)
    (hc : c ∈ powerBounded L) (h : y ^ p = ϖ ^ p * c) : ∃ d ∈ powerBounded L, y = ϖ * d :=
  NonarchimedeanField.exists_powerBounded_eq_mul_of_pow_eq hp h0 hc h

variable (L) in
/-- The topology of a field with a rank one valuation is Hausdorff. -/
theorem t2Space : T2Space L := inferInstance

variable (L) in
/-- A field with a rank one valuation is a Tate ring. -/
theorem isTateRing : IsTateRing L := NonarchimedeanField.isTateRing

variable (L) in
/-- A field with a rank one valuation is a uniform Huber ring. -/
theorem isUniformHuberRing : IsUniformHuberRing L := NonarchimedeanField.isUniformHuberRing

/-- In a complete field with a rank one valuation, a filter that is Cauchy for the additive group
structure converges. -/
theorem exists_le_nhds_of_cauchy [CompleteSpace L] (F : Filter L) (hF : F.NeBot)
    (hC : ∀ V ∈ 𝓝 (0 : L), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) : ∃ a, F ≤ 𝓝 a :=
  NonarchimedeanField.exists_le_nhds_of_cauchy F hF hC

end RankOneValuedField
