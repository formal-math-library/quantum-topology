import Canon.Lemmas.HuberRing.RankOneValuedField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-!
# The field of Laurent series as a Tate ring

The field `K((X))` of Laurent series over a field `K`, with the topology of its `X`-adic
valuation, is a complete uniform Tate ring with pseudo-uniformizer `X`. Its valuation is discrete:
an element of valuation less than one has valuation at most that of `X`, and `X` is not an `n`-th
power modulo `X ^ 2` for `n ≥ 2`. Over `𝔽_p`, every power series is a `p`-th power modulo `X`.

These are the inputs for the example `𝔽_p((X))` of a complete uniform Tate ring of characteristic
`p` that is not perfectoid.
-/

open Filter Topology

namespace LaurentSeriesField

open LaurentSeries WithZero

open scoped PowerSeries

section Field

variable (K : Type*) [Field K]

/-- The `X`-adic valuation on Laurent series is discrete of rank one. -/
theorem isRankOneDiscrete : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).IsRankOneDiscrete := by
  have : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).IsNontrivial := by
    refine ⟨⟨HahnSeries.ofPowerSeries ℤ K PowerSeries.X, ?_, ?_⟩⟩
    all_goals
      have := LaurentSeries.valuation_X_pow K 1
      rw [pow_one] at this
      rw [this]
      decide
  exact Valuation.IsRankOneDiscrete.mk' _

/-- The `X`-adic valuation on Laurent series admits a rank one structure. -/
theorem nonempty_rankOne : Nonempty (Valuation.RankOne (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰)) :=
  haveI := isRankOneDiscrete K
  ⟨Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two⟩

/-- The field of Laurent series is a Tate ring. -/
theorem isTateRing : IsTateRing K⸨X⸩ := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.isTateRing K⸨X⸩

/-- The field of Laurent series is a uniform Huber ring. -/
theorem isUniformHuberRing : IsUniformHuberRing K⸨X⸩ := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.isUniformHuberRing K⸨X⸩

/-- The topology of the field of Laurent series is Hausdorff. -/
theorem t2Space : T2Space K⸨X⸩ := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.t2Space K⸨X⸩

/-- In the field of Laurent series, a filter that is Cauchy for the additive group structure
converges. -/
theorem exists_le_nhds_of_cauchy (F : Filter K⸨X⸩) (hF : F.NeBot)
    (hC : ∀ V ∈ 𝓝 (0 : K⸨X⸩), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) : ∃ a, F ≤ 𝓝 a := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.exists_le_nhds_of_cauchy F hF hC

variable {K}

/-- A Laurent series is power-bounded exactly when its valuation is at most one. -/
theorem mem_powerBounded_iff {x : K⸨X⸩} : x ∈ powerBounded K⸨X⸩ ↔ Valued.v x ≤ (1 : ℤᵐ⁰) := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.mem_powerBounded_iff

/-- The pseudo-uniformizers of the field of Laurent series are the nonzero series of valuation
less than one. -/
theorem isPseudoUniformizer_iff {ϖ : K⸨X⸩} :
    IsPseudoUniformizer ϖ ↔ ϖ ≠ 0 ∧ Valued.v ϖ < (1 : ℤᵐ⁰) := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.isPseudoUniformizer_iff

/-- In the field of Laurent series, if `y ^ p = ϖ ^ p * c` with `ϖ ≠ 0`, `p ≠ 0` and `c`
power-bounded, then `y = ϖ * d` with `d` power-bounded. -/
theorem exists_powerBounded_eq_mul_of_pow_eq {ϖ y c : K⸨X⸩} {p : ℕ} (hp : p ≠ 0) (h0 : ϖ ≠ 0)
    (hc : c ∈ powerBounded K⸨X⸩) (h : y ^ p = ϖ ^ p * c) : ∃ d ∈ powerBounded K⸨X⸩, y = ϖ * d := by
  obtain ⟨hv⟩ := nonempty_rankOne K
  exact RankOneValuedField.exists_powerBounded_eq_mul_of_pow_eq hp h0 hc h

variable (K) in
/-- The valuation of the variable `X`. -/
theorem valuation_X : Valued.v ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) = (exp (-1 : ℤ) : ℤᵐ⁰) := by
  have h := LaurentSeries.valuation_X_pow K 1
  rwa [pow_one, Nat.cast_one] at h

variable (K) in
/-- The variable `X` is a pseudo-uniformizer of the field of Laurent series. -/
theorem isPseudoUniformizer_X : IsPseudoUniformizer ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
  refine isPseudoUniformizer_iff.2 ⟨fun h => ?_, ?_⟩
  · have hX := valuation_X K
    rw [h, map_zero] at hX
    exact exp_ne_zero hX.symm
  · rw [valuation_X, ← exp_zero, exp_lt_exp]
    exact neg_one_lt_zero

/-- The valuation of Laurent series is discrete: a series of valuation less than one has valuation
at most that of `X`. -/
theorem valuation_le_of_lt_one {f : K⸨X⸩} (h : Valued.v f < (1 : ℤᵐ⁰)) :
    Valued.v f ≤ (exp (-1 : ℤ) : ℤᵐ⁰) := by
  by_cases h0 : Valued.v f = (0 : ℤᵐ⁰)
  · rw [h0]
    exact zero_le
  · rw [← exp_log h0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]
    exact Int.le_sub_one_of_lt h

/-- The variable `X` is not an `n`-th power modulo `X ^ 2` for `n ≥ 2`: the difference of `X` and
an `n`-th power has valuation at least that of `X`. -/
theorem le_valuation_X_sub_pow {n : ℕ} (hn : 2 ≤ n) (y : K⸨X⸩) :
    (exp (-1 : ℤ) : ℤᵐ⁰) ≤ Valued.v (((PowerSeries.X : K⟦X⟧) : K⸨X⸩) - y ^ n) := by
  by_contra hlt
  rw [not_le, ← valuation_X K] at hlt
  have hy : Valued.v (y ^ n) = Valued.v ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
    have h := Valuation.map_sub_eq_of_lt_left (v := (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰)) hlt
    rwa [sub_sub_cancel] at h
  rw [valuation_X, map_pow] at hy
  have h0 : Valued.v y ≠ (0 : ℤᵐ⁰) := by
    intro h0
    rw [h0, zero_pow (by omega)] at hy
    exact exp_ne_zero hy.symm
  rw [← exp_log h0, ← exp_nsmul, exp_inj, nsmul_eq_mul] at hy
  have hdvd : (n : ℤ) ∣ 1 := ⟨-log (Valued.v y), by rw [mul_neg, hy, neg_neg]⟩
  have h1 : (n : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  omega

end Field

/-- The field of Laurent series over `𝔽_p` has characteristic `p`. -/
theorem natCast_self_eq_zero (p : ℕ) [Fact p.Prime] : ((p : ℕ) : (ZMod p)⸨X⸩) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (ZMod p)⸨X⸩), CharP.cast_eq_zero, map_zero]

/-- Over `𝔽_p`, every power series is a `p`-th power modulo `X`: a Laurent series of valuation at
most one is the sum of the `p`-th power of one and the product of `X` with another. -/
theorem exists_eq_pow_add_X_mul (p : ℕ) [Fact p.Prime] {x : (ZMod p)⸨X⸩}
    (hx : Valued.v x ≤ (1 : ℤᵐ⁰)) :
    ∃ y c : (ZMod p)⸨X⸩, Valued.v y ≤ (1 : ℤᵐ⁰) ∧ Valued.v c ≤ (1 : ℤᵐ⁰) ∧
      x = y ^ p + ((PowerSeries.X : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) * c := by
  obtain ⟨F, rfl⟩ := (val_le_one_iff_eq_coe (ZMod p) x).1 hx
  refine ⟨((PowerSeries.C (PowerSeries.constantCoeff F) : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩),
    ((PowerSeries.mk fun n => PowerSeries.coeff (n + 1) F : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩),
    (val_le_one_iff_eq_coe (ZMod p) _).2 ⟨_, rfl⟩,
    (val_le_one_iff_eq_coe (ZMod p) _).2 ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_pow, ← map_pow, ZMod.pow_card, ← PowerSeries.coe_mul,
    ← PowerSeries.coe_add, add_comm]
  exact congrArg _ F.eq_X_mul_shift_add_const

end LaurentSeriesField
