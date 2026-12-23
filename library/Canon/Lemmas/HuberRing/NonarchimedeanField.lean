import Canon.Topology.Algebra.HuberRing
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Nonarchimedean fields as Tate rings

A field `K` with a nontrivial norm is a topological ring whose power-bounded elements are the
closed unit ball and whose pseudo-uniformizers are the nonzero elements of norm less than one. If
the norm is ultrametric, the closed unit ball is a ring of definition, adic for the ideal generated
by any pseudo-uniformizer, so `K` is a uniform Tate ring; the closed unit ball is integrally closed
in `K`, so `K` with its closed unit ball is a Huber pair. If `K` is complete, every filter that is
Cauchy for the additive group structure converges. Every element of `K` is power-bounded or has a
topologically nilpotent inverse.

These are the inputs for the examples of perfectoid Tate rings: `ℂ_p`, and the completed algebraic
closure of `𝔽_p((t))`.
-/

open Filter Topology

namespace NonarchimedeanField

variable {K : Type*} [NontriviallyNormedField K]

/-- The closed unit ball of a normed field is bounded: for every neighbourhood `U` of `0`, a small
ball multiplies it into `U`. -/
theorem isBounded_closedBall : TopologicalRing.IsBounded (Metric.closedBall (0 : K) 1) := by
  intro U hU
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, fun v hv s hs => hU' ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [mem_closedBall_zero_iff] at hs
  calc ‖v * s‖ = ‖v‖ * ‖s‖ := norm_mul _ _
    _ ≤ ‖v‖ * 1 := by gcongr
    _ < ε := by rwa [mul_one]

/-- In a nontrivially normed field, an element is power-bounded exactly when its norm is at most
one. -/
theorem mem_powerBounded_iff {x : K} : x ∈ powerBounded K ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro (hx : TopologicalRing.IsBounded _)
    by_contra h
    obtain ⟨V, hV, hVU⟩ := hx (Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨v, hv0, hvδ⟩ := NormedField.exists_norm_lt K hδ
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖v‖) (not_le.1 h)
    have := hVU v (hδV (mem_ball_zero_iff.2 hvδ)) (x ^ n) ⟨n, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ hv0] at hn
    linarith [mul_comm ‖v‖ (‖x‖ ^ n)]
  · intro hx
    show TopologicalRing.IsBounded _
    intro U hU
    obtain ⟨V, hV, hVU⟩ := isBounded_closedBall U hU
    refine ⟨V, hV, fun v hv s hs => hVU v hv s ?_⟩
    obtain ⟨n, rfl⟩ := hs
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx

/-- In a nontrivially normed field, the pseudo-uniformizers are the nonzero elements of norm less
than one. -/
theorem isPseudoUniformizer_iff {ϖ : K} : IsPseudoUniformizer ϖ ↔ ϖ ≠ 0 ∧ ‖ϖ‖ < 1 := by
  constructor
  · rintro ⟨hu, hn⟩
    refine ⟨hu.ne_zero, ?_⟩
    have hev : ∀ᶠ n in atTop, ϖ ^ n ∈ Metric.ball (0 : K) 1 :=
      hn (Metric.ball_mem_nhds (0 : K) one_pos)
    obtain ⟨n, hn⟩ := hev.exists
    rw [mem_ball_zero_iff, norm_pow] at hn
    by_contra h
    exact (one_le_pow₀ (not_lt.1 h)).not_gt hn
  · rintro ⟨h0, h1⟩
    exact ⟨h0.isUnit, tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1⟩

/-- In a nontrivially normed field, if `y ^ p = ϖ ^ p * c` with `ϖ ≠ 0`, `p ≠ 0` and `c`
power-bounded, then `y = ϖ * d` with `d` power-bounded: Frobenius from the unit ball modulo `ϖ` to
the unit ball modulo `ϖ ^ p` is one-to-one. -/
theorem exists_powerBounded_eq_mul_of_pow_eq {ϖ y c : K} {p : ℕ} (hp : p ≠ 0) (h0 : ϖ ≠ 0)
    (hc : c ∈ powerBounded K) (h : y ^ p = ϖ ^ p * c) : ∃ d ∈ powerBounded K, y = ϖ * d := by
  have hle : ‖y‖ ^ p ≤ ‖ϖ‖ ^ p := by
    rw [← norm_pow, h, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (mem_powerBounded_iff.1 hc)
  have hle' : ‖y‖ ≤ ‖ϖ‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp).1 hle
  refine ⟨y / ϖ, mem_powerBounded_iff.2 ?_, (mul_div_cancel₀ _ h0).symm⟩
  rw [norm_div]
  exact div_le_one_of_le₀ hle' (norm_nonneg _)

/-- In a nontrivially normed field, every element is power-bounded or has a topologically
nilpotent inverse. -/
theorem isPowerBounded_or_exists_isTopologicallyNilpotent (x : K) :
    IsPowerBounded x ∨ ∃ y, x * y = 1 ∧ IsTopologicallyNilpotent y := by
  by_cases hx : ‖x‖ ≤ 1
  · exact Or.inl (mem_powerBounded_iff.2 hx)
  · have hx1 : 1 < ‖x‖ := not_le.1 hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx1)
    refine Or.inr ⟨x⁻¹, mul_inv_cancel₀ hx0, ?_⟩
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx1

/-- A nontrivially normed field has a pseudo-uniformizer. -/
theorem exists_isPseudoUniformizer : ∃ ϖ : K, IsPseudoUniformizer ϖ := by
  obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one K
  exact ⟨ϖ, isPseudoUniformizer_iff.2 ⟨norm_pos_iff.1 h0, h1⟩⟩

section Ultrametric

variable [IsUltrametricDist K]

variable (K) in
/-- The closed unit ball of a nonarchimedean field, as a subring. -/
def unitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp only [Set.mem_ofPred_eq, norm_one, le_refl]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero, zero_le_one]
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, norm_neg] using ha

/-- Membership in the closed unit ball. -/
theorem mem_unitBall_iff {x : K} : x ∈ unitBall K ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- In the closed unit ball, the ideal generated by a nonzero `a` consists of the elements of norm
at most `‖a‖`. -/
theorem mem_span_singleton_iff {a : unitBall K} (ha : (a : K) ≠ 0) (x : unitBall K) :
    x ∈ Ideal.span {a} ↔ ‖(x : K)‖ ≤ ‖(a : K)‖ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_unitBall_iff.1 c.2)
  · intro h
    refine ⟨⟨(x : K) / a, mem_unitBall_iff.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    · simp only [Subring.coe_mul, div_mul_cancel₀ _ ha]

/-- In the closed unit ball, the `n`-th power of the ideal generated by a nonzero `a` consists of
the elements of norm at most `‖a‖ ^ n`. -/
theorem mem_span_singleton_pow_iff {a : unitBall K} (ha : (a : K) ≠ 0) (n : ℕ)
    (x : unitBall K) : x ∈ Ideal.span {a} ^ n ↔ ‖(x : K)‖ ≤ ‖(a : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow,
    mem_span_singleton_iff (by simpa only [SubmonoidClass.coe_pow] using pow_ne_zero n ha),
    SubmonoidClass.coe_pow, norm_pow]

/-- The closed unit ball of a nonarchimedean field is open. -/
theorem isOpen_unitBall : IsOpen (unitBall K : Set K) := by
  have h := IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero
  convert h using 1
  ext; simp only [SetLike.mem_coe, mem_unitBall_iff, Metric.mem_closedBall,
    dist_zero_right]

/-- The subspace topology of the closed unit ball is adic for the ideal generated by any nonzero
element of norm less than one. -/
theorem isAdic_span_singleton {a : unitBall K} (ha : (a : K) ≠ 0) (ha1 : ‖(a : K)‖ < 1) :
    IsAdic (Ideal.span {a}) := by
  have hpos : 0 < ‖(a : K)‖ := norm_pos_iff.2 ha
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {a} ^ n : Ideal (unitBall K)) : Set (unitBall K)) =
        Subtype.val ⁻¹' Metric.closedBall 0 (‖(a : K)‖ ^ n) := by
      ext x; simp only [SetLike.mem_coe, mem_span_singleton_pow_iff ha, Set.mem_preimage,
        Metric.mem_closedBall, dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos hpos n).ne').preimage
      continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    refine ⟨n, fun x hx => hus (hεu ?_)⟩
    rw [SetLike.mem_coe, mem_span_singleton_pow_iff ha] at hx
    simpa only [ZeroMemClass.coe_zero, Metric.mem_ball, dist_zero_right] using hx.trans_lt hn

/-- A nonarchimedean field is a Huber ring: the closed unit ball is a ring of definition. -/
theorem isHuberRing : IsHuberRing K where
  exists_isRingOfDefinition := by
    obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one K
    have ha : ((⟨ϖ, h1.le⟩ : unitBall K) : K) ≠ 0 := norm_pos_iff.1 h0
    exact ⟨unitBall K, isOpen_unitBall, _, Submodule.fg_span_singleton _,
      isAdic_span_singleton ha h1⟩

/-- A nonarchimedean field is a Tate ring. -/
theorem isTateRing : IsTateRing K :=
  { isHuberRing with exists_isPseudoUniformizer := exists_isPseudoUniformizer }

/-- A nonarchimedean field is a uniform Huber ring: its power-bounded elements form the closed
unit ball, which is bounded. -/
theorem isUniformHuberRing : IsUniformHuberRing K :=
  { isHuberRing with
    isBounded_powerBounded := by
      have h : powerBounded K = Metric.closedBall (0 : K) 1 := by
        ext x; rw [mem_powerBounded_iff, mem_closedBall_zero_iff]
      rw [h]; exact isBounded_closedBall }

/-- The closed unit ball of a nonarchimedean field is integrally closed in the field. -/
theorem isIntegrallyClosedIn_unitBall : IsIntegrallyClosedIn (unitBall K) K := by
  have hint : Valuation.Integers (NormedField.valuation (K := K)) (unitBall K) :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun x => by
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        exact x.2
      exists_of_le_one := fun {r} hr => by
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at hr
        exact ⟨⟨r, hr⟩, rfl⟩ }
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
  have h : NormedField.valuation x ≤ 1 := hint.mem_of_integral hx
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at h
  exact ⟨⟨x, h⟩, rfl⟩

variable (K) in
/-- A nonarchimedean field with its closed unit ball as ring of integral elements, as a Huber
pair. -/
def huberPair : HuberPair K where
  isHuberRing := isHuberRing
  plus := unitBall K
  isRingOfIntegralElements :=
    ⟨isOpen_unitBall, isIntegrallyClosedIn_unitBall, fun _ hx => mem_powerBounded_iff.2 hx⟩

end Ultrametric

/-- In a complete normed field, a filter that is Cauchy for the additive group structure (it
contains, for every neighbourhood `V` of `0`, a set whose differences lie in `V`) converges. -/
theorem exists_le_nhds_of_cauchy [CompleteSpace K] (F : Filter K) (hF : F.NeBot)
    (hC : ∀ V ∈ 𝓝 (0 : K), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) : ∃ a, F ≤ 𝓝 a :=
  CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hF, fun ε hε => by
    obtain ⟨S, hS, hSS⟩ := hC _ (Metric.ball_mem_nhds 0 hε)
    exact ⟨S, hS, fun x hx y hy => by
      simpa only [dist_eq_norm, mem_ball_zero_iff] using hSS x hx y hy⟩⟩)

end NonarchimedeanField
