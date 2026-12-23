import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Topology and measure of the upper half-space

The hyperbolic distance of `Hyperbolic.UpperHalfSpace` induces the topology of `ℂ × ℝ`:

* `Hyperbolic.UpperHalfSpace.coords`, `homeomorphSubtype`, `isOpenEmbedding_coords`: the coordinate
  map is a homeomorphism onto the open subset `{(z, t) | 0 < t}` of `ℂ × ℝ`;
* instances `ProperSpace`, `SecondCountableTopology`, `IsFiniteMeasureOnCompacts`;
* `volume_eq_lintegral`: the hyperbolic volume of a measurable set is the integral of `1 / t³` over
  its image in `ℂ × ℝ`;
* `cosh_dist`, `sinh_half_dist`, `abs_log_t_sub_log_t_le`, `dist_coords_le`: formulas and estimates
  for the hyperbolic distance.
-/

open ComplexConjugate Real MeasureTheory Topology

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The coordinates `(z, t)` of a point of the upper half-space. -/
def coords (p : UpperHalfSpace) : ℂ × ℝ :=
  (p.z, p.t)

/-- The first coordinate. -/
@[simp] theorem coords_fst (p : UpperHalfSpace) : (coords p).1 = p.z := rfl

/-- The second coordinate. -/
@[simp] theorem coords_snd (p : UpperHalfSpace) : (coords p).2 = p.t := rfl

/-- A point is determined by its coordinates. -/
theorem coords_injective : Function.Injective coords := fun _ _ h =>
  ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The coordinates take exactly the values with positive height. -/
theorem range_coords : Set.range coords = {q : ℂ × ℝ | 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact p.t_pos
  · intro hq
    exact ⟨mk q.1 q.2 hq, rfl⟩

/-- The distance of the upper half-space is the hyperbolic distance. -/
theorem dist_eq (p q : UpperHalfSpace) :
    dist p q = 2 * arsinh (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * √(p.t * q.t))) :=
  rfl

/-- The hyperbolic sine of half the distance. -/
theorem sinh_half_dist (p q : UpperHalfSpace) :
    sinh (dist p q / 2) = √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * √(p.t * q.t)) := by
  rw [dist_eq, mul_div_cancel_left₀ _ two_ne_zero, sinh_arsinh]

/-- The hyperbolic cosine of the distance. -/
theorem cosh_dist (p q : UpperHalfSpace) :
    cosh (dist p q) = 1 + (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) := by
  have hp := p.t_pos
  have hq := q.t_pos
  have h := Complex.normSq_nonneg (p.z - q.z)
  have : dist p q = 2 * (dist p q / 2) := by ring
  rw [this, cosh_two_mul, cosh_sq', sinh_half_dist, div_pow, Real.sq_sqrt (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The hyperbolic distance bounds the distance between the logarithms of the heights. -/
theorem abs_log_t_sub_log_t_le (p q : UpperHalfSpace) : |log p.t - log q.t| ≤ dist p q := by
  have hp := p.t_pos
  have hq := q.t_pos
  rw [← abs_of_nonneg (dist_nonneg : 0 ≤ dist p q), ← Real.cosh_le_cosh, cosh_dist,
    ← Real.log_div hp.ne' hq.ne', Real.cosh_log (div_pos hp hq)]
  have h := Complex.normSq_nonneg (p.z - q.z)
  have h1 : (p.t / q.t + (p.t / q.t)⁻¹) / 2 = 1 + (p.t - q.t) ^ 2 / (2 * p.t * q.t) := by
    field_simp
    ring
  rw [h1]
  gcongr
  linarith

/-- The heights of two points differ at most by the factor `exp (dist p q)`. -/
theorem t_le_mul_exp_dist (p q : UpperHalfSpace) : p.t ≤ q.t * exp (dist p q) := by
  have hp := p.t_pos
  have hq := q.t_pos
  have h := (abs_le.mp (abs_log_t_sub_log_t_le p q)).2
  have h2 : log p.t ≤ log (q.t * exp (dist p q)) := by
    rw [Real.log_mul hq.ne' (exp_pos _).ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff hp (by positivity)).mp h2

/-- The Euclidean distance of two points is bounded in terms of their hyperbolic distance. -/
theorem eucl_le (p q : UpperHalfSpace) :
    √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) ≤ q.t * (exp (dist p q) - 1) := by
  have hp := p.t_pos
  have hq := q.t_pos
  have hs := sinh_half_dist p q
  have hpos : 0 < 2 * √(p.t * q.t) := by
    have := Real.sqrt_pos.mpr (mul_pos hp hq)
    positivity
  rw [eq_div_iff hpos.ne'] at hs
  rw [← hs]
  have h1 : √(p.t * q.t) ≤ q.t * exp (dist p q / 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have := t_le_mul_exp_dist p q
    calc p.t * q.t ≤ (q.t * exp (dist p q)) * q.t := by gcongr
      _ = (q.t * exp (dist p q / 2)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : 0 ≤ sinh (dist p q / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
  calc sinh (dist p q / 2) * (2 * √(p.t * q.t))
      ≤ sinh (dist p q / 2) * (2 * (q.t * exp (dist p q / 2))) := by gcongr
    _ = q.t * (exp (dist p q) - 1) := by
        rw [Real.sinh_eq]
        have : exp (dist p q) = exp (dist p q / 2) * exp (dist p q / 2) := by
          rw [← Real.exp_add]; ring_nf
        have h3 : exp (-(dist p q / 2)) * exp (dist p q / 2) = 1 := by
          rw [← Real.exp_add]; simp
        rw [this]
        linear_combination (-q.t) * h3

/-- The coordinates are continuous for the hyperbolic distance. -/
theorem continuous_coords : Continuous coords := by
  rw [Metric.continuous_iff]
  intro q ε hε
  have hq := q.t_pos
  refine ⟨log (1 + ε / q.t), Real.log_pos (by
    have : 0 < ε / q.t := div_pos hε hq
    linarith), fun p hp => ?_⟩
  have h1 := eucl_le p q
  have h2 : q.t * (exp (dist p q) - 1) < ε := by
    have : exp (dist p q) < 1 + ε / q.t := by
      rwa [← Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : exp (dist p q) - 1 < ε / q.t := by linarith
    calc q.t * (exp (dist p q) - 1) < q.t * (ε / q.t) := by gcongr
      _ = ε := by field_simp
  have hz : dist p.z q.z ≤ √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    rw [Complex.dist_eq, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.t - q.t)])
  have ht : dist p.t q.t ≤ √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    rw [Real.dist_eq, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [Complex.normSq_nonneg (p.z - q.z)])
  rw [Prod.dist_eq]
  exact max_lt (by simpa using lt_of_le_of_lt hz (lt_of_le_of_lt h1 h2))
    (by simpa using lt_of_le_of_lt ht (lt_of_le_of_lt h1 h2))

/-- The coordinates identify the upper half-space, with the topology of the hyperbolic distance,
with the open subset `{(z, t) | 0 < t}` of `ℂ × ℝ`. -/
def homeomorphSubtype : UpperHalfSpace ≃ₜ {q : ℂ × ℝ // 0 < q.2} where
  toFun p := ⟨coords p, p.t_pos⟩
  invFun q := mk q.1.1 q.1.2 q.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coords.subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuous_dist]
    have hne : ∀ x : {q : ℂ × ℝ // 0 < q.2} × {q : ℂ × ℝ // 0 < q.2},
        2 * √(x.1.1.2 * x.2.1.2) ≠ 0 := fun x => by
      have := Real.sqrt_pos.mpr (mul_pos x.1.2 x.2.2)
      positivity
    change Continuous fun x : {q : ℂ × ℝ // 0 < q.2} × {q : ℂ × ℝ // 0 < q.2} =>
      2 * arsinh (√(Complex.normSq (x.1.1.1 - x.2.1.1) + (x.1.1.2 - x.2.1.2) ^ 2) /
        (2 * √(x.1.1.2 * x.2.1.2)))
    refine continuous_const.mul (Real.continuous_arsinh.comp (Continuous.div ?_ ?_ hne))
    · fun_prop
    · fun_prop

/-- The coordinate map is an open embedding of the upper half-space into `ℂ × ℝ`. -/
theorem isOpenEmbedding_coords : IsOpenEmbedding coords := by
  have h : IsOpen {q : ℂ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  exact h.isOpenEmbedding_subtypeVal.comp homeomorphSubtype.isOpenEmbedding

/-- The distance of the coordinates in `ℂ × ℝ` is bounded in terms of the hyperbolic distance. -/
theorem dist_coords_le (p q : UpperHalfSpace) :
    dist (coords p) (coords q) ≤ q.t * (exp (dist p q) - 1) := by
  have h1 := eucl_le p q
  have hz : dist p.z q.z ≤ √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    rw [Complex.dist_eq, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.t - q.t)])
  have ht : dist p.t q.t ≤ √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    rw [Real.dist_eq, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [Complex.normSq_nonneg (p.z - q.z)])
  rw [Prod.dist_eq]
  exact max_le (hz.trans h1) (ht.trans h1)

/-- Closed balls of the hyperbolic distance are compact. -/
instance : ProperSpace UpperHalfSpace := by
  refine ⟨fun q r => ?_⟩
  have hq := q.t_pos
  set K : Set (ℂ × ℝ) := Metric.closedBall (coords q) (q.t * (exp r - 1)) ∩
    {x | q.t * exp (-r) ≤ x.2} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hKr : K ⊆ Set.range coords := by
    rw [range_coords]
    intro x hx
    have h0 : 0 < q.t * exp (-r) := by positivity
    exact lt_of_lt_of_le h0 hx.2
  have hpre : IsCompact (coords ⁻¹' K) :=
    (isOpenEmbedding_coords.isInducing.isCompact_preimage_iff hKr).mpr hKc
  refine hpre.of_isClosed_subset Metric.isClosed_closedBall fun p hp => ?_
  rw [Metric.mem_closedBall] at hp
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall]
    refine (dist_coords_le p q).trans ?_
    gcongr
  · have h1 := t_le_mul_exp_dist q p
    rw [dist_comm] at h1
    have h2 : q.t ≤ p.t * exp r := h1.trans (by gcongr; exact p.t_pos.le)
    change q.t * exp (-r) ≤ p.t
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos r)]
    exact h2

/-- The upper half-space is second countable. -/
instance : SecondCountableTopology UpperHalfSpace :=
  homeomorphSubtype.secondCountableTopology

/-- The coordinate map is a measurable embedding. -/
theorem measurableEmbedding_coords : MeasurableEmbedding coords :=
  isOpenEmbedding_coords.measurableEmbedding

/-- The hyperbolic volume of a set is the integral of `1 / t³` over its image in `ℂ × ℝ`. -/
theorem volume_eq_withDensity (s : Set UpperHalfSpace) :
    volume s = ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3))
      (coords '' s) :=
  measurableEmbedding_coords.comap_apply _ s

/-- The hyperbolic volume of a measurable set is the integral of `1 / t³` over its image in
`ℂ × ℝ`. -/
theorem volume_eq_lintegral {s : Set UpperHalfSpace} (hs : MeasurableSet s) :
    volume s = ∫⁻ q in coords '' s, ENNReal.ofReal (1 / q.2 ^ 3) := by
  rw [volume_eq_withDensity, withDensity_apply _ (measurableEmbedding_coords.measurableSet_image.mpr hs)]

/-- Compact sets have finite hyperbolic volume. -/
instance : IsFiniteMeasureOnCompacts (volume : Measure UpperHalfSpace) := by
  refine ⟨fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
    (continuous_snd.comp continuous_coords).continuousOn
  have hqt := q.t_pos
  have hKm : MeasurableSet K := hK.measurableSet
  rw [volume_eq_lintegral hKm]
  have hc : IsCompact (coords '' K) := hK.image continuous_coords
  calc ∫⁻ x in coords '' K, ENNReal.ofReal (1 / x.2 ^ 3)
      ≤ ∫⁻ _x in coords '' K, ENNReal.ofReal (1 / q.t ^ 3) := by
        refine setLIntegral_mono' hc.measurableSet fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := hx
        have h1 : q.t ≤ p.t := hmin hp
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [coords_snd]
        gcongr
    _ = ENNReal.ofReal (1 / q.t ^ 3) * volume (coords '' K) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

end UpperHalfSpace

end Hyperbolic
