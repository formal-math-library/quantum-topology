/-
Thin closed subsets of a Riemannian orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume

/-!
# Thin sets of an orbifold

A closed subset of a Riemannian orbifold is thin if smooth functions on the orbifold which vanish
near it are one off sets of small volume, with derivatives bounded in the mean square.  Nothing is
asked of the manifold over the orbifold, which need not be compact.

## Main definition

* `FurtherProofs.Orbifold.IsThin T S`: the closed set `S` is thin.

## Main results

* `FurtherProofs.Orbifold.IsThin.exists_cutoff`: functions which vanish near a thin set and are
  close to one, with small derivatives, in the mean.
* `FurtherProofs.Orbifold.IsThin.measure_eq_zero`: thin sets are null sets.
* `FurtherProofs.Orbifold.IsThin.dense_compl`: the complement is dense.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {T : MetricFrame I X n} {S : Set X}

/-- The closed set `S` is thin: there are smooth functions which vanish near `S` and are one off
sets of volume as small as one likes, with derivatives bounded in the mean square. -/
structure IsThin (T : MetricFrame I X n) (S : Set X) : Prop where
  isClosed : IsClosed S
  exists_bound : ∃ C : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : X → ℝ, IsSmoothFunction I η ∧
    (∀ x, η x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ S, η x = 0) ∧
    T.volume (tsupport fun x => 1 - η x) ≤ ε ∧ ∀ i, ∫⁻ x, ‖T.frameDeriv i η x‖ₑ ^ 2 ∂T.volume ≤ C

/-- There are smooth functions which vanish near a thin set, whose differences from one and whose
derivatives have integrals as small as one likes. -/
theorem IsThin.exists_cutoff (hS : IsThin T S) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ η : X → ℝ, IsSmoothFunction I η ∧ (∀ x, η x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ S, η x = 0) ∧
      ∫⁻ x, ‖1 - η x‖ₑ ∂T.volume ≤ ε ∧ ∀ i, ∫⁻ x, ‖T.frameDeriv i η x‖ₑ ∂T.volume ≤ ε := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨a, ha, haε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have ha0 : 0 < a := by exact_mod_cast ha
  obtain ⟨s, hs, hsC⟩ : ∃ s : ℝ≥0, 0 < s ∧ s * C ≤ a / 2 := by
    refine ⟨a / 2 / (C + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by gcongr; exact le_self_add)
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := hC (min a (s * (a / 2) : ℝ≥0))
    (lt_min ha (by exact_mod_cast (by positivity : 0 < s * (a / 2))))
  set K := tsupport fun x => 1 - η x
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  refine ⟨η, h1, h2, h3, ?_, fun i => ?_⟩
  · refine (lintegral_mono fun x => ?_).trans
      ((lintegral_indicator_one hK).trans_le (h4.trans ((min_le_left _ _).trans haε.le)))
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Pi.one_apply, ← ofReal_norm, ENNReal.ofReal_le_one,
        Real.norm_of_nonneg (sub_nonneg.2 (h2 x).2)]
      exact sub_le_self _ (h2 x).1
    · have h6 : 1 - η x = 0 := (notMem_tsupport_iff_eventuallyEq.1 hx).self_of_nhds
      simp [h6]
  · have hs' : (s : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hs.ne') ENNReal.coe_ne_top
    have h6 : ∀ x, ‖T.frameDeriv i η x‖ₑ ≤
        s * ‖T.frameDeriv i η x‖ₑ ^ 2 + (s : ℝ≥0∞)⁻¹ * K.indicator 1 x := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
        rcases le_total ‖T.frameDeriv i η x‖ₑ (s : ℝ≥0∞)⁻¹ with h | h
        · exact h.trans le_add_self
        · refine le_trans ?_ le_self_add
          rw [sq, ← mul_assoc]
          exact le_mul_of_one_le_left' (hs'.ge.trans (mul_le_mul_right h _))
      · have h7 : η =ᶠ[𝓝 x] fun _ => 1 :=
          (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => (sub_eq_zero.1 hy).symm
        have h8 : T.frameDeriv i η x = 0 :=
          (T.frameDeriv_congr i h7).trans (T.frameDeriv_fun_const i 1 x)
        simp [h8]
    refine (lintegral_mono h6).trans ?_
    rw [lintegral_add_right _ ((measurable_one.indicator hK).const_mul _),
      lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul _
        (measurable_one.indicator hK), lintegral_indicator_one hK]
    refine le_trans (add_le_add (mul_le_mul_right (h5 i) _)
      (mul_le_mul_right (h4.trans (min_le_right _ _)) _)) (le_trans ?_ haε.le)
    rw [ENNReal.coe_mul, ← mul_assoc (s : ℝ≥0∞)⁻¹, mul_comm (s : ℝ≥0∞)⁻¹, hs', one_mul]
    exact_mod_cast (add_le_add_left hsC (a / 2)).trans_eq (add_halves a)

/-- Thin sets are null sets. -/
theorem IsThin.measure_eq_zero (hS : IsThin T S) : T.volume S = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨η, -, -, h0, h1, -⟩ := hS.exists_cutoff ε (by exact_mod_cast hε)
  rw [zero_add]
  refine le_trans ?_ h1
  rw [← setLIntegral_one]
  refine (setLIntegral_congr_fun hS.isClosed.measurableSet fun x hx => ?_).trans_le
    (setLIntegral_le_lintegral S _)
  simp [h0.self_of_nhdsSet x hx]

/-- The complement of a thin set is dense. -/
theorem IsThin.dense_compl [I.Boundaryless] (hS : IsThin T S) : Dense Sᶜ :=
  T.volume.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero)

end FurtherProofs.Orbifold
