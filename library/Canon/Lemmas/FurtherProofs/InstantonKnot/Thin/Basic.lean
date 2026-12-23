/-
Thin closed subsets of a Riemannian manifold, and operators of first order off such a set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# Thin sets

A closed subset of a Riemannian manifold is thin if smooth functions which vanish near it are one
off sets of small volume, with derivatives bounded in the mean square.  Curves in a manifold of
dimension three are thin.
Bounded solutions of an equation of first order off a thin set are weak solutions everywhere.

## Main definitions

* `FurtherProofs.InstantonKnot.IsThin T S`: the closed set `S` is thin.
* `FurtherProofs.InstantonKnot.MetricBundle.symbolOperator`: the operator of first order with a
  given symbol, on sections which need not be smooth everywhere.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.exists_cutoff`: functions which vanish near a thin set and
  are close to one, with small derivatives, in the mean.
* `FurtherProofs.InstantonKnot.IsThin.measure_eq_zero`: thin sets are null sets.
* `FurtherProofs.InstantonKnot.IsThin.dense_compl`: the complement is dense.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_smul_of_eventually`: a section which is
  smooth off a set, times a function which vanishes near the set.
* `FurtherProofs.InstantonKnot.MetricBundle.iterate_symbolOperator_congr`: the iterates of the
  operator at a point depend on the section near the point.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isSmoothAt_iterate`: they are smooth where the
  section is smooth.
-/

open Set MeasureTheory Manifold Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {S : Set M}

section Thin

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The closed set `S` is thin: there are smooth functions which vanish near `S` and are one off
sets of volume as small as one likes, with derivatives bounded in the mean square. -/
structure IsThin (T : MetricFrame I M n) (S : Set M) : Prop where
  isClosed : IsClosed S
  exists_bound : ∃ C : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧
    (∀ x, η x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ S, η x = 0) ∧
    T.volume (tsupport fun x => 1 - η x) ≤ ε ∧
    ∀ i, ∫⁻ x, ‖frameDeriv T.frame i η x‖ₑ ^ 2 ∂T.volume ≤ C

/-- There are smooth functions which vanish near a thin set, whose differences from one and whose
derivatives have integrals as small as one likes. -/
theorem IsThin.exists_cutoff (hS : IsThin T S) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ S, η x = 0) ∧
      ∫⁻ x, ‖1 - η x‖ₑ ∂T.volume ≤ ε ∧ ∀ i, ∫⁻ x, ‖frameDeriv T.frame i η x‖ₑ ∂T.volume ≤ ε := by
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
    have h6 : ∀ x, ‖frameDeriv T.frame i η x‖ₑ ≤
        s * ‖frameDeriv T.frame i η x‖ₑ ^ 2 + (s : ℝ≥0∞)⁻¹ * K.indicator 1 x := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
        rcases le_total ‖frameDeriv T.frame i η x‖ₑ (s : ℝ≥0∞)⁻¹ with h | h
        · exact h.trans le_add_self
        · refine le_trans ?_ le_self_add
          rw [sq, ← mul_assoc]
          exact le_mul_of_one_le_left' (hs'.ge.trans (mul_le_mul_right h _))
      · have h7 : η =ᶠ[𝓝 x] fun _ => 1 :=
          (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => (sub_eq_zero.1 hy).symm
        have h8 : frameDeriv T.frame i η x = 0 := by
          rw [frameDeriv, h7.mfderiv_eq, mfderiv_const]
          rfl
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
theorem IsThin.dense_compl [BoundarylessManifold I M] (hS : IsThin T S) : Dense Sᶜ :=
  T.volume.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero)

end Thin

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {γ : Fin n → V →L[ℝ] V} {u v : M → V} {x : M}

/-- The operator of first order with the symbol `γ`. -/
def symbolOperator (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] V) (u : M → V) (x : M) : V :=
  symbolMap γ (F.gradient u x)

theorem symbolOperator_apply (u : M → V) (x : M) :
    F.symbolOperator γ u x = ∑ i, γ i (F.deriv i u x) := symbolMap_apply γ _

/-- The iterates of the operator at a point depend on the section near the point. -/
theorem iterate_symbolOperator_congr (h : u =ᶠ[𝓝 x] v) (l : ℕ) :
    (F.symbolOperator γ)^[l] u =ᶠ[𝓝 x] (F.symbolOperator γ)^[l] v := by
  induction l generalizing u v with
  | zero => exact h
  | succ l ih =>
    refine ih (h.eventuallyEq_nhds.mono fun y hy => ?_)
    simp only [symbolOperator_apply, deriv_congr_of_eventuallyEq hy]

variable [FiniteDimensional ℝ V]

/-- A section which is smooth off a set, times a smooth function which vanishes near the set. -/
theorem isSmooth_smul_of_eventually {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η)
    (h0 : ∀ᶠ x in 𝓝ˢ S, η x = 0) (hu : ∀ x ∉ S, F.IsSmoothAt u x) :
    F.IsSmooth fun x => η x • u x := by
  refine isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ S
  · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [nhds_le_nhdsSet hx h0] with y hy
    rw [hy, zero_smul, Pi.zero_apply]
  · exact .smul hη.contMDiffAt (hu x hx)

variable [CompleteSpace E]

/-- An operator with a parallel symbol keeps smoothness at a point. -/
theorem _root_.FurtherProofs.InstantonKnot.IsParallelSymbol.isSmoothAt_symbolOperator
    (h : IsParallelSymbol F F γ) (hu : F.IsSmoothAt u x) :
    F.IsSmoothAt (F.symbolOperator γ u) x :=
  (isParallelSymbol_iff.1 h).isSmoothAt hu.gradient

/-- The iterates of the operator are smooth where the section is smooth. -/
theorem _root_.FurtherProofs.InstantonKnot.IsParallelSymbol.isSmoothAt_iterate
    (h : IsParallelSymbol F F γ) (hu : F.IsSmoothAt u x) (l : ℕ) :
    F.IsSmoothAt ((F.symbolOperator γ)^[l] u) x := by
  induction l generalizing u with
  | zero => exact hu
  | succ l ih => exact ih (h.isSmoothAt_symbolOperator hu)

end MetricBundle

end FurtherProofs.InstantonKnot
