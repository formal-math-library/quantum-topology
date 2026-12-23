/-
Slice terms whose second variation is bounded by the exterior derivative.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SecondVariation

/-!
# Bounds of the second variation

A twisted one-form on a manifold with a product end restricts to the slices of the end.  The second
variation at `0` of a slice term on the slices of the first unit of time may be bounded by the
exterior derivative of the form on the part of the manifold up to this time.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.HasVariationBound he τ R j S C`: the bound.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.hasVariationBound_sum`: sums of terms.
* `FurtherProofs.PropertyP.SliceTerm.HasVariationBound.abs_integral_le`: integrals with weights.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (exists_contDiff_eventuallyEq_id)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function with values in an open set of times which is the time near one of them. -/
private theorem exists_contDiff_eventuallyEq_id {S : Set ℝ} (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, φ s ∈ S) ∧ φ =ᶠ[𝓝 t] id := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS t ht
  let χ : ContDiffBump t := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun s => t + χ s * (s - t), contDiff_const.add (χ.contDiff.mul (by fun_prop)),
    fun s => hεS ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
    rcases lt_or_ge (dist s t) (ε / 2) with h | h
    · rw [Real.dist_eq] at h
      nlinarith [χ.le_one (x := s), abs_nonneg (s - t), χ.nonneg (x := s)]
    · rw [χ.zero_of_le_dist h, zero_mul]
      exact hε
  · filter_upwards [χ.eventuallyEq_one] with s hs
    rw [hs, Pi.one_apply, one_mul, add_sub_cancel, id]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

variable (he τ R j) in
/-- The second variation of `S` on the slices of the first unit of time is bounded by `C` times the
square of the exterior derivative up to this time, for all twisted one-forms. -/
def SliceTerm.HasVariationBound (S : SliceTerm hf q) (C : ℝ≥0) : Prop :=
  ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A →
    ∫⁻ t in Ioc (0 : ℝ) 1, ‖S.secondVariation fun i y => productForm R j A i.succ (t, y)‖ₑ ≤
      C * ENNReal.ofReal
        (∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 ∂frameVolume e)

/-- **Integrals of the second variation** with a weight. -/
theorem SliceTerm.HasVariationBound.abs_integral_le {S : SliceTerm hf q} {C : ℝ≥0}
    (hS : S.HasVariationBound he τ R j C) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    {w : ℝ → ℝ} {B : ℝ≥0} (hw : ∀ t ∈ Ioc (0 : ℝ) 1, |w t| ≤ B) :
    |∫ t in (0 : ℝ)..1, w t * S.secondVariation fun i y => productForm R j A i.succ (t, y)| ≤
      B * C * ∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 ∂frameVolume e := by
  have h0 : 0 ≤ ∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc (0 : ℝ) 1))
    fun t => w t * S.secondVariation fun i y => productForm R j A i.succ (t, y)
  have h2 : ∫⁻ t in Ioc (0 : ℝ) 1, ‖w t * S.secondVariation fun i y =>
      productForm R j A i.succ (t, y)‖ₑ ≤ B * (C * ENNReal.ofReal
        (∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 ∂frameVolume e)) := by
    refine (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans
      ((lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans_le (mul_le_mul_right (hS A hA) _))
    rw [enorm_mul]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hw t ht)
  have h3 := h1.trans h2
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := C),
    ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul B.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc] at h3
  exact h3

/-- Bounds of multiples. -/
theorem SliceTerm.HasVariationBound.smul {S : SliceTerm hf q} {C : ℝ≥0}
    (hS : S.HasVariationBound he τ R j C) (c : ℝ) :
    (c • S).HasVariationBound he τ R j (‖c‖₊ * C) := fun A hA => by
  have h1 : ∀ a, ‖(c • S).secondVariation a‖ₑ = ‖c‖ₑ * ‖S.secondVariation a‖ₑ := fun a => by
    rw [← enorm_mul]
    refine congrArg _ (Eq.trans ?_ (integral_const_mul c _))
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [SliceTerm.smul_deriv, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  simp only [h1]
  rw [lintegral_const_mul' _ _ enorm_ne_top, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hS A hA) _

variable [CompactSpace N]

/-- The second variation of a sum. -/
theorem SliceTerm.secondVariation_sum {κ : Type*} (s : Finset κ) (P : κ → SliceTerm hf q)
    {a : Fin 3 → N → ℍ[ℝ]} (ha : IsConnection J q a) :
    (SliceTerm.sum s P).secondVariation a = ∑ k ∈ s, (P k).secondVariation a := by
  simp only [SliceTerm.secondVariation]
  rw [← integral_finsetSum s fun k _ => (P k).integrable_inner_deriv (isConnection_zero J) ha ha]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [SliceTerm.sum_deriv, Finset.sum_apply, sum_inner]
  exact Finset.sum_comm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The second variation depends continuously on the slice. -/
theorem IsProductEnd.continuousOn_secondVariation (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q) (S : SliceTerm hf q)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) :
    ContinuousOn (fun t => S.secondVariation fun i y => productForm R j A i.succ (t, y))
      (Ioi 0) := fun t ht0 => by
  obtain ⟨φ, hφ, hφS, hφt⟩ := exists_contDiff_eventuallyEq_id isOpen_Ioi ht0
  have h1 := (S.hasDerivAt_secondVariation (h.isConnectionPath he ht ht' hA hφ hφS) t).continuousAt
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [hφt] with s hs
  rw [hs, id]

/-- **Bounds of sums.** -/
theorem IsProductEnd.hasVariationBound_sum (h : IsProductEnd G f e τ R j) (ht : IsTwist e q)
    (ht' : IsTwist f q) {κ : Type*} {s : Finset κ} {P : κ → SliceTerm hf q} {C : κ → ℝ≥0}
    (hP : ∀ k ∈ s, (P k).HasVariationBound he τ R j (C k)) :
    (SliceTerm.sum s P).HasVariationBound he τ R j (∑ k ∈ s, C k) := fun A hA => by
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖(SliceTerm.sum s P).secondVariation fun i y =>
      productForm R j A i.succ (t, y)‖ₑ ≤ ∑ k ∈ s, ‖(P k).secondVariation fun i y =>
        productForm R j A i.succ (t, y)‖ₑ := fun t ht0 => by
    rw [SliceTerm.secondVariation_sum s P ((h.isConnectionPath he ht ht' hA (φ := fun _ => t)
      contDiff_const fun _ => ht0.1).isConnection 0)]
    exact enorm_sum_le _ _
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
  rw [lintegral_finsetSum' s fun k _ => ((h.continuousOn_secondVariation he ht ht' (P k) hA).mono
    Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc |>.enorm]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk => hP k hk A hA

end FurtherProofs.PropertyP
