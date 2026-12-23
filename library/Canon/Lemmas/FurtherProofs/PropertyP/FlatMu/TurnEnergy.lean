/-
The energy of solutions on the product of the line with a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakPath

/-!
# The energy of solutions with a turning term

On the product of the line with a closed three-manifold let the equation of anti-self-duality be
perturbed by the gradient of a function of the slices which is largest at `B`, multiplied by a
function of the time which falls from `1` to `-1`.  Then the energy of a solution is bounded by its
charge and by the distance of the function from its maximum at the times where the factor changes.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.tendsto_integral_chargeDensity`: the charge.
* `FurtherProofs.PropertyP.IsProductPart.integral_mixed_le_of_isPeak`: the energy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn J E' ∞ f univ}
  {S : SliceTerm hf q} {P : Perturbation (I := I) e q} {B : Fin 3 → N → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {ρ : ℝ → ℝ} {δ β : ℝ}

omit [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- The equation on the slices. -/
theorem IsProductPart.curvature_add_eq_zero (h : IsProductPart G f e univ τ R j)
    (hP : P.IsProductTerm S R j ρ) (hA : IsSolution he P A) (t : ℝ) (i : Fin 3) (y : N) :
    curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) 0 i.succ (t, y) +
      curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) (i + 1).succ (i + 2).succ
        (t, y) + ρ t • S.toFun (sliceForm R j A t) i y = 0 := by
  have h1 := h.selfDualCurvature_productForm (p := (t, y)) hf he (mem_univ _)
    (fun k => (hA.isConnection k).1.mdifferentiable (by simp) _) i
  have h2 := hP.toFun_eq t i y hA.isConnection
  refine (congrArg₂ (· + ·) h1 h2.symm).trans ?_
  simp only [← Finset.sum_add_distrib, ← smul_add, hA.selfDualCurvature_add, smul_zero,
    Finset.sum_const_zero]

/-- **The energy between two times**, and the distances of the function from its maximum there. -/
theorem IsProductPart.integral_mixed_add_le (h : IsProductPart G f e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hρ : IsTurn ρ) (hP : P.IsProductTerm S R j ρ)
    (hA : IsSolution he P A)
    (hβ : ∀ t ∈ Icc (-5) 5, S.function B - S.function (sliceForm R j A t) ≤ β) {r : ℝ}
    (hr : 5 ≤ r) :
    (∫ t in (-r)..r, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf)
      (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f) +
        (S.function B - S.function (sliceForm R j A (-r))) +
        (S.function B - S.function (sliceForm R j A r)) ≤
      (∫ t in (-r)..r, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j A)
        (t, y) ∂frameVolume f) + 2 * β := by
  have hB := h.isConnectionOver he ht ht' hA.isConnection
  set m : ℝ → ℝ := fun t => ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf)
    (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f
  set w : ℝ → ℝ := fun t => S.function (sliceForm R j A t)
  have hρ' := hρ.contDiff.of_le (m := 1) (by simp)
  have hρc : Continuous (deriv ρ) := hρ'.continuous_deriv le_rfl
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t =>
    (hB.hasDerivAt_function S isOpen_univ (mem_univ t)).continuousAt
  have h1 : (∫ t in (-r)..r, m t) + (ρ r * w r - ρ (-r) * w (-r)) =
      (∫ t in (-r)..r, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j A)
        (t, y) ∂frameVolume f) + ∫ t in (-r)..r, deriv ρ t * w t :=
    hB.integral_mixed_add S isOpen_univ (by linarith) (subset_univ _) hρ'
      fun t _ i y => h.curvature_add_eq_zero hP hA t i y
  have h2 : ∫ t in (-r)..r, deriv ρ t * w t ≤ -2 * (S.function B - β) := by
    have h3 : (-2 : ℝ) = ρ r - ρ (-r) := by
      rw [hρ.eq_neg_one hr, hρ.eq_one (by linarith : -r ≤ -5)]
      norm_num
    rw [h3, ← intervalIntegral.integral_deriv_eq_sub (fun t _ => hρ'.differentiable one_ne_zero t)
      (hρc.intervalIntegrable _ _), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on (by linarith) ((hρc.mul hwc).intervalIntegrable _ _)
      ((hρc.mul continuous_const).intervalIntegrable _ _) fun t _ => ?_
    by_cases ht : t ∈ Icc (-5) 5
    · exact mul_le_mul_of_nonpos_left (by linarith [hβ t ht]) hρ.antitone.deriv_nonpos
    · rw [hρ.deriv_eq_zero ht, zero_mul, zero_mul]
  rw [hρ.eq_neg_one hr, hρ.eq_one (by linarith : -r ≤ -5)] at h1
  linarith

omit [T2Space N] in
/-- **The charge** of a solution on the product is the limit of the charges between two times. -/
theorem IsProductPart.tendsto_integral_chargeDensity (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (hA : IsSolution he P A) :
    Tendsto (fun b => ∫ t in -b..b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame hf)
      (productForm R j A) (t, y) ∂frameVolume f) atTop (𝓝 (2 * Real.pi ^ 2 * charge he A)) := by
  have h1 := tendsto_setIntegral_of_monotone (f := chargeDensity he A) (μ := frameVolume e)
    (s := fun b : ℝ => τ ⁻¹' Ioc (-b) b)
    (fun n => h.contMDiff_time.continuous.measurable measurableSet_Ioc) (fun m n hmn =>
      preimage_mono (Ioc_subset_Ioc (neg_le_neg hmn) hmn)) hA.integrable_chargeDensity.integrableOn
  have h2 : ⋃ b : ℝ, τ ⁻¹' Ioc (-b) b = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨|τ x| + 1, (by linarith [neg_abs_le (τ x)] : -(|τ x| + 1) < τ x),
      (by linarith [le_abs_self (τ x)] : τ x ≤ |τ x| + 1)⟩
  rw [h2, Measure.restrict_univ] at h1
  have h3 : 2 * Real.pi ^ 2 * charge he A = ∫ x, chargeDensity he A x ∂frameVolume e :=
    mul_inv_cancel_left₀ (by positivity) _
  rw [h3]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [(h.setIntegral_eq hf he measurableSet_Ioc (subset_univ _)
    h.contMDiff_time.continuous.measurable hA.integrable_chargeDensity.integrableOn).2,
    intervalIntegral.integral_of_le (by linarith)]
  refine integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun y => ?_))
  exact (h.chargeDensity_productForm (p := (t, y)) hf he (mem_univ _)
    fun k => (hA.isConnection k).1.mdifferentiable (by simp) _).symm

/-- **The energy on the line** is bounded by the charge and the distance from the maximum. -/
theorem IsProductPart.integral_mixed_le_of_isPeak (h : IsProductPart G f e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hS : S.IsPeak B δ) (hρ : IsTurn ρ)
    (hP : P.IsProductTerm S R j ρ) (hA : IsSolution he P A)
    (hβ : ∀ t ∈ Icc (-5) 5, S.function B - S.function (sliceForm R j A t) ≤ β) {r : ℝ}
    (hr : 5 ≤ r) :
    ∫ t in (-r)..r, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame hf)
      (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f ≤
        2 * Real.pi ^ 2 * charge he A + 2 * β := by
  have hB := h.isConnectionOver he ht ht' hA.isConnection
  have hw : ∀ t, S.function (sliceForm R j A t) ≤ S.function B := fun t =>
    hS.function_le ((hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection t)
  refine ge_of_tendsto ((h.tendsto_integral_chargeDensity hf hA).add_const (2 * β)) ?_
  filter_upwards [eventually_ge_atTop r] with b hb
  have h1 := h.integral_mixed_add_le ht ht' hρ hP hA hβ (hr.trans hb)
  have h2 := intervalIntegral.integral_mono_interval (μ := volume) (neg_le_neg hb) (by linarith) hb
    (.of_forall fun t => integral_nonneg fun y => Finset.sum_nonneg fun i _ =>
      sq_nonneg ‖curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) 0 i.succ (t, y)‖)
    ((hB.continuous_integral_mixed hf).intervalIntegrable _ _)
  linarith [hw b, hw (-b)]

end FurtherProofs.PropertyP
