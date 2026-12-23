/-
Estimates of monopole fields on slabs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy

/-!
# Estimates on slabs

Norms over a slab `[a, b] × Y` from integrals over the slices, and the derivatives of a pair from
its curvature and its covariant derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.eLpNorm_slab_le`: norms of functions over a slab.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_slabField_le`: the norm of a path in terms of its
  components.
* `FurtherProofs.MonopoleKnot.exists_abs_exteriorDeriv_le`: the exterior derivative of the
  one-form.
* `FurtherProofs.MonopoleKnot.exists_norm_frameDeriv_le_spinorDeriv`: the derivatives of the
  spinor.
-/

open scoped ContDiff Quaternion NNReal
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

include he in
/-- The norm of a function over a slab is bounded by the integrals over the slices. -/
theorem eLpNorm_slab_le [T2Space Y] {V : Type*} [NormedAddCommGroup V] {F : ℝ × Y → V}
    (hF : Continuous F) {D : ℝ × Y → ℝ} (hD : Continuous D) {q : ℕ} (hq : q ≠ 0) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ p : ℝ × Y, p.1 ∈ Icc a b → ‖F p‖ ^ q ≤ D p) {R : ℝ}
    (hR : ∫ t in a..b, ∫ y, D (t, y) ∂frameVolume e ≤ R) :
    eLpNorm F q ((frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ)) ≤
      ENNReal.ofReal (R ^ (q : ℝ)⁻¹) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  have hμ : (frameVolume (cylinderFrame e)).restrict (Icc a b ×ˢ univ) =
      (volume.restrict (Icc a b)).prod (frameVolume e) := by
    rw [frameVolume_cylinderFrame he, ← Measure.prod_restrict, Measure.restrict_univ]
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have hK : IsCompact (Icc a b ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hm : MemLp F q ((volume.restrict (Icc a b)).prod (frameVolume e)) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    refine MemLp.of_bound hF.aestronglyMeasurable C ?_
    rw [← hμ]
    exact (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hC)
  have hDi : Integrable D ((volume.restrict (Icc a b)).prod (frameVolume e)) := by
    rw [← hμ]
    exact hD.continuousOn.integrableOn_compact hK
  rw [hμ, hm.eLpNorm_eq_integral_rpow_norm (by simpa using hq) (ENNReal.natCast_ne_top q)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  refine (integral_mono_ae (hm.integrable_norm_pow hq) hDi ?_).trans ?_
  · rw [← hμ]
    exact (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun p hp => h p hp.1)
  · rw [integral_prod _ hDi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hR

include he in
omit [CompactSpace Y] in
/-- The norm of a path in terms of its components. -/
theorem exists_sobolevSize_slabField_le [T2Space Y] {K : Set (ℝ × Y)} (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : ℝ → Y → ℝ) (w : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      IsSmoothFamily w → sobolevSize (cylinderFrame e) K k (slabField c w) ≤
        C * (∑ i, sobolevSize (cylinderFrame e) K k (fun p => (slabField c w p).fst i) +
          sobolevSize (cylinderFrame e) K k (fun p : ℝ × Y => (w p.1).2 p.2)) := by
  have hce := isLocalFrameOn_cylinderFrame he
  let J : Fin 4 → ℝ →L[ℝ] PairSpace := fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight
    (WithLp.toLp 2 (WithLp.toLp 2 (Pi.single i 1), 0))
  let J' : ℍ[ℝ] →L[ℝ] PairSpace := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ _ _
  choose C hC using fun i => exists_sobolevSize_apply_le hce hK (contMDiff_const (c := J i)) k
  obtain ⟨C', hC'⟩ := exists_sobolevSize_apply_le hce hK (contMDiff_const (c := J')) k
  refine ⟨∑ i, C i + C', fun c w hc hw => ?_⟩
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p => (slabField c w p).fst i :=
    fun i => Fin.cases hc (fun k => contMDiff_pi_space.1 hw.1 k) i
  have hsum : slabField c w = fun p => ∑ i, J i ((slabField c w p).fst i) + J' ((w p.1).2 p.2) := by
    funext p
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
    · simp [J, J', slabField, Prod.fst_sum, WithLp.ofLp_sum, Pi.single_apply]
    · simp [J, J', slabField, Prod.snd_sum]
  refine (congrArg _ hsum).trans_le <| (sobolevSize_add_le hce (contMDiff_finsetSum fun i _ =>
    (J i).contMDiff.comp (hs i)) (J'.contMDiff.comp hw.2)).trans ((add_le_add
      ((sobolevSize_sum_le hce _ fun i => (J i).contMDiff.comp (hs i)).trans
        (Finset.sum_le_sum fun i _ => hC i _ (hs i))) (hC' _ hw.2)).trans ?_)
  push_cast
  rw [add_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · gcongr
    exact (Finset.single_le_sum (f := fun i => sobolevSize (cylinderFrame e) K k fun p =>
      (slabField c w p).fst i) (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_self_add
  · gcongr
    exact le_add_self

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

omit [MeasurableSpace Y] [BorelSpace Y] in
include hdir in
/-- The exterior derivative of a one-form is bounded by the curvature. -/
theorem exists_abs_exteriorDeriv_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : MonopoleFloer.Field Y) (y : Y)
    (i j : Fin 3), |frameDeriv e i (fun y => x.1 y j) y - frameDeriv e j (fun y => x.1 y i) y -
      ∑ k, structureFunction he i j k y * x.1 y k| ≤
        √(∑ k, starCurvature he u x.1 y k ^ 2) + K := by
  have h0 : ∀ k, Continuous fun y => starCurvature he u (fun _ => 0) y k := fun k =>
    (contMDiff_starCurvature_family he hdir (z := fun _ : ℝ => (0 : MonopoleFloer.Field Y))
      ⟨contMDiff_const, contMDiff_const⟩ k).continuous.comp
        (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop)
  choose K hK using fun k => isCompact_univ.exists_bound_of_continuousOn (h0 k).continuousOn
  have hK0 : ∀ k, 0 ≤ |K k| := fun k => abs_nonneg _
  refine ⟨∑ k, |K k|, Finset.sum_nonneg fun k _ => hK0 k, fun x y i j => ?_⟩
  set X := fun i j : Fin 3 => frameDeriv e i (fun y => x.1 y j) y -
    frameDeriv e j (fun y => x.1 y i) y - ∑ k, structureFunction he i j k y * x.1 y k with hX
  have hswap : ∀ i j, X i j = -X j i := fun i j => by
    simp only [hX, SeibergWitten.structureFunction_swap he i j, neg_mul, Finset.sum_neg_distrib]
    ring
  have hstar : ∀ k : Fin 3, |X (k + 1) (k + 2)| ≤
      √(∑ k, starCurvature he u x.1 y k ^ 2) + ∑ k, |K k| := fun k => by
    have h1 : X (k + 1) (k + 2) = starCurvature he u x.1 y k -
        starCurvature he u (fun _ => 0) y k := by
      simp only [hX, starCurvature, curvature, frameDeriv_fun_const, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, sub_self]
      ring
    rw [h1]
    refine (abs_sub _ _).trans (add_le_add (Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun k => starCurvature he u x.1 y k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)))
        (((hK k y (mem_univ y)).trans (le_abs_self _)).trans (Finset.single_le_sum
          (fun k _ => hK0 k) (Finset.mem_univ k))))
  have h0 : ∀ i, |X i i| ≤ √(∑ k, starCurvature he u x.1 y k ^ 2) + ∑ k, |K k| := fun i => by
    rw [show X i i = 0 by linarith [hswap i i], abs_zero]
    exact add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ => hK0 k)
  show |X i j| ≤ _
  have h1 := hstar 0
  have h2 := hstar 1
  have h3 := hstar 2
  fin_cases i <;> fin_cases j
  · exact h0 0
  · exact h3
  · rw [hswap, abs_neg]; exact h2
  · rw [hswap, abs_neg]; exact h3
  · exact h0 1
  · exact h1
  · exact h2
  · rw [hswap, abs_neg]; exact h1
  · exact h0 2

omit [MeasurableSpace Y] [BorelSpace Y] in
include hdir in
/-- The derivative of a spinor is bounded by the covariant derivative. -/
theorem exists_norm_frameDeriv_le_spinorDeriv (hu0 : ∀ x, u x ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : MonopoleFloer.Field Y) (y : Y) (i : Fin 3),
      ‖frameDeriv e i x.2 y‖ ≤
        ‖spinorDeriv he u y (x.1 y) (x.2 y) (fun j => frameDeriv e j x.2 y) i‖ +
          K * ‖x.2 y‖ + |x.1 y i| / 2 * ‖x.2 y‖ := by
  have h1 : ∀ i, Continuous fun y => (‖spinCoeff he i y‖ + ‖baseConnection he u i y‖) := fun i =>
    (contMDiff_spinCoeff (he := he) i).continuous.norm.add
      (contMDiff_baseConnection (he := he) hdir i).continuous.norm
  choose K hK using fun i => isCompact_univ.exists_bound_of_continuousOn (h1 i).continuousOn
  refine ⟨∑ i, |K i|, by positivity, fun x y i => ?_⟩
  have h2 : ‖spinCoeff he i y‖ + ‖baseConnection he u i y‖ ≤ ∑ i, |K i| :=
    ((le_abs_self _).trans (hK i y (mem_univ y))).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have h3 : ‖x.2 y * imQ (direction he u y)‖ = ‖x.2 y‖ := by
    have h := norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I (x.2 y)
    simpa [spinorSMul] using h
  have h4 : frameDeriv e i x.2 y =
      spinorDeriv he u y (x.1 y) (x.2 y) (fun j => frameDeriv e j x.2 y) i -
        ((1 / 2 : ℝ) • (spinCoeff he i y * x.2 y) + x.2 y * baseConnection he u i y) +
          (x.1 y i / 2) • (x.2 y * imQ (direction he u y)) := by
    rw [spinorDeriv_eq_covariantJet, covariantJet, mul_sub, mul_smul_comm]
    abel
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl
    ((norm_add_le _ _).trans ?_))) ?_)
  · rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (x.2 y)), norm_nonneg (x.2 y),
      mul_nonneg (norm_nonneg (spinCoeff he i y)) (norm_nonneg (x.2 y))]
  · rw [norm_smul, h3, norm_div, Real.norm_two, Real.norm_eq_abs]

end FurtherProofs.MonopoleKnot
