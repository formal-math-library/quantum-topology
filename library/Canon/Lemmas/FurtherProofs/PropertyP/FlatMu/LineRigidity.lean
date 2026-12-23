/-
Solutions on the product of the line with a three-manifold near a constant path are constant.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityMeanValue
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantPath
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TurnEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Harmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.CylinderLine

/-!
# Rigidity on the line

On the product of the line with a closed three-manifold let the equation of anti-self-duality be
perturbed by the gradient of a function of the slices which is largest at a flat connection,
multiplied by a function of the time which falls from `1` to `-1` and vanishes near the time `0`.
If the function is small, and at a solution without charge its distance from the maximum is smaller
than the square of the curvature on the slice at the time `0`, then the solution is constant: the
distance from the maximum bounds the energy, and a small multiple of the energy bounds the distance.

## Main results

* `FurtherProofs.PropertyP.exists_norm_curvature_le`: little energy makes the curvature small.
* `FurtherProofs.PropertyP.IsProductPart.exists_curvature_eq_zero`: rigidity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FarTopology.InstantonClosed (formVelocity velocityDensity
  exists_velocityDensity_le_of_integral_le)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} (f : InstantonFloer.Closed.OrientedFrame o)
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- **Little energy makes the curvature small** at the time zero. -/
theorem exists_norm_curvature_le (ht : IsTwist f.toFun q) : ∃ ε > 0, ∃ K > 0,
    ∀ C : Fin 4 → ℝ × N → ℍ[ℝ], IsConnectionOver (𝓡 3) q univ C →
      (∀ t ∈ Icc (-1 / 2) (1 / 2), ∀ (i : Fin 3) y,
        curvature (isLocalFrameOn_cylinderFrame f.isFrame) C 0 i.succ (t, y) +
          curvature (isLocalFrameOn_cylinderFrame f.isFrame) C (i + 1).succ (i + 2).succ (t, y) =
            0) →
      ∫ t in (-5)..5, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) C 0
        i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun ≤ ε → ∀ (i : Fin 3) y,
          ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) C 0 i.succ (0, y)‖ ^ 2 ≤
            K * ∫ t in (-5)..5, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame
              f.isFrame) C 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun := by
  obtain ⟨ε, K, hε, hK, H⟩ := exists_velocityDensity_le_of_integral_le
    (InstantonFloer.Closed.loopFreeFamily f) 0
  refine ⟨ε, hε, K * (((1 / 4 : ℝ) ^ 4)⁻¹ + 1), by positivity, fun C hC hC0 hE i y => ?_⟩
  obtain ⟨u, D, hu, hug, hD, hD'⟩ := hC.exists_gradientLine
    (P := InstantonFloer.Closed.loopFreeFamily f) (π := 0) ht isOpen_univ isClosed_Icc
      (subset_univ (Icc (-1 / 2) (1 / 2))) fun t ht i y => by
    rw [gradient_loopFreeFamily]
    simpa using hC0 t ht i y
  set m : ℝ → ℝ := fun t => ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
    C 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun
  have h1 : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ y, velocityDensity (formVelocity D (-t)) y =
      ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) C 0 i.succ (t, y)‖ ^ 2 :=
    fun t ht y => Finset.sum_congr rfl fun i _ => by rw [(hD' t ht).2.2.2]
  have hm0 : ∀ t, 0 ≤ m t := fun t => integral_nonneg fun y =>
    Finset.sum_nonneg fun i _ => by positivity
  have h2 : ∫ s in (0 - 1 / 4 : ℝ)..(0 + 1 / 4), ∫ y, velocityDensity (formVelocity D s) y
      ∂frameVolume f.toFun = ∫ t in (-1 / 4 : ℝ)..(1 / 4), m t := by
    have h3 := intervalIntegral.integral_comp_neg (a := -(1 / 4 : ℝ)) (b := 1 / 4)
      fun s => ∫ y, velocityDensity (formVelocity D s) y ∂frameVolume f.toFun
    rw [neg_neg] at h3
    rw [zero_sub, zero_add, ← h3, neg_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    beta_reduce
    simp only [h1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩, m]
  have h3 : ∫ t in (-1 / 4 : ℝ)..(1 / 4), m t ≤ ∫ t in (-5)..5, m t :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (.of_forall hm0) ((hC.continuous_integral_mixed f.isFrame).intervalIntegrable _ _)
  have h4 := H hD.contMDiff (fun t => (hD.isConnection t).closed) 0 (1 / 4) (by norm_num)
    (fun s hs => ?_) (h2.trans_le (h3.trans hE)) 0 y (by norm_num)
  · have h5 := h1 0 (by norm_num) y
    rw [neg_zero] at h5
    rw [h5, h2] at h4
    refine (Finset.single_le_sum (f := fun i : Fin 3 => ‖curvature (isLocalFrameOn_cylinderFrame
      f.isFrame) C 0 i.succ (0, y)‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans (h4.trans ?_)
    rw [mul_right_comm]
    gcongr
  · rw [sub_zero] at hs
    obtain ⟨h5, h6⟩ := abs_le.1 hs
    filter_upwards [Ioo_mem_nhds (show -1 / 2 < s by linarith) (show s < 1 / 2 by linarith)]
      with r hr
    have h7 := (hD' (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).2.2.1
    rwa [neg_neg] at h7

variable {f} in
omit [T2Space N] in
/-- The function of a flat family is nearly constant. -/
theorem IsFlatFamily.function_sub_le_mul {κ : Type*} [Fintype κ] {L : κ → LoopLayer f.isFrame q}
    {c ε : ℝ} {B A : Fin 3 → N → ℍ[ℝ]} (h : IsFlatFamily L c B ε) (ht : IsTwist f.toFun q)
    {S : SliceTerm f.isFrame q} (hS : ∀ A, S.toFun A = ∑ k, (L k).term A)
    (hA : IsConnection (𝓡 3) q A) : S.function B - S.function A ≤
      2 * (Fintype.card κ * (frameVolume f.toFun).real univ) * ε := by
  refine (h.function_sub_le ht hS hA (r := 2) fun k y hy => (norm_sub_le _ _).trans ?_).trans_eq
    (by ring)
  have hc : |c| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).1
    (by rw [sq_abs, h.sq_eq_one])
  rw [LoopLayer.holonomy, (LoopLayer.isImaginaryPath_along hA hy).norm_transport,
    Quaternion.norm_coe, Real.norm_eq_abs, hc]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ} {f}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f.toFun e univ τ R j)
include h

omit [MeasurableSpace N] [BorelSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Constant paths of flat connections have no energy. -/
theorem energyDensity_eq_zero (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]} (hA₀ : IsConnection I q A₀)
    (h0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hB : ∀ t, sliceForm R j A₀ t = B)
    (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0) : energyDensity he A₀ = 0 := by
  funext x
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  have hB' : ∀ t (i : Fin 3) y, productForm R j A₀ i.succ (t, y) = B i y := fun t i y =>
    congrFun (congrFun (hB t) i) y
  have h1 : ∀ (i : Fin 3) t y, curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      (productForm R j A₀) 0 i.succ (t, y) = 0 := fun i t y => by
    rw [(h.isConnectionOver he ht ht' hA₀).curvature_zero_succ f.isFrame isOpen_univ (mem_univ t)]
    simp only [hB', h0, deriv_const, covDeriv, zero_sub, neg_eq_zero]
    rw [frameDeriv_fun_const, zero_add, Ring.lie_def, mul_zero, zero_mul, sub_zero]
  have h2 : ∀ (i k : Fin 3) t y, curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      (productForm R j A₀) i.succ k.succ (t, y) = 0 := fun i k t y => by
    rw [curvature_cylinderFrame_succ_succ f.isFrame fun i p =>
      h.contMDiffAt_productForm (mem_univ _) (fun k => (hA₀ k).1) i]
    simp only [hB', hB0]
  rw [← hy, ← h.energyDensity_productForm (p := (τ x, y)) f.isFrame he (mem_univ _)
    fun k => (hA₀ k).1.mdifferentiable (by simp) _]
  simp [energyDensity, h1, h2]

omit [MeasurableSpace N] [BorelSpace N] in
/-- Connections near constant paths of flat connections have no charge. -/
theorem charge_eq_zero_of_isNear (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    {P : Perturbation (I := I) e q} {A A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}
    (hA : IsSolution he P A) (hn : IsNear e A A₀) (hA₀ : IsConnection I q A₀)
    (h0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hB : ∀ t, sliceForm R j A₀ t = B)
    (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0) : charge he A = 0 := by
  have h1 := h.energyDensity_eq_zero (he := he) ht ht' hA₀ h0 hB hB0
  rw [charge_eq_of_memLp he h.isExhaustion (fun i => (hA.isConnection i).1)
    (fun i => (hA.isConnection i).2.1) (fun i => (hA₀ i).1) (fun i => (hA₀ i).2.1) hA.integrable
    (h1 ▸ integrable_zero _ _ _) (fun i => memLp_piLp_iff.1 hn.symm.memLp_two i)
    fun i => memLp_piLp_iff.1 hn.symm.memLp_four i]
  have h2 : ∀ x, chargeDensity he A₀ x = 0 := fun x => abs_eq_zero.1 (le_antisymm
    ((abs_chargeDensity_le he A₀ x).trans_eq (congrFun h1 x)) (abs_nonneg _))
  simp [charge, h2]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **Rigidity.** -/
theorem exists_curvature_eq_zero (ht : IsTwist e q) (ht' : IsTwist f.toFun q) : ∃ ε > 0,
    ∀ (S : SliceTerm f.isFrame q) (B : Fin 3 → N → ℍ[ℝ]) (ρ : ℝ → ℝ)
      (P : Perturbation (I := I) e q) (A : Fin 4 → M → ℍ[ℝ]), S.IsPeak B ε →
      (∀ A, IsConnection (𝓡 3) q A → S.function B - S.function A ≤ ε) → IsTurn ρ →
      P.IsProductTerm S R j ρ → IsSolution he P A → charge he A ≤ 0 →
      (∀ s, (∀ i k y, ‖curvature f.isFrame (sliceForm R j A 0) i k y‖ ≤ s) →
        S.function B - S.function (sliceForm R j A 0) ≤ ε * s ^ 2) →
      ∀ t, S.function (sliceForm R j A t) = S.function B ∧ ∀ (i : Fin 3) y,
        curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) 0 i.succ (t, y) =
          0 := by
  obtain ⟨ε₀, hε₀, K, hK, H⟩ := exists_norm_curvature_le f ht'
  refine ⟨min (ε₀ / 2) (1 / (4 * (12 * K + 25))), by positivity,
    fun S B ρ P A hS hSε hρ hP hA hc hA0 => ?_⟩
  set ε := min (ε₀ / 2) (1 / (4 * (12 * K + 25)))
  have hε : 0 < ε := by positivity
  have hC := h.isConnectionOver he ht ht' hA.isConnection
  set m : ℝ → ℝ := fun t => ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
    (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun
  have hm : Continuous m := hC.continuous_integral_mixed f.isFrame
  have hm0 : ∀ t, 0 ≤ m t := fun t => integral_nonneg fun y =>
    Finset.sum_nonneg fun i _ => by positivity
  set φ : ℝ → ℝ := fun t => S.function B - S.function (sliceForm R j A t)
  have hCt := (hC.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => sub_nonneg.2 (hS.function_le (hCt t))
  have hφ : Continuous φ := continuous_const.sub (continuous_iff_continuousAt.2 fun t =>
    (hC.hasDerivAt_function S isOpen_univ (mem_univ t)).continuousAt)
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-5 : ℝ) 5)
    (nonempty_Icc.2 (by norm_num)) hφ.continuousOn
  have hE : ∀ {r}, 5 ≤ r → ∫ t in (-r)..r, m t ≤ 2 * φ t₁ := fun hr =>
    (h.integral_mixed_le_of_isPeak ht ht' hS hρ hP hA (fun t ht => hmax ht) hr).trans
      (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc))
  set E₁ := ∫ t in (-5)..5, m t
  have hE₁ : E₁ ≤ 2 * φ t₁ := hE le_rfl
  have h1 : ∀ i y, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) 0
      (Fin.succ i) (0, y)‖ ^ 2 ≤ K * E₁ := by
    refine fun i y => H _ hC (fun t ht i y => ?_) (hE₁.trans ?_) i y
    · have h1 := h.curvature_add_eq_zero hP hA t i y
      rwa [hρ.eq_zero (abs_le.2 ⟨by linarith [ht.1], ht.2⟩), zero_smul, add_zero] at h1
    · have h1 : φ t₁ ≤ ε := hSε _ (hCt t₁)
      linarith [min_le_left (ε₀ / 2) (1 / (4 * (12 * K + 25)))]
  have hE₀ : 0 ≤ E₁ := intervalIntegral.integral_nonneg (by norm_num) fun t _ => hm0 t
  have h2 : φ 0 ≤ ε * (6 * K * E₁) := by
    rw [← Real.sq_sqrt (show 0 ≤ 6 * K * E₁ by positivity)]
    refine hA0 _ fun i k y => Real.le_sqrt_of_sq_le ?_
    have h3 := curvature_cylinderFrame_succ_succ f.isFrame (fun i p =>
      h.contMDiffAt_productForm (mem_univ _) (fun k => (hA.isConnection k).1) i) i k 0 y
    refine (congrArg (‖·‖ ^ 2) h3).symm.trans_le ((sq_norm_curvature_le _ _ _ _ _).trans ?_)
    have h4 : ∀ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A)
        (i + 1).succ (i + 2).succ (0, y)‖ ^ 2 ≤ K * E₁ := fun i => by
      have h5 := h.curvature_add_eq_zero hP hA 0 i y
      rw [hρ.eq_zero (by norm_num), zero_smul, add_zero, add_eq_zero_iff_neg_eq] at h5
      rw [← h5, norm_neg]
      exact h1 i y
    rw [energyDensity, Fin.sum_univ_three]
    linarith [h1 0 y, h1 1 y, h1 2 y, h4 0, h4 1, h4 2]
  have h3 : φ t₁ ≤ 2 * φ 0 + 25 * ε * E₁ := hC.function_sub_le hS hε ht₁
  have h4 : φ t₁ = 0 := by
    have h5 : ε * (12 * K + 25) ≤ 1 / 4 := by
      have h6 := min_le_right (ε₀ / 2) (1 / (4 * (12 * K + 25)))
      rw [le_div_iff₀ (by positivity)] at h6
      linarith
    nlinarith [hφ0 t₁, mul_le_mul_of_nonneg_right h5 hE₀]
  have h5 : ∀ t (i : Fin 3) y, curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      (productForm R j A) 0 i.succ (t, y) = 0 := fun t i y => by
    have h5 : m t = 0 := by
      by_contra h5
      refine (intervalIntegral.integral_pos (show -(|t| + 5) < |t| + 5 by
        linarith [abs_nonneg t]) hm.continuousOn (fun t _ => hm0 t) ⟨t,
          ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩,
            (hm0 _).lt_of_ne' h5⟩).not_ge ?_
      exact (hE (by linarith [abs_nonneg t])).trans_eq (by rw [h4, mul_zero])
    have := isLocallyFiniteMeasure_frameVolume f.isFrame
    have := isOpenPosMeasure_frameVolume f.isFrame
    have h6 : Continuous fun y => ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
        (productForm R j A) 0 i.succ (t, y)‖ ^ 2 := continuous_finsetSum _ fun i _ =>
      (hC.continuous_curvature_zero_succ f.isFrame isOpen_univ (mem_univ t) i).norm.pow 2
    have h7 := congrFun ((h6.ae_eq_iff_eq (frameVolume f.toFun) continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun y => Finset.sum_nonneg fun i _ => by positivity)
        (h6.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h5)) y
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h7 i (Finset.mem_univ i)))
  refine fun t => ⟨?_, h5 t⟩
  rcases le_total |t| 5 with ht1 | ht1
  · exact (sub_eq_zero.1 (le_antisymm ((hmax (abs_le.1 ht1)).trans_eq h4) (hφ0 t))).symm
  · have h6 := h.integral_mixed_add_le ht ht' hρ hP hA (fun t ht => hmax ht) ht1
    simp only [h5, chargeDensity, h4] at h6
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, integral_zero, intervalIntegral.integral_zero, inner_zero_left,
      neg_zero, mul_zero, add_zero, zero_add] at h6
    rcases abs_choice t with h7 | h7 <;> rw [h7] at h6
    · linarith [hφ0 t, hφ0 (-t)]
    · rw [neg_neg] at h6
      linarith [hφ0 t, hφ0 (-t)]

end IsProductPart

end FurtherProofs.PropertyP
