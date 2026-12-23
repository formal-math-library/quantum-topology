/-
Steepness from the values of the Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TwistedDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.FunctionInvariance
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlowNeckEnds
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Steep

/-!
# Steepness from the values of the Chern-Simons function

Let the critical points of a slice term be a quiet system.  A solution on a neck which runs from one
of them to another one has as charge the difference of the values of the Chern-Simons function, up
to a multiple of the order of the group, and as energy in the direction of time the difference of
the values of the perturbed function.  So there are only finitely many charges with little energy,
and the index is counted by these values alone.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.isSteep`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame chernSimons starCurvature gaugeDegree)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The numbers of an arithmetic progression which are nearly positive are positive. -/
theorem eventually_forall_int_nonneg (α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ n : ℤ, -η ≤ α + τ * n → 0 ≤ α + τ * n := by
  have h1 : α + τ * (⌈-α / τ⌉ - 1) < 0 := by
    have h2 := Int.ceil_lt_add_one (-α / τ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hτ] at h2
    linarith
  filter_upwards [eventually_lt_nhds (neg_pos.2 h1)] with η hη n hn
  by_contra h2
  have h3 : n ≤ ⌈-α / τ⌉ - 1 := Int.le_sub_one_of_lt (Int.lt_ceil.2 (by
    rw [lt_div_iff₀ hτ]
    linarith [not_le.1 h2]))
  have h4 : (n : ℝ) ≤ ⌈-α / τ⌉ - 1 := by exact_mod_cast h3
  have h5 := mul_le_mul_of_nonneg_left h4 hτ.le
  linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {G κ : Type*} [Group G] [MulAction G N] [Finite G] {q : G → ℍ[ℝ]}
  {S : SliceTerm f.isFrame q} {x : κ → Form N} {m : κ → ℝ}

/-- The Chern-Simons function of a gauge transform. -/
theorem exists_chernSimons_gaugeTransform_eq (ht : IsTwist f.toFun q) {A : Form N}
    (hA : IsConnection (𝓡 3) q A) {u : N → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) :
    ∃ n : ℤ, chernSimons f (gaugeTransform f.toFun u A) = chernSimons f A + Nat.card G * n := by
  obtain ⟨n, hn⟩ := exists_gaugeDegree_eq_card_mul ht hu
  refine ⟨n, ?_⟩
  rw [← hn]
  exact InstantonFloer.Closed.chernSimons_gaugeTransform f (fun i => ⟨(hA i).1, (hA i).2.1⟩)
    ⟨hu.1, hu.2.1⟩

/-- The values of both functions at a connection which is close to a critical point after a gauge
transformation. -/
theorem exists_abs_chernSimons_sub_le_of_near (ht : IsTwist f.toFun q) {β : ℝ}
    (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β) {A y : Form N}
    (hA : IsConnection (𝓡 3) q A) (hy : IsConnection (𝓡 3) q y) (hy0 : starCurvature f y = 0)
    {w : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup (𝓡 3) q) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ i z, ‖gaugeTransform f.toFun w A i z - y i z‖ ≤ ε)
    (hF : ∀ i z, ‖starCurvature f A i z‖ ≤ ε) :
    (∃ n : ℤ, |chernSimons f A - (chernSimons f y + Nat.card G * n)| ≤
      9 * (frameVolume f.toFun).real univ * ε) ∧
      |S.function A - S.function y| ≤ 3 * S.bound * (frameVolume f.toFun).real univ * ε := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (frameVolume f.toFun) := CompactSpace.isFiniteMeasure
  have hwA := hA.gaugeTransform ht f.isFrame hw
  constructor
  · obtain ⟨n, hn⟩ := exists_chernSimons_gaugeTransform_eq ht hA hw
    refine ⟨-n, ?_⟩
    have h1 := abs_chernSimons_sub_le (f := f) (fun i => ⟨(hy i).1, (hy i).2.1⟩) hy0
      (fun i => ⟨(hwA i).1, (hwA i).2.1⟩) hε hε1 h fun i z => ?_
    · rw [hn] at h1
      convert h1 using 2
      push_cast
      ring
    · have h2 : starCurvature f (gaugeTransform f.toFun w A) i z =
          (w z)⁻¹ * starCurvature f A i z * w z :=
        curvature_gaugeTransform f.isFrame hw.1 (ne_zero_of_mem_gaugeGroup hw)
          (fun i => (hA i).1) _ _ z
      rw [h2, norm_mul, norm_mul, norm_inv, hw.2.1 z, inv_one, one_mul, mul_one]
      exact hF i z
  · rw [← SliceTerm.function_gaugeTransform ht hβ hA hw]
    have h1 := S.enorm_function_sub_le hy hwA
    have h2 : ∫⁻ z, formSize (gaugeTransform f.toFun w A - y) z ∂frameVolume f.toFun ≤
        ENNReal.ofReal (3 * ε) * frameVolume f.toFun univ := by
      rw [← lintegral_const]
      refine lintegral_mono fun z => (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ε)
        fun i _ => ?_).trans_eq ?_
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (h i z)
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
        norm_num
    have h3 := (ENNReal.toReal_mono (by finiteness) (h1.trans (mul_le_mul_right h2 _)))
    rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h3
    refine h3.trans_eq ?_
    rw [Measure.real]
    ring

omit [MeasurableSpace N] [BorelSpace N] in
/-- The curvature of a slice of a connection on the cylinder. -/
theorem norm_starCurvature_timeSlice_le {B : Fin 4 → ℝ × N → ℍ[ℝ]}
    (hB : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (t : ℝ) (i : Fin 3) (y : N) :
    ‖starCurvature f (timeSlice B t) i y‖ ≤
      √(energyDensity (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y)) := by
  have h1 : starCurvature f (timeSlice B t) i y =
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ (i + 2).succ (t, y) := by
    rw [curvature_cylinderFrame_succ_succ f.isFrame hB]
    rfl
  rw [h1]
  refine Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (Finset.single_le_sum (f := fun i : Fin 3 => ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      B 0 i.succ (t, y)‖ ^ 2 + ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ
        (i + 2).succ (t, y)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)))

/-- **Steepness from the values at the critical points.**  A solution which runs from `x k` to `x l`
has the charge `cs (x l) - cs (x k)` up to a multiple of the order of the group, and its energy in
the direction of time is the difference of the values. -/
theorem SliceTerm.IsQuietSystem.isSteep [Finite κ] (hS : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) (hx : ∀ k l, IsGaugeEquivalent f.toFun q (x k) (x l) → k = l)
    {β : ℝ} (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β)
    (h : ∀ k l, ∀ n : ℤ, S.function (x l) - S.function (x k) <
        2 * Real.pi ^ 2 * (chernSimons f (x l) - chernSimons f (x k) + Nat.card G * n) →
      1 ≤ 2 * (chernSimons f (x l) - chernSimons f (x k) + Nat.card G * n) + m l - m k) :
    S.IsSteep x m := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  intro δ hδ
  set V := (frameVolume f.toFun).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨ε₁, hε₁, H⟩ := hS.exists_setLIntegral_le ht (δ := δ / 4) (by positivity)
  obtain ⟨ε₂, hε₂, H'⟩ := hS.exists_isGaugeEquivalent ht
  set L : ℝ := 36 * Real.pi ^ 2 * V + 6 * S.bound * V
  have hG : 0 < 2 * Real.pi ^ 2 * (Nat.card G : ℝ) := by
    have := Nat.cast_pos (α := ℝ).2 (Nat.card_pos (α := G))
    positivity
  set val : κ → κ → ℤ → ℝ := fun k l n => 2 * Real.pi ^ 2 * (chernSimons f (x l) -
    chernSimons f (x k)) - (S.function (x l) - S.function (x k)) + 2 * Real.pi ^ 2 * Nat.card G * n
  obtain ⟨ε, hε, hε1, hεε, hLε, hLδ, hVδ, hdisc⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ min ε₁ ε₂ ∧
      L * ε ≤ min ε₁ ε₂ ∧ 6 * L * ε ≤ δ ∧ 36 * V * ε ≤ δ ∧
        ∀ k l n, -(L * ε) ≤ val k l n → 0 ≤ val k l n := by
    have h1 (a : ℝ) : Tendsto (fun ε => a * ε) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).mono_left nhdsWithin_le_nhds
    have h2 := (h1 L).eventually (eventually_all.2 fun k => eventually_all.2 fun l =>
      eventually_forall_int_nonneg (2 * Real.pi ^ 2 * (chernSimons f (x l) - chernSimons f (x k)) -
        (S.function (x l) - S.function (x k))) hG)
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (lt_min hε₁ hε₂),
      (h1 L).eventually_le_const (lt_min hε₁ hε₂), (h1 (6 * L)).eventually_le_const hδ,
      (h1 (36 * V)).eventually_le_const hδ, h2]
      with ε h3 h4 h5 h6 h7 h8 using ⟨h3.1, h3.2, h4.2, h5, h6, h7, h8⟩
  refine ⟨ε, hε, fun O B a b k l hO hab habO hB h0 hk hl => ?_⟩
  obtain ⟨D, hD, hDB⟩ := hB.exists_extension hO isClosed_Icc habO
  have hcurv : ∀ t ∈ Icc a b, ∀ i k y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) D i k
      (t, y) = curvature (isLocalFrameOn_cylinderFrame f.isFrame) B i k (t, y) :=
    fun t ht i k y => curvature_congr _ (fun i => hDB t ht i y) i k
  have hslice : ∀ t ∈ Icc a b, timeSlice D t = fun i y => B i.succ (t, y) :=
    fun t ht => funext fun i => funext fun y => (hDB t ht i.succ y).eq_of_nhds
  have hDs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (D i) := fun i p =>
    hD.contMDiffAt i p (mem_univ _)
  have hDt : ∀ t, IsConnection (𝓡 3) q (timeSlice D t) :=
    (hD.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  have h0' : ∀ t ∈ Icc a b, ∀ i y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) D 0 i.succ
      (t, y) + curvature (isLocalFrameOn_cylinderFrame f.isFrame) D (i + 1).succ (i + 2).succ
        (t, y) + S.toFun (timeSlice D t) i y = 0 := fun t ht i y => by
    rw [hcurv t ht, hcurv t ht, hslice t ht]
    exact h0 t ht i y
  have hen : ∀ t ∈ Icc a b, ∀ y, energyDensity (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y) =
      energyDensity (isLocalFrameOn_cylinderFrame f.isFrame) D (t, y) := fun t ht y => by
    simp only [energyDensity, hcurv t ht]
  have hch : ∀ t ∈ Icc a b, ∀ y, chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y) =
      chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) D (t, y) := fun t ht y => by
    simp only [chargeDensity, hcurv t ht]
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  obtain ⟨u, C, hu, hC, hCu, hCv⟩ := hD.exists_temporalGauge ht
  -- the values of the functions at the ends
  have hval : ∀ c ∈ Icc a b, ∀ k, IsNearSlice q f.isFrame B (x k) c ε → ∃ w ∈ gaugeGroup (𝓡 3) q,
      (∀ i y, ‖gaugeTransform f.toFun w (timeSlice D c) i y - x k i y‖ ≤ ε) ∧
      (∃ n : ℤ, |chernSimons f (C c) - (chernSimons f (x k) + Nat.card G * n)| ≤ 9 * V * ε) ∧
      |S.function (timeSlice D c) - S.function (x k)| ≤ 3 * S.bound * V * ε := fun c hc k hk => by
    obtain ⟨w, hw, h1⟩ := hk.exists_gauge
    rw [← hslice c hc] at h1
    have hx0 : starCurvature f (x k) = 0 := funext fun i => funext fun y => by
      have h2 := (hS.isCritical k).2 i y
      rw [hS.toFun_eq_zero k, Pi.zero_apply, Pi.zero_apply, add_zero] at h2
      exact h2
    obtain ⟨⟨n, hn⟩, h2⟩ := exists_abs_chernSimons_sub_le_of_near ht hβ (hDt c) (hS.isCritical k).1
      hx0 hw hε.le hε1 h1 fun i y => (norm_starCurvature_timeSlice_le hDs c i y).trans (by
        rw [← hen c hc]
        exact hk.energyDensity_le y)
    obtain ⟨n', hn'⟩ := exists_chernSimons_gaugeTransform_eq ht (hDt c) (hu c)
    refine ⟨w, hw, h1, ⟨n + n', ?_⟩, h2⟩
    rw [hCu, hn']
    convert hn using 2
    push_cast
    ring
  obtain ⟨v, hv, hv1, ⟨n₁, hn₁⟩, hv2⟩ := hval a ha k hk
  obtain ⟨w, hw, hw1, ⟨n₂, hn₂⟩, hw2⟩ := hval b hb l hl
  -- charge and energy
  have hcharge := hD.integral_chargeDensity_eq_chernSimons hu hC hCu hCv hab
  have hflow := hD.integral_mixed_add S isOpen_univ hab (subset_univ _) (ρ := fun _ => 1)
    contDiff_const fun t ht i y => by
      rw [one_smul]
      exact h0' t ht i y
  simp only [one_mul, deriv_const, zero_mul, intervalIntegral.integral_zero, add_zero] at hflow
  rw [hcharge] at hflow
  set F := ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) D 0
    i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hab fun t _ => integral_nonneg fun y =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hFv : |F - val k l (n₂ - n₁)| ≤ L * ε := by
    have h1 : F - val k l (n₂ - n₁) = 2 * Real.pi ^ 2 *
        ((chernSimons f (C b) - (chernSimons f (x l) + Nat.card G * n₂)) -
          (chernSimons f (C a) - (chernSimons f (x k) + Nat.card G * n₁))) -
        ((S.function (timeSlice D b) - S.function (x l)) -
          (S.function (timeSlice D a) - S.function (x k))) := by
      have h2 : F = 2 * Real.pi ^ 2 * (chernSimons f (C b) - chernSimons f (C a)) -
        (S.function (timeSlice D b) - S.function (timeSlice D a)) := eq_sub_of_add_eq hflow
      rw [h2]
      simp only [val]
      push_cast
      ring
    have h2 := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hn₂ hn₁))
      (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
    rw [h1]
    refine (abs_sub _ _).trans ((add_le_add ?_ ((abs_sub _ _).trans (add_le_add hw2 hv2))).trans_eq
      (b := 2 * Real.pi ^ 2 * (9 * V * ε + 9 * V * ε) +
        (3 * S.bound * V * ε + 3 * S.bound * V * ε)) ?_)
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi ^ 2 by positivity)]
      exact h2
    · simp only [L]
      ring
  have hval0 := hdisc k l (n₂ - n₁) (by linarith [(abs_le.1 hFv).2])
  rcases hval0.eq_or_lt with h1 | h1
  · have hF : F ≤ L * ε := by
      rw [← h1, sub_zero] at hFv
      exact (le_abs_self F).trans hFv
    have hε₁' := hεε.trans (min_le_left _ _)
    have hε₂' := hεε.trans (min_le_right _ _)
    refine Or.inl ⟨hx k l (H' D a b k l v w hab hD (S.isSlowSolution_Icc isOpen_univ (subset_univ _)
      hD h0' (hF.trans (hLε.trans (min_le_right _ _)))) hv hw (fun i y => (hv1 i y).trans hε₂')
        fun i y => (hw1 i y).trans hε₂'), ?_⟩
    have h1 := H D a b k l v w hab hD h0' hv hw (fun i y => (hv1 i y).trans hε₁')
      (fun i y => (hw1 i y).trans hε₁') (hF.trans (hLε.trans (min_le_left _ _)))
    set g : ℝ → ℝ := fun t => ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      D 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun
    have hc (i k p) : ContinuousAt (curvature (isLocalFrameOn_cylinderFrame f.isFrame) D i k) p :=
      hD.continuousAt_curvature f.isFrame isOpen_univ (mem_univ _) i k
    have hg : IntegrableOn g (Ioc a b) := (integrable_restrict_prod f.isFrame
      (F := fun p => ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) D 0 i.succ
        p‖ ^ 2) fun p _ => tendsto_finsetSum _ fun i _ =>
          Tendsto.pow (hc 0 i.succ p).norm 2).integral_prod_left
    have hg0 : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun y =>
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∀ t ∈ Ioc a b, ∫⁻ y, ENNReal.ofReal (energyDensity
        (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y)) ∂frameVolume f.toFun ≤
          ENNReal.ofReal (3 * g t) +
            ENNReal.ofReal 2 * ∫⁻ y, ∑ i, ‖S.toFun (timeSlice D t) i y‖ₑ ^ 2
              ∂frameVolume f.toFun := fun t hts => by
      have h3 : Continuous fun y => ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
          D 0 i.succ (t, y)‖ ^ 2 := continuous_finsetSum _ fun i _ =>
        (hD.continuous_curvature_zero_succ f.isFrame isOpen_univ (mem_univ t) i).norm.pow 2
      have h4 := (h3.integrable_of_hasCompactSupport (μ := frameVolume f.toFun)
        (.of_compactSpace _)).const_mul 3
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal h4 (.of_forall fun y =>
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left (h3.const_mul 3).measurable.ennreal_ofReal]
      refine lintegral_mono fun y => ?_
      have h5 : ∑ i, ‖S.toFun (timeSlice D t) i y‖ₑ ^ 2 =
          ENNReal.ofReal (∑ i, ‖S.toFun (timeSlice D t) i y‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        exact Finset.sum_congr rfl fun i _ => by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [h5, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hen t (Ioc_subset_Icc_self hts), energyDensity, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h7 := h0' t (Ioc_subset_Icc_self hts) i y
      rw [add_right_comm, add_eq_zero_iff_eq_neg'] at h7
      rw [h7, norm_neg]
      have h8 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (curvature
        (isLocalFrameOn_cylinderFrame f.isFrame) D 0 i.succ (t, y)) (S.toFun (timeSlice D t) i y)) 2
      nlinarith [sq_nonneg (‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) D 0 i.succ (t, y)‖ -
        ‖S.toFun (timeSlice D t) i y‖)]
    refine (setLIntegral_mono' measurableSet_Ioc h2).trans ?_
    rw [lintegral_add_left' (hg.const_mul 3).1.aemeasurable.ennreal_ofReal,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        (hg.const_mul 3) (.of_forall fun t => mul_nonneg (by norm_num) (hg0 t)), integral_const_mul,
      ← intervalIntegral.integral_of_le hab]
    refine (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF (by norm_num)))
      (mul_le_mul_right h1 _)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h1 := h k l (n₂ - n₁) (by
      simp only [val] at h1
      linarith)
    refine Or.inr ?_
    have h2 : ∫ t in Ioc a b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y)
        ∂frameVolume f.toFun = 2 * Real.pi ^ 2 * (chernSimons f (C b) - chernSimons f (C a)) := by
      rw [← hcharge, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => integral_congr_ae
        (.of_forall fun y => hch t (Ioc_subset_Icc_self ht) y)
    rw [h2, inv_mul_cancel_left₀ (by positivity)]
    push_cast at h1
    linarith [(abs_le.1 hn₂).1, (abs_le.1 hn₁).2]

end FurtherProofs.PropertyP
