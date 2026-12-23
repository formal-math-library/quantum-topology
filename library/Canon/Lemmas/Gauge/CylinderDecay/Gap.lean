/-
The L² gap of a connection in nearly flat gauges with an acyclic limit.
-/
import Canon.Lemmas.Gauge.CylinderDecay.GapOverlap

/-!
# The gap of a nearly flat connection

If a connection is nearly flat, with transitions near an acyclic constant cocycle, then every
one-form is bounded in `L²` by its covariant rotation and divergence.  The form is nearly the
covariant differential of functions that nearly fit together, and Stokes' formula pairs it with
the divergence.

## Main results

* `Gauge.CylinderDecay.Model.exists_stokes_error`: Stokes' formula for functions that nearly fit.
* `Gauge.CylinderDecay.Model.exists_gap_of_isAcyclic`: the gap.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

/-- Young's inequality for a product, with a parameter. -/
theorem mul_le_young {t : ℝ} (ht : 0 < t) (p q : ℝ) : p * q ≤ p ^ 2 / t + t * q ^ 2 := by
  rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
  nlinarith [sq_nonneg (p - t * q), sq_nonneg p, sq_nonneg (t * q)]

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- Opposite changes of trivialisation undo each other. -/
theorem g_g_apply {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) (v : Fib) :
    Y.g δ γ (Y.τ γ δ x) (Y.g γ δ x v) = v := by
  have h1 := Y.g_trans δ γ δ (Y.τ γ δ x) (Y.τ_mem γ δ hx) (by rwa [Y.τ_τ hx])
  rw [Y.g_self δ _ (Y.O_subset δ γ (Y.τ_mem γ δ hx)), Y.τ_τ hx] at h1
  exact (congrArg (fun L : Fib →L[ℝ] Fib => L v) h1).symm

/-- Off the overlap the differential of a function of the partition vanishes. -/
theorem pd_φ_eq_zero {γ δ : ι} {y : Coord} (hQ : y ∈ Y.Q δ) (hy : y ∉ Y.O δ γ) (j : Fin 3) :
    pd j (Y.φ δ γ) y = 0 := by
  have hmin : IsLocalMin (Y.φ δ γ) y := Eventually.of_forall fun z => by
    rw [Y.φ_eq_zero δ γ y hQ hy]
    exact Y.φ_nonneg δ γ z
  simp [pd, hmin.fderiv_eq_zero]

/-- In an inner box the differential of a function of the partition of a system that does not meet
it vanishes. -/
theorem φ_mul_pd_φ_eq_zero {γ δ : ι} (hm : ¬Y.Meets γ δ) (y : Coord) (j : Fin 3) :
    Y.φ δ δ y * pd j (Y.φ δ γ) y = 0 := by
  by_cases h : Y.φ δ δ y = 0
  · simp [h]
  have hy : y ∈ Y.innerBox δ := Y.φ_support δ (subset_tsupport _ (mem_support.2 h))
  have hev : Y.φ δ γ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_openBox _ _).mem_nhds hy] with z hz
    by_contra hz0
    obtain ⟨h1, h2⟩ := Y.mem_of_φ_ne_zero (Y.innerBox_subset_Q δ hz) hz0
    exact hm ⟨Y.τ δ γ z, h2, Y.τ_mem δ γ h1, by rwa [Y.τ_τ h1]⟩
  rw [pd_congr hev j]
  simp [pd]

/-- The two ways to write the differential of one function of the partition times another, on an
overlap, for the weighted components of a one-form paired with a function of one system. -/
theorem pd_φ_mul_swap {u : ι → Fin 3 → Coord → Fib} (hu : Y.IsForm u) {γ δ : ι} {x : Coord}
    (hx : x ∈ Y.O γ δ) (s : Coord → Fib) :
    ∑ i, pd i (Y.φ γ γ) x * (Y.φ γ δ x * ⟪s x, weight (Y.N γ) (u γ) i x⟫) =
      (jac (Y.τ γ δ) x).det * ∑ j, Y.φ δ δ (Y.τ γ δ x) * (pd j (Y.φ δ γ) (Y.τ γ δ x) *
        ⟪Y.g δ γ (Y.τ γ δ x) (s (Y.τ δ γ (Y.τ γ δ x))),
          weight (Y.N δ) (u δ) j (Y.τ γ δ x)⟫) := by
  rw [Y.τ_τ hx]
  have hd : ∀ i, pd i (Y.φ γ γ) x =
      ∑ j, jac (Y.τ γ δ) x i j * pd j (Y.φ δ γ) (Y.τ γ δ x) := fun i => by
    rw [← pd_comp (differentiableAt_of_contDiffOn (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ)
      (Y.O_subset δ γ (Y.τ_mem γ δ hx))) (Y.differentiableAt_τ hx) i]
    refine pd_congr ?_ i
    filter_upwards [(Y.isOpen_O γ δ).mem_nhds hx] with z hz
    exact Y.φ_trans γ δ γ z hz
  have e : ∀ k, ⟪s x, u γ k x⟫ = ∑ l, jac (Y.τ γ δ) x k l *
      ⟪Y.g δ γ (Y.τ γ δ x) (s x), u δ l (Y.τ γ δ x)⟫ := fun k => by
    rw [hu.trans γ δ x hx, ← (Y.g_isRot δ γ _ (Y.τ_mem γ δ hx)).inner_map, Y.g_g_apply hx]
    simp [inner_sum, real_inner_smul_right]
  have ht : ∀ j, ∑ i, jac (Y.τ γ δ) x i j * ⟪s x, weight (Y.N γ) (u γ) i x⟫ =
      (jac (Y.τ γ δ) x).det *
        ⟪Y.g δ γ (Y.τ γ δ x) (s x), weight (Y.N δ) (u δ) j (Y.τ γ δ x)⟫ := fun j => by
    simp only [weight, inner_sum, real_inner_smul_right, e, Finset.mul_sum, ← mul_assoc,
      Y.N_trans_apply hx, Finset.sum_mul]
    simp only [Fin.sum_univ_three]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => by rw [hd i, Finset.sum_mul],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i, jac (Y.τ γ δ) x i j * pd j (Y.φ δ γ) (Y.τ γ δ x) *
        (Y.φ γ δ x * ⟪s x, weight (Y.N γ) (u γ) i x⟫)
      = pd j (Y.φ δ γ) (Y.τ γ δ x) * Y.φ γ δ x *
          ∑ i, jac (Y.τ γ δ) x i j * ⟪s x, weight (Y.N γ) (u γ) i x⟫ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [ht j, Y.φ_trans γ δ δ x hx]; ring

/-- **Stokes' formula for functions that nearly fit together.**  For functions `η` in nearly flat
gauges the differentials of the partition pair with `⟪k η, N u⟫` to an error that is quadratic in
`u`, in the misfit of `η` and in `ε η`. -/
theorem exists_stokes_error (c : ι → ι → (Fib →L[ℝ] Fib)) :
    ∃ C, 0 ≤ C ∧ ∀ (ε t P H : ℝ) (a a' : ι → Fin 3 → Coord → Fib)
      (k : ι → Coord → (Fib →L[ℝ] Fib)) (u : ι → Fin 3 → Coord → Fib) (η : ι → Coord → Fib),
      0 < t → Y.IsForm u → Y.IsNearlyFlat c ε a k a' → (∀ γ, ContDiff ℝ ∞ (η γ)) →
      0 ≤ P → (∀ γ, (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖η γ x‖ ^ 2) ≤ H) →
      (∀ γ δ, Y.Meets γ δ →
        (∫ y in Icc (Y.lo δ) (Y.hi δ), ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2) ≤ P) →
      |∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * ⟪k γ x (η γ x), weight (Y.N γ) (u γ) i x⟫| ≤
        C * (t * Y.energy u + (P + ε ^ 2 * H) / t) := by
  choose μ hμ Λ hbd using fun δ => exists_weight_bounds (isCompact_Icc (a := Y.lo δ) (b := Y.hi δ))
    (fun i j => (Y.N_smooth δ i j).continuousOn.mono (Y.Icc_subset_Q δ))
    fun x hx => Y.N_pos δ x (Y.Icc_subset_Q δ hx)
  choose CE hCE0 hCE using fun δ =>
    Y.exists_setIntegral_le_energy δ isCompact_Icc (Y.Icc_subset_Q δ)
  choose B hB using fun p : ι × ι × Fin 3 =>
    (isCompact_Icc (a := Y.lo p.2.1) (b := Y.hi p.2.1)).exists_bound_of_continuousOn
      ((contDiffOn_pd (Y.isOpen_Q p.2.1) (Y.φ_smoothOn p.2.1 p.1) p.2.2).continuousOn.mono
        (Y.Icc_subset_Q p.2.1))
  obtain ⟨M, hM0, hM⟩ := exists_uniform_bound (fun p => |B p|) fun p => abs_nonneg _
  obtain ⟨L, hL0, hL⟩ := exists_uniform_bound (fun δ => |Λ δ|) fun δ => abs_nonneg _
  obtain ⟨e, he0, he⟩ := exists_uniform_bound CE hCE0
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  refine ⟨n * (n * (M * (6 + L * e))), by positivity,
    fun ε t P H a a' k u η ht hu hf hη hP hH hfit => ?_⟩
  set E := Y.energy u
  have hE0 : 0 ≤ E := Y.energy_nonneg u
  set s : ι → Coord → Fib := fun γ x => k γ x (η γ x) with hs
  have hsc : ∀ γ, ContDiff ℝ ∞ (s γ) := fun γ => (hf.smooth γ).clm_apply (hη γ)
  set W : ι → Fin 3 → Coord → ℝ := fun γ i x => ⟪s γ x, weight (Y.N γ) (u γ) i x⟫ with hW
  have hWc : ∀ γ i, ContinuousOn (W γ i) (Y.Q γ) := fun γ i =>
    (hsc γ).continuous.continuousOn.inner (Y.contDiffOn_weight hu γ i).continuousOn
  set G : ι → ι → Coord → ℝ := fun γ δ y => ∑ j, Y.φ δ δ y * (pd j (Y.φ δ γ) y *
    ⟪Y.g δ γ y (s γ (Y.τ δ γ y)), weight (Y.N δ) (u δ) j y⟫) with hG
  set G₀ : ι → ι → Coord → ℝ := fun γ δ y => ∑ j, Y.φ δ δ y * (pd j (Y.φ δ γ) y *
    ⟪s δ y, weight (Y.N δ) (u δ) j y⟫) with hG₀
  have hG0 : ∀ γ δ, ¬Y.Meets γ δ → G γ δ = 0 ∧ G₀ γ δ = 0 := fun γ δ hm => by
    constructor <;> funext y <;>
      exact Finset.sum_eq_zero fun j _ => by
        rw [← mul_assoc, Y.φ_mul_pd_φ_eq_zero hm y j, zero_mul]
  have hGint : ∀ γ δ, Integrable (G γ δ) := by
    intro γ δ
    by_cases hm : Y.Meets γ δ
    · refine integrable_finsetSum _ fun j _ => ?_
      have hsub := (Y.meets_near hm).1
      refine integrable_mul_of_tsupport_subset (Y.isOpen_O δ γ) (Y.φ_smooth δ).continuous
        (Y.hasCompactSupport_φ δ) ?_
        (((Y.φ_support δ).trans (openBox_subset_Icc _ _)).trans hsub)
      refine ((contDiffOn_pd (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ) j).continuousOn.mono
        (Y.O_subset δ γ)).mul ?_
      exact ((Y.g_smooth δ γ).continuousOn.clm_apply ((hsc γ).continuous.comp_continuousOn
        (Y.τ_smooth δ γ).continuousOn)).inner
          ((Y.contDiffOn_weight hu δ j).continuousOn.mono (Y.O_subset δ γ))
    · rw [(hG0 γ δ hm).1]
      exact integrable_zero _ _ _
  have hG₀int : ∀ γ δ, Integrable (G₀ γ δ) := fun γ δ =>
    integrable_finsetSum _ fun j _ => Y.integrable_φ_mul
      ((contDiffOn_pd (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ) j).continuousOn.mul (hWc δ j))
  have hsupp : ∀ γ i, tsupport (pd i (Y.φ γ γ)) ⊆ Y.Q γ := fun γ i =>
    (tsupport_pd_subset _ i).trans (Y.tsupport_φ_subset γ)
  have hint : ∀ γ δ i, Integrable fun x => pd i (Y.φ γ γ) x * (Y.φ γ δ x * W γ i x) :=
    fun γ δ i => integrable_mul_of_tsupport_subset (Y.isOpen_Q γ)
      (contDiff_pd (Y.φ_smooth γ) i).continuous
      ((Y.hasCompactSupport_φ γ).of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset _ i))
      ((Y.φ_smoothOn γ δ).continuousOn.mul (hWc γ i)) (hsupp γ i)
  have hsplit : ∀ γ i, ∫ x, pd i (Y.φ γ γ) x * W γ i x =
      ∑ δ, ∫ x, pd i (Y.φ γ γ) x * (Y.φ γ δ x * W γ i x) := by
    intro γ i
    rw [← integral_finsetSum _ fun δ _ => hint γ δ i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Y.Q γ
    · simp only [← Finset.mul_sum, ← Finset.sum_mul, Y.φ_sum γ x hx, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp γ i h)]
  have hswap : ∀ γ δ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * (Y.φ γ δ x * W γ i x) = ∫ y, G γ δ y := by
    intro γ δ
    rw [← integral_finsetSum _ fun i _ => hint γ δ i]
    refine Y.integral_overlap (γ := γ) (δ := δ) (fun x hx => ?_) (fun y hy => ?_)
      fun x hx => Y.pd_φ_mul_swap hu hx (s γ)
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hQ : x ∈ Y.Q γ
      · simp [Y.φ_eq_zero γ δ x hQ hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hQ (hsupp γ i h)]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hQ : y ∈ Y.Q δ
      · simp [Y.pd_φ_eq_zero hQ hy j]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hQ (Y.tsupport_φ_subset δ h)]
  have hzero : ∀ δ, ∑ γ, ∫ y, G₀ γ δ y = 0 := by
    intro δ
    rw [← integral_finsetSum _ fun γ _ => hG₀int γ δ]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Y.Q δ
    · have h1 : (fun z => ∑ γ, Y.φ δ γ z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [(Y.isOpen_Q δ).mem_nhds hy] with z hz using Y.φ_sum δ z hz
      have h2 : ∀ j, ∑ γ, pd j (Y.φ δ γ) y = 0 := fun j => by
        have h3 := h1.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_fun_sum fun γ _ =>
          differentiableAt_of_contDiffOn (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ) hy] at h3
        simpa [pd] using congr($h3 (Pi.single j 1))
      show ∑ γ, G₀ γ δ y = 0
      simp only [hG₀]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by simp [← Finset.mul_sum, ← Finset.sum_mul, h2]
    · simp [hG₀, image_eq_zero_of_notMem_tsupport fun h => hy (Y.tsupport_φ_subset δ h)]
  have hH0 : ∀ δ, 0 ≤ H ∧ ∫ y in Icc (Y.lo δ) (Y.hi δ), ‖η δ y‖ ^ 2 ≤ H := fun δ =>
    ⟨(integral_nonneg fun x => sq_nonneg _).trans (hH δ),
      (setIntegral_mono_set ((hη δ).continuous.norm.pow 2).integrableOn_Icc
        (Eventually.of_forall fun x => sq_nonneg _)
        (LE.le.eventuallyLE (Y.Icc_subset_outer δ))).trans (hH δ)⟩
  have hdiff : ∀ γ δ, |(∫ y, G γ δ y) - ∫ y, G₀ γ δ y| ≤
      M * (6 + L * e) * (t * E + (P + ε ^ 2 * H) / t) := by
    intro γ δ
    have hH' : 0 ≤ H := (hH0 δ).1
    have hS : 0 ≤ t * E + (P + ε ^ 2 * H) / t := by positivity
    by_cases hm : Y.Meets γ δ
    swap
    · rw [(hG0 γ δ hm).1, (hG0 γ δ hm).2, sub_self, abs_zero]
      positivity
    set I := Icc (Y.lo δ) (Y.hi δ)
    have hI : IsCompact I := isCompact_Icc
    set F : Coord → ℝ := fun y => 6 * M / t * ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2 +
      6 * M / t * ε ^ 2 * ‖η δ y‖ ^ 2 + t * M * L * ∑ i, ‖u δ i y‖ ^ 2 with hF
    have c1 : ContinuousOn (fun y => 6 * M / t * ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2) I :=
      continuousOn_const.mul ((((hη γ).continuous.comp_continuousOn
        ((Y.τ_smooth δ γ).continuousOn.mono (Y.meets_near hm).1)).sub
          ((c γ δ).continuous.comp (hη δ).continuous).continuousOn).norm.pow 2)
    have c2 : ContinuousOn (fun y => 6 * M / t * ε ^ 2 * ‖η δ y‖ ^ 2) I :=
      (continuous_const.mul ((hη δ).continuous.norm.pow 2)).continuousOn
    have c3 : ContinuousOn (fun y => t * M * L * ∑ i, ‖u δ i y‖ ^ 2) I :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        ((hu.smooth δ i).continuousOn.mono (Y.Icc_subset_Q δ)).norm.pow 2)
    have c12 : ContinuousOn (fun y => 6 * M / t * ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2 +
        6 * M / t * ε ^ 2 * ‖η δ y‖ ^ 2) I := c1.add c2
    have hout : ∀ y, y ∉ I → G γ δ y - G₀ γ δ y = 0 := fun y hy => by
      simp [hG, hG₀, image_eq_zero_of_notMem_tsupport fun h =>
        hy (openBox_subset_Icc _ _ (Y.φ_support δ h))]
    have hpt : ∀ y ∈ I, |G γ δ y - G₀ γ δ y| ≤ F y := by
      intro y hy
      have hO := (Y.meets_near hm).1 hy
      obtain ⟨hrγ, -⟩ := hf.gauge γ _ (Y.mapsTo_Icc_outer hm hy)
      have hd : ‖Y.g δ γ y (s γ (Y.τ δ γ y)) - s δ y‖ ≤
          ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ + ε * ‖η δ y‖ := by
        rw [← (Y.g_isRot γ δ _ (Y.τ_mem δ γ hO)).norm_map, map_sub, Y.g_g_apply hO]
        have e1 : s γ (Y.τ δ γ y) - Y.g γ δ (Y.τ δ γ y) (s δ y) =
            k γ (Y.τ δ γ y) (η γ (Y.τ δ γ y) - c γ δ (η δ y)) -
              (Y.g γ δ (Y.τ δ γ y) ∘L k δ y - k γ (Y.τ δ γ y) ∘L c γ δ) (η δ y) := by
          simp [hs, map_sub]
        rw [e1]
        refine (norm_sub_le _ _).trans (add_le_add (hrγ.norm_map _).le ?_)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf.near γ δ hm y hy) (norm_nonneg _))
      set p := ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ + ε * ‖η δ y‖
      have hp : 0 ≤ p := (norm_nonneg _).trans hd
      have hj : ∀ j, |Y.φ δ δ y * (pd j (Y.φ δ γ) y *
          ⟪Y.g δ γ y (s γ (Y.τ δ γ y)) - s δ y, weight (Y.N δ) (u δ) j y⟫)| ≤
          M * (p ^ 2 / t + t * ‖weight (Y.N δ) (u δ) j y‖ ^ 2) := by
        intro j
        rw [abs_mul, abs_mul, abs_of_nonneg (Y.φ_nonneg δ δ y)]
        refine (mul_le_of_le_one_left (by positivity) (Y.φ_le_one δ y)).trans ?_
        refine mul_le_mul ?_ ?_ (abs_nonneg _) hM0
        · exact (hB (γ, δ, j) y hy).trans ((le_abs_self _).trans (hM (γ, δ, j)))
        · exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hd
            (norm_nonneg _)).trans (mul_le_young ht _ _))
      have hsum : |G γ δ y - G₀ γ δ y| ≤
          ∑ j, M * (p ^ 2 / t + t * ‖weight (Y.N δ) (u δ) j y‖ ^ 2) := by
        simp only [hG, hG₀, ← Finset.sum_sub_distrib, ← mul_sub, ← inner_sub_left]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j)
      refine hsum.trans ?_
      have h2 : ∑ j, ‖weight (Y.N δ) (u δ) j y‖ ^ 2 ≤ L * ∑ i, ‖u δ i y‖ ^ 2 :=
        ((hbd δ y hy (u δ)).2).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hL δ)) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      have h3 : p ^ 2 ≤ 2 * ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2 +
          2 * (ε * ‖η δ y‖) ^ 2 := by
        nlinarith [sq_nonneg (‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ - ε * ‖η δ y‖)]
      calc ∑ j, M * (p ^ 2 / t + t * ‖weight (Y.N δ) (u δ) j y‖ ^ 2)
          = 3 * M * (p ^ 2 / t) + t * M * ∑ j, ‖weight (Y.N δ) (u δ) j y‖ ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 3 * M * ((2 * ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2 +
              2 * (ε * ‖η δ y‖) ^ 2) / t) + t * M * (L * ∑ i, ‖u δ i y‖ ^ 2) := by
            gcongr
        _ = F y := by simp only [hF]; ring
    calc |(∫ y, G γ δ y) - ∫ y, G₀ γ δ y| = |∫ y in I, (G γ δ y - G₀ γ δ y)| := by
          rw [← integral_sub (hGint γ δ) (hG₀int γ δ),
            setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      _ ≤ ∫ y in I, |G γ δ y - G₀ γ δ y| := abs_integral_le_integral_abs
      _ ≤ ∫ y in I, F y := setIntegral_mono_on ((hGint γ δ).sub (hG₀int γ δ)).abs.integrableOn
          ((c12.add c3).integrableOn_compact hI) measurableSet_Icc hpt
      _ ≤ _ := by
          simp only [hF]
          rw [integral_add (c12.integrableOn_compact hI) (c3.integrableOn_compact hI),
            integral_add (c1.integrableOn_compact hI) (c2.integrableOn_compact hI),
            integral_const_mul, integral_const_mul, integral_const_mul]
          have hu0 := (hCE δ u hu).trans (mul_le_mul_of_nonneg_right (he δ) hE0)
          calc 6 * M / t * (∫ y in I, ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2) +
                6 * M / t * ε ^ 2 * (∫ y in I, ‖η δ y‖ ^ 2) +
                t * M * L * (∫ y in I, ∑ i, ‖u δ i y‖ ^ 2)
              ≤ 6 * M / t * P + 6 * M / t * ε ^ 2 * H + t * M * L * (e * E) := by
                gcongr
                · exact hfit γ δ hm
                · exact (hH0 δ).2
            _ ≤ _ := by
                have a1 : 0 ≤ M * (L * e) * ((P + ε ^ 2 * H) / t) := by positivity
                have a2 : 0 ≤ 6 * M * (t * E) := by positivity
                have a3 : 6 * M / t * P + 6 * M / t * ε ^ 2 * H + t * M * L * (e * E) =
                    6 * M * ((P + ε ^ 2 * H) / t) + M * (L * e) * (t * E) := by ring
                rw [a3]
                linarith
  calc |∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * W γ i x|
      = |∑ δ, ∑ γ, ((∫ y, G γ δ y) - ∫ y, G₀ γ δ y)| := by
        simp only [Finset.sum_sub_distrib, hzero, sub_zero]
        congr 1
        calc ∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * W γ i x
            = ∑ γ, ∑ δ, ∫ y, G γ δ y := Finset.sum_congr rfl fun γ _ => by
              simp only [hsplit]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun δ _ => hswap γ δ
          _ = _ := Finset.sum_comm
    _ ≤ ∑ _δ : ι, ∑ _γ : ι, M * (6 + L * e) * (t * E + (P + ε ^ 2 * H) / t) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => hdiff γ δ))
    _ = _ := by simp [hn]; ring

/-- The energy is the integral of a divergence up to an error bounded on the outer boxes. -/
theorem exists_energy_le_stokes (c : ι → ι → (Fib →L[ℝ] Fib)) :
    ∃ C, 0 ≤ C ∧ ∀ (ε t P H : ℝ) (a a' : ι → Fin 3 → Coord → Fib)
      (k : ι → Coord → (Fib →L[ℝ] Fib)) (u w : ι → Fin 3 → Coord → Fib) (η : ι → Coord → Fib),
      0 < t → Y.IsConn a → Y.IsForm u → Y.IsNearlyFlat c ε a k a' →
      (∀ γ i, ContDiff ℝ ∞ (w γ i)) →
      (∀ γ, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ∀ i, k γ x (w γ i x) = u γ i x) →
      (∀ γ, ContDiff ℝ ∞ (η γ)) →
      (∀ γ, (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖pd i (η γ) x - w γ i x‖ ^ 2) ≤ P) →
      (∀ γ, (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖η γ x‖ ^ 2) ≤ H) →
      Y.energy u ≤
        |∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * ⟪k γ x (η γ x), weight (Y.N γ) (u γ) i x⟫| +
        C * (t * (Y.energy u + H) + (P + ε ^ 2 * H) / t) +
        (∑ γ, ∫ x in Icc (Y.lo' γ) (Y.hi' γ),
          ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2) / t := by
  choose μ hμ Λ hbd using fun γ =>
    exists_weight_bounds (isCompact_Icc (a := Y.lo' γ) (b := Y.hi' γ))
      (fun i j => (Y.N_smooth γ i j).continuousOn.mono (Y.outer_subset γ))
      fun x hx => Y.N_pos γ x (Y.outer_subset γ hx)
  choose CE hCE0 hCE using fun γ =>
    Y.exists_setIntegral_le_energy γ isCompact_Icc (Y.outer_subset γ)
  obtain ⟨L, hL0, hL⟩ := exists_uniform_bound (fun γ => |Λ γ|) fun γ => abs_nonneg _
  obtain ⟨e, he0, he⟩ := exists_uniform_bound CE hCE0
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  refine ⟨n * (7 + L * e), by positivity,
    fun ε t P H a a' k u w η ht ha hu hf hw hkw hη hP hH => ?_⟩
  set E := Y.energy u with hE
  have hE0 : 0 ≤ E := Y.energy_nonneg u
  set W : ι → Fin 3 → Coord → ℝ := fun γ i x =>
    ⟪k γ x (η γ x), weight (Y.N γ) (u γ) i x⟫ with hW
  have hWs : ∀ γ i, ContDiffOn ℝ ∞ (W γ i) (Y.Q γ) := fun γ i =>
    ((hf.smooth γ).clm_apply (hη γ)).contDiffOn.inner ℝ (Y.contDiffOn_weight hu γ i)
  have hD : ∀ γ, ContinuousOn (fun x => ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2) (Y.Q γ) :=
    fun γ => (continuousOn_finsetSum _ fun i _ => (contDiffOn_covd (Y.isOpen_Q γ) (ha.smooth γ)
      (Y.contDiffOn_weight hu γ i) i).continuousOn).norm.pow 2
  set F : ι → Coord → ℝ := fun γ x => (t + 6 / t * ε ^ 2) * ‖η γ x‖ ^ 2 +
    ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2 / t + t * L * (∑ i, ‖u γ i x‖ ^ 2) +
      2 / t * ∑ i, ‖pd i (η γ) x - w γ i x‖ ^ 2 with hF
  have k1 : ∀ γ, Continuous fun x => (t + 6 / t * ε ^ 2) * ‖η γ x‖ ^ 2 := fun γ =>
    continuous_const.mul ((hη γ).continuous.norm.pow 2)
  have k4 : ∀ γ, Continuous fun x => 2 / t * ∑ i, ‖pd i (η γ) x - w γ i x‖ ^ 2 := fun γ =>
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((contDiff_pd (hη γ) i).sub (hw γ i)).continuous.norm.pow 2)
  have k2 : ∀ γ, ContinuousOn
      (fun x => ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2 / t) (Y.Q γ) := fun γ =>
    (hD γ).div_const t
  have k3 : ∀ γ, ContinuousOn (fun x => t * L * ∑ i, ‖u γ i x‖ ^ 2) (Y.Q γ) := fun γ =>
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      (hu.smooth γ i).continuousOn.norm.pow 2)
  have k12 : ∀ γ, ContinuousOn (fun x => (t + 6 / t * ε ^ 2) * ‖η γ x‖ ^ 2 +
      ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2 / t) (Y.Q γ) := fun γ =>
    (k1 γ).continuousOn.add (k2 γ)
  have k123 : ∀ γ, ContinuousOn (fun x => (t + 6 / t * ε ^ 2) * ‖η γ x‖ ^ 2 +
      ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2 / t + t * L * ∑ i, ‖u γ i x‖ ^ 2) (Y.Q γ) :=
    fun γ => (k12 γ).add (k3 γ)
  have hFc : ∀ γ, ContinuousOn (F γ) (Y.Q γ) := fun γ => (k123 γ).add (k4 γ).continuousOn
  have hF0 : ∀ γ x, 0 ≤ F γ x := fun γ x => by simp only [hF]; positivity
  have hpt : ∀ γ x, Y.φ γ γ x * Y.density u u γ x ≤
      Y.φ γ γ x * (∑ i, pd i (W γ i) x) + Y.φ γ γ x * F γ x := by
    intro γ x
    by_cases hx : x ∈ Y.innerBox γ
    swap
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.φ_support γ h)]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Y.φ_nonneg γ γ x)
    have hxQ := Y.innerBox_subset_Q γ hx
    have hx' : x ∈ Icc (Y.lo' γ) (Y.hi' γ) :=
      Y.Icc_subset_outer γ (openBox_subset_Icc _ _ hx)
    obtain ⟨hr, hrel⟩ := hf.gauge γ x hx'
    have dk := (hf.smooth γ).differentiable (by simp) x
    have de := (hη γ).differentiable (by simp) x
    set N' := fun i => weight (Y.N γ) (u γ) i x with hN'
    set q := fun i => br (a' γ i x) (η γ x) + (pd i (η γ) x - w γ i x) with hq
    have e1 : ∑ i, pd i (W γ i) x = Y.density u u γ x + (∑ i, ⟪k γ x (q i), N' i⟫) +
        ⟪k γ x (η γ x), covDiv (a γ) (weight (Y.N γ) (u γ)) x⟫ := by
      have e2 : ∀ i, pd i (W γ i) x = ⟪u γ i x, N' i⟫ + ⟪k γ x (q i), N' i⟫ +
          ⟪k γ x (η γ x), covd (a γ) i (weight (Y.N γ) (u γ) i) x⟫ := fun i => by
        rw [hW, pd_inner_covd (a := a γ) (dk.clm_apply de)
          (differentiableAt_of_contDiffOn (Y.isOpen_Q γ) (Y.contDiffOn_weight hu γ i) hxQ) i,
          covd_gauge dk de (hrel i)]
        simp only [hq, hN', map_add, map_sub, inner_add_left, inner_sub_left, hkw γ x hx' i]
        ring
      simp only [e2, Finset.sum_add_distrib, covDiv, inner_sum]
      rfl
    have b1 : |⟪k γ x (η γ x), covDiv (a γ) (weight (Y.N γ) (u γ)) x⟫| ≤
        t * ‖η γ x‖ ^ 2 + ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2 / t := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hr.norm_map, mul_comm, add_comm]
      exact mul_le_young ht _ _
    have b2 : ∀ i, |⟪k γ x (q i), N' i⟫| ≤
        (2 * ε ^ 2 * ‖η γ x‖ ^ 2 + 2 * ‖pd i (η γ) x - w γ i x‖ ^ 2) / t +
          t * ‖N' i‖ ^ 2 := fun i => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hr.norm_map]
      refine (mul_le_young ht _ _).trans (add_le_add (div_le_div_of_nonneg_right ?_ ht.le) le_rfl)
      refine (norm_add_sq_le_two _ _).trans (add_le_add ?_ le_rfl)
      have h1 : ‖br (a' γ i x) (η γ x)‖ ≤ ε * ‖η γ x‖ :=
        (norm_br_le _ _).trans (mul_le_mul_of_nonneg_right (hf.small γ i x hx') (norm_nonneg _))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
    have b3 : ∑ i, ‖N' i‖ ^ 2 ≤ L * ∑ i, ‖u γ i x‖ ^ 2 :=
      ((hbd γ x hx' (u γ)).2).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hL γ)) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have b4 : |∑ i, ⟪k γ x (q i), N' i⟫| ≤ 6 / t * ε ^ 2 * ‖η γ x‖ ^ 2 +
        2 / t * (∑ i, ‖pd i (η γ) x - w γ i x‖ ^ 2) + t * (L * ∑ i, ‖u γ i x‖ ^ 2) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => b2 i)).trans ?_
      simp only [add_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left b3 ht.le)).trans_eq ?_
      push_cast
      ring
    rw [e1]
    simp only [hF]
    linarith [neg_abs_le (∑ i, ⟪k γ x (q i), N' i⟫),
      neg_abs_le ⟪k γ x (η γ x), covDiv (a γ) (weight (Y.N γ) (u γ)) x⟫]
  have hint1 : ∀ γ i, Integrable fun x => Y.φ γ γ x * pd i (W γ i) x := fun γ i =>
    Y.integrable_φ_mul (contDiffOn_pd (Y.isOpen_Q γ) (hWs γ i) i).continuousOn
  have hterm : ∀ γ, ∫ x, Y.φ γ γ x * Y.density u u γ x ≤
      (-∑ i, ∫ x, pd i (Y.φ γ γ) x * W γ i x) + ∫ x in Icc (Y.lo' γ) (Y.hi' γ), F γ x := by
    intro γ
    have i1 : Integrable fun x => Y.φ γ γ x * ∑ i, pd i (W γ i) x := by
      simp only [Finset.mul_sum]
      exact integrable_finsetSum _ fun i _ => hint1 γ i
    have i2 : Integrable fun x => Y.φ γ γ x * F γ x := Y.integrable_φ_mul (hFc γ)
    calc ∫ x, Y.φ γ γ x * Y.density u u γ x
        ≤ ∫ x, (Y.φ γ γ x * (∑ i, pd i (W γ i) x) + Y.φ γ γ x * F γ x) :=
          integral_mono (Y.integrable_φ_mul (Y.continuousOn_density hu hu γ)) (i1.add i2) (hpt γ)
      _ ≤ _ := by
          rw [integral_add i1 i2]
          refine add_le_add (le_of_eq ?_) ?_
          · simp only [Finset.mul_sum]
            rw [integral_finsetSum _ fun i _ => hint1 γ i, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => integral_mul_pd (Y.isOpen_Q γ) (Y.φ_smooth γ)
              (Y.hasCompactSupport_φ γ) (hWs γ i) (Y.tsupport_φ_subset γ) i
          · exact integral_mul_le_setIntegral (Y.isOpen_Q γ) isCompact_Icc (Y.outer_subset γ)
              (Y.φ_smooth γ).continuous (((Y.φ_support γ).trans (openBox_subset_Icc _ _)).trans
                (Y.Icc_subset_outer γ)) (Y.φ_le_one γ) (hFc γ) (hF0 γ)
  have hFint : ∀ γ, ∫ x in Icc (Y.lo' γ) (Y.hi' γ), F γ x ≤
      (7 + L * e) * (t * (E + H) + (P + ε ^ 2 * H) / t) +
        (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2) / t := by
    intro γ
    have hK : IsCompact (Icc (Y.lo' γ) (Y.hi' γ)) := isCompact_Icc
    have hP0 : 0 ≤ P := (integral_nonneg fun x => by positivity).trans (hP γ)
    have hH0 : 0 ≤ H := (integral_nonneg fun x => sq_nonneg _).trans (hH γ)
    simp only [hF]
    rw [integral_add ((k123 γ).mono (Y.outer_subset γ) |>.integrableOn_compact hK)
        (k4 γ).integrableOn_Icc,
      integral_add ((k12 γ).mono (Y.outer_subset γ) |>.integrableOn_compact hK)
        ((k3 γ).mono (Y.outer_subset γ) |>.integrableOn_compact hK),
      integral_add (k1 γ).integrableOn_Icc
        ((k2 γ).mono (Y.outer_subset γ) |>.integrableOn_compact hK),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_div]
    have n1 : (t + 6 / t * ε ^ 2) * (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖η γ x‖ ^ 2) ≤
        t * H + 6 * (ε ^ 2 * H / t) :=
      (mul_le_mul_of_nonneg_left (hH γ) (by positivity)).trans_eq (by ring)
    have n2 : t * L * (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖u γ i x‖ ^ 2) ≤ L * e * (t * E) :=
      (mul_le_mul_of_nonneg_left ((hCE γ u hu).trans (mul_le_mul_of_nonneg_right (he γ) hE0))
        (by positivity)).trans_eq (by ring)
    have n3 : 2 / t * (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖pd i (η γ) x - w γ i x‖ ^ 2) ≤
        2 * (P / t) := (mul_le_mul_of_nonneg_left (hP γ) (by positivity)).trans_eq (by ring)
    have p1 : 0 ≤ t * E := by positivity
    have p2 : 0 ≤ t * H := by positivity
    have p3 : 0 ≤ P / t := by positivity
    have p4 : 0 ≤ ε ^ 2 * H / t := by positivity
    have p5 : 0 ≤ L * e := by positivity
    rw [add_div]
    nlinarith [mul_nonneg p5 p2, mul_nonneg p5 p3, mul_nonneg p5 p4]
  calc Y.energy u = ∑ γ, ∫ x, Y.φ γ γ x * Y.density u u γ x := rfl
    _ ≤ ∑ γ, ((-∑ i, ∫ x, pd i (Y.φ γ γ) x * W γ i x) +
          ((7 + L * e) * (t * (E + H) + (P + ε ^ 2 * H) / t) +
            (∫ x in Icc (Y.lo' γ) (Y.hi' γ),
              ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2) / t)) :=
        Finset.sum_le_sum fun γ _ => (hterm γ).trans (add_le_add le_rfl (hFint γ))
    _ ≤ _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, ← hn]
        linarith [neg_le_abs (∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * W γ i x)]

/-- **The gap.**  In nearly flat gauges near an acyclic flat bundle the energy of a one-form is
bounded by its covariant rotation and divergence. -/
theorem exists_gap_of_isAcyclic {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c)
    (hac : Y.IsAcyclic c) :
    ∃ ε > 0, ∃ C : ℝ, ∀ (a : ι → Fin 3 → Coord → Fib) (k : ι → Coord → (Fib →L[ℝ] Fib))
      (a' : ι → Fin 3 → Coord → Fib) (u : ι → Fin 3 → Coord → Fib),
      Y.IsConn a → Y.IsForm u → (∀ γ, ContDiff ℝ ∞ (k γ)) → (∀ γ i, ContDiff ℝ ∞ (a' γ i)) →
      (∀ γ, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), IsRot (k γ x) ∧ ∀ i v,
        pd i (k γ) x v + br (a γ i x) (k γ x v) = k γ x (br (a' γ i x) v)) →
      (∀ γ i, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ‖a' γ i x‖ ≤ ε) →
      (∀ γ δ, Y.Meets γ δ → ∀ x ∈ Icc (Y.lo δ) (Y.hi δ),
        ‖Y.g γ δ (Y.τ δ γ x) ∘L k δ x - k γ (Y.τ δ γ x) ∘L c γ δ‖ ≤ ε) →
      Y.energy u ≤ C * ∑ γ, ((∑ i, ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covRot (a γ) (u γ) i x‖ ^ 2) +
        ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covDiv (a γ) (weight (Y.N γ) (u γ)) x‖ ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := Y.exists_adjusted_primitives hc hac
  obtain ⟨S, hS0, hS⟩ := Y.exists_stokes_error c
  obtain ⟨T, hT0, hT⟩ := Y.exists_energy_le_stokes c
  set K := S * (1 + 3 * A) + T * (1 + 4 * A) with hK
  have hK0 : 0 ≤ K := by positivity
  set t := (4 * (K + 1))⁻¹ with htdef
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨t, ht, 2 * (K + 1) / t, fun a k a' u ha hu hk _ hgauge hsmall hnear => ?_⟩
  have hf : Y.IsNearlyFlat c t a k a' := ⟨hk, hgauge, hsmall, hnear⟩
  obtain ⟨w, η, hw, hkw, hη, hPη, hHη, hfit⟩ := hA t a a' k u ha hu hf
  set E := Y.energy u
  have hE0 : 0 ≤ E := Y.energy_nonneg u
  set R := ∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2
  set D := ∑ δ, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covDiv (a δ) (weight (Y.N δ) (u δ)) x‖ ^ 2
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => sq_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun δ _ => integral_nonneg fun x => sq_nonneg _
  set X := R + t ^ 2 * E
  have hX0 : 0 ≤ X := by positivity
  have h1 := hS t t (A * X) (A * (E + X)) a a' k u η ht hu hf hη (by positivity) hHη hfit
  have h2 := hT t t (A * X) (A * (E + X)) a a' k u w η ht ha hu hf hw hkw hη hPη hHη
  set q := X / t with hq
  have hq0 : 0 ≤ q := by positivity
  have hXq : X ≤ q := le_div_self hX0 ht ht1
  have htX : t * X ≤ q := (mul_le_of_le_one_left hX0 ht1).trans hXq
  have e1 : (A * X + t ^ 2 * (A * (E + X))) / t = A * q + A * (t * E) + A * (t * X) := by
    rw [hq]
    field_simp
    ring
  rw [e1] at h1 h2
  have htE : 0 ≤ t * E := by positivity
  have h3 : E ≤ K * (t * E + q) + D / t := by
    have a1 := mul_le_mul_of_nonneg_left htX (mul_nonneg hS0 hA0)
    have a2 := mul_le_mul_of_nonneg_left htX (mul_nonneg hT0 hA0)
    have s1 : 0 ≤ S * q := by positivity
    have s2 : 0 ≤ T * q := by positivity
    have s3 : 0 ≤ S * A * (t * E) := by positivity
    have s4 : 0 ≤ T * A * (t * E) := by positivity
    have s5 : 0 ≤ S * A * q := by positivity
    have s6 : 0 ≤ T * A * q := by positivity
    rw [hK]
    linarith
  have hq2 : q = R / t + t * E := by
    rw [hq]
    field_simp
    ring
  have hKt : K * (t * E) ≤ E / 4 := by
    have : K * t ≤ 1 / 4 := by
      rw [htdef, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  have h4 : E ≤ 2 * ((K * R + D) / t) := by
    rw [hq2] at h3
    rw [add_div]
    have : K * (R / t) = K * R / t := by ring
    linarith
  calc E ≤ 2 * ((K * R + D) / t) := h4
    _ ≤ 2 * (K + 1) / t * (R + D) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ ht.le
        linarith [mul_nonneg hK0 hD0]
    _ = _ := by rw [← Finset.sum_add_distrib]

end Model

end Gauge.CylinderDecay

end
