/-
Cauchy sequences of paths of functions in the norms of order zero and one on the cylinder.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.BoundedFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Scales

/-!
# Cauchy sequences of paths

Products of paths of functions on a closed three-manifold are not bounded in the norm of order one
on the cylinder.  They are continuous if one factor stays bounded, or is constant on the slices.

## Main definitions

* `FurtherProofs.MonopoleKnot.firstDeriv e j u`: the path `u` or a derivative of it.
* `FurtherProofs.MonopoleKnot.IsCauchyPath e k u`: Cauchy sequences in the norm of order `k`.

## Main results

* `FurtherProofs.MonopoleKnot.IsCauchyPath.comp`: bounded functions of a Cauchy sequence.
* `FurtherProofs.MonopoleKnot.IsCauchyPath.smul`: products with functions of the time.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {k : ℕ}

/-- The path `u` or its derivative in the time or along a vector field of the frame. -/
def firstDeriv (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) :
    Option (Option (Fin 3)) → (ℝ → Y → V) → ℝ → Y → V
  | none, u => u
  | some i, u => pathDeriv e i u

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem firstDeriv_sub {u v : ℝ → Y → V} (hu : IsSmoothFunctionFamily u)
    (hv : IsSmoothFunctionFamily v) (j : Option (Option (Fin 3))) :
    firstDeriv e j (fun t y => u t y - v t y) =
      fun t y => firstDeriv e j u t y - firstDeriv e j v t y := by
  cases j
  exacts [rfl, pathDeriv_sub hu hv _]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem IsSmoothFunctionFamily.firstDeriv (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) (j : Option (Option (Fin 3))) :
    IsSmoothFunctionFamily (firstDeriv e j u) := by
  cases j
  exacts [hu, hu.pathDeriv he _]

/-- The size of order one is the sum of the sizes of order zero of the derivatives. -/
theorem pathSize_one (u : ℝ → Y → V) : pathSize e (cylinderMeasure e) Finset.univ 1 u =
    ∑ j, pathSize e (cylinderMeasure e) Finset.univ 0 (firstDeriv e j u) := by
  rw [Fintype.sum_option]
  rfl

theorem pathSize_firstDeriv_le (u : ℝ → Y → V) (j : Option (Option (Fin 3))) :
    pathSize e (cylinderMeasure e) Finset.univ 0 (firstDeriv e j u) ≤
      pathSize e (cylinderMeasure e) Finset.univ 1 u := by
  rw [pathSize_one]
  exact Finset.single_le_sum (f := fun j => pathSize e (cylinderMeasure e) Finset.univ 0
    (firstDeriv e j u)) (fun _ _ => zero_le) (Finset.mem_univ j)

/-- The paths `u n` form a Cauchy sequence in the norm of order `k` on the cylinder. -/
def IsCauchyPath (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (k : ℕ) (u : ℕ → ℝ → Y → V) : Prop :=
  Tendsto (fun p : ℕ × ℕ => pathSize e (cylinderMeasure e) Finset.univ k
    fun t y => u p.1 t y - u p.2 t y) atTop (𝓝 0)

/-- A sequence whose increments are bounded by those of a Cauchy sequence. -/
theorem IsCauchyPath.of_le {u : ℕ → ℝ → Y → V} {v : ℕ → ℝ → Y → V'} {j : ℕ}
    (hu : IsCauchyPath e j u) {C : ℝ≥0} (h : ∀ n m,
      pathSize e (cylinderMeasure e) Finset.univ k (fun t y => v n t y - v m t y) ≤
        C * pathSize e (cylinderMeasure e) Finset.univ j fun t y => u n t y - u m t y) :
    IsCauchyPath e k v := by
  have h1 := ENNReal.Tendsto.const_mul hu (.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun p => h p.1 p.2

variable (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)

/-- The product with a bounded function in square mean. -/
theorem pathSize_zero_mul_le {f x : ℝ → Y → ℝ} {M : ℝ≥0} (hf : ∀ t y, |f t y| ≤ M) :
    pathSize e (cylinderMeasure e) Finset.univ 0 (fun t y => f t y * x t y) ≤
      M ^ 2 * pathSize e (cylinderMeasure e) Finset.univ 0 x := by
  simp only [pathSize]
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  rw [enorm_mul, mul_pow]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hf p.1 p.2)

/-- **Products with a bounded Cauchy sequence** `f`.  The size `T` of the increments of `f n * x n`
tends to zero if it does so for the products of the increments of `x` and bounded functions. -/
theorem IsCauchyPath.tendsto_mul {T : (ℝ → Y → ℝ) → ℝ≥0∞}
    (hT : ∀ x y, IsSmoothFunctionFamily x → IsSmoothFunctionFamily y →
      T (fun t p => x t p + y t p) ≤ 2 * (T x + T y))
    (hT' : ∀ x, IsSmoothFunctionFamily x → ∃ C : ℝ≥0, ∀ f, IsSmoothFunctionFamily f →
      T (fun t y => f t y * x t y) ≤ C * pathSize e (cylinderMeasure e) Finset.univ 0 f)
    {f x : ℕ → ℝ → Y → ℝ} (hfc : IsCauchyPath e 0 f) (hf : ∀ n, IsSmoothFunctionFamily (f n))
    (hx : ∀ n, IsSmoothFunctionFamily (x n)) {M : ℝ} (hM : ∀ n t y, |f n t y| ≤ M)
    (hxc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ g, IsSmoothFunctionFamily g →
      (∀ t y, |g t y| ≤ 2 * M) → T (fun t y => g t y * (x n t y - x m t y)) ≤ ε) :
    Tendsto (fun p : ℕ × ℕ => T fun t y => f p.1 t y * x p.1 t y - f p.2 t y * x p.2 t y) atTop
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hδ : 0 < ε / 10 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨N, hN⟩ := hxc _ hδ
  obtain ⟨C, hC⟩ := hT' (x N) (hx N)
  have h1 := ENNReal.Tendsto.const_mul hfc (.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 _ hδ, eventually_ge_atTop (N, N)]
    with p hp ⟨hp1, hp2⟩
  have hs : ∀ {a b : ℝ → Y → ℝ}, IsSmoothFunctionFamily a → IsSmoothFunctionFamily b →
      IsSmoothFunctionFamily fun t y => a t y * b t y := fun ha hb => ha.smul hb
  have hM2 : ∀ t y, |f p.1 t y| ≤ 2 * M := fun t y => by
    linarith [hM p.1 t y, abs_nonneg (f p.1 t y)]
  have hM3 : ∀ t y, |f p.1 t y - f p.2 t y| ≤ 2 * M := fun t y => by
    linarith [abs_sub (f p.1 t y) (f p.2 t y), hM p.1 t y, hM p.2 t y]
  have hd := (hf p.1).sub (hf p.2)
  calc _ = T fun t y => f p.1 t y * (x p.1 t y - x p.2 t y) + ((f p.1 t y - f p.2 t y) *
        (x p.2 t y - x N t y) + (f p.1 t y - f p.2 t y) * x N t y) :=
        congrArg T (funext fun t => funext fun y => by ring)
    _ ≤ 2 * (ε / 10 + 2 * (ε / 10 + ε / 10)) := by
        refine (hT _ _ (hs (hf _) ((hx _).sub (hx _))) ((hs hd ((hx _).sub (hx _))).add
          (hs hd (hx N)))).trans ?_
        gcongr
        · exact hN _ hp1 _ hp2 _ (hf _) hM2
        · refine (hT _ _ (hs hd ((hx _).sub (hx _))) (hs hd (hx N))).trans ?_
          gcongr
          exacts [hN _ hp2 _ le_rfl _ hd hM3, (hC _ hd).trans hp]
    _ = 10 * (ε / 10) := by ring
    _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)

include he

theorem IsCauchyPath.add {u v : ℕ → ℝ → Y → V} (hu : IsCauchyPath e k u) (hv : IsCauchyPath e k v)
    (hus : ∀ n, IsSmoothFunctionFamily (u n)) (hvs : ∀ n, IsSmoothFunctionFamily (v n)) :
    IsCauchyPath e k fun n t y => u n t y + v n t y := by
  have h1 := ENNReal.Tendsto.const_mul (Tendsto.add hu hv) (.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [add_zero, mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun p => ?_
  simp only [add_sub_add_comm]
  exact pathSize_add_le he k ((hus _).sub (hus _)) ((hvs _).sub (hvs _))

omit he in
/-- Cauchy sequences of order one are those whose derivatives are Cauchy sequences of order zero. -/
theorem isCauchyPath_one_iff {u : ℕ → ℝ → Y → V} (hu : ∀ n, IsSmoothFunctionFamily (u n)) :
    IsCauchyPath e 1 u ↔ ∀ j, IsCauchyPath e 0 fun n => firstDeriv e j (u n) := by
  have h : ∀ p : ℕ × ℕ, pathSize e (cylinderMeasure e) Finset.univ 1
      (fun t y => u p.1 t y - u p.2 t y) = ∑ j, pathSize e (cylinderMeasure e) Finset.univ 0
        fun t y => firstDeriv e j (u p.1) t y - firstDeriv e j (u p.2) t y := fun p => by
    simp only [pathSize_one, firstDeriv_sub (hu _) (hu _)]
  refine ⟨fun h1 j => h1.of_le (C := 1) fun n m => ?_, fun h1 => ?_⟩
  · rw [ENNReal.coe_one, one_mul, h (n, m)]
    exact Finset.single_le_sum (f := fun j => pathSize e (cylinderMeasure e) Finset.univ 0
      fun t y => firstDeriv e j (u n) t y - firstDeriv e j (u m) t y) (fun _ _ => zero_le)
        (Finset.mem_univ j)
  · have h2 := tendsto_finsetSum Finset.univ fun j _ => h1 j
    simp only [Finset.sum_const_zero] at h2
    exact h2.congr fun p => (h p).symm

variable [CompactSpace Y]

/-- Cauchy sequences are bounded. -/
theorem IsCauchyPath.exists_le {u : ℕ → ℝ → Y → V} (hu : IsCauchyPath e k u)
    (hus : ∀ n, IsSmoothFunctionFamily (u n)) :
    ∃ R : ℝ≥0, ∀ n, pathSize e (cylinderMeasure e) Finset.univ k (u n) ≤ R := by
  have hf : ∀ n, pathSize e (cylinderMeasure e) Finset.univ k (u n) ≠ ⊤ := fun n =>
    pathSize_cylinderMeasure_ne_top he k (hus n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hu 1 one_pos)
  set M := max N.1 N.2
  have h1 : ∀ n, M ≤ n → pathSize e (cylinderMeasure e) Finset.univ k (u n) ≤
      2 * (1 + pathSize e (cylinderMeasure e) Finset.univ k (u M)) := fun n hn => by
    have h := pathSize_add_le he (ρ := cylinderMeasure e) (D := Finset.univ) k
      ((hus n).sub (hus M)) (hus M)
    simp only [sub_add_cancel] at h
    exact h.trans (by gcongr; exact hN (n, M) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩)
  have h2 : ∑ n ∈ Finset.range M, pathSize e (cylinderMeasure e) Finset.univ k (u n) +
      2 * (1 + pathSize e (cylinderMeasure e) Finset.univ k (u M)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ => hf n,
      ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨by simp, hf M⟩)⟩
  refine ⟨_, fun n => le_trans ?_ (ENNReal.coe_toNNReal h2).ge⟩
  rcases lt_or_ge n M with hn | hn
  · exact (Finset.single_le_sum (f := fun n => pathSize e (cylinderMeasure e) Finset.univ k (u n))
      (fun _ _ => zero_le) (Finset.mem_range.2 hn)).trans le_self_add
  · exact (h1 n hn).trans le_add_self

/-- The product with a smooth path of functions in square mean. -/
theorem exists_pathSize_zero_mul_le {x : ℝ → Y → ℝ} (hx : IsSmoothFunctionFamily x) :
    ∃ C : ℝ≥0, ∀ f : ℝ → Y → ℝ,
      pathSize e (cylinderMeasure e) Finset.univ 0 (fun t y => f t y * x t y) ≤
        C * pathSize e (cylinderMeasure e) Finset.univ 0 f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ (s := Icc (0 : ℝ) 1)
    (t := (univ : Set Y))).exists_bound_of_continuousOn hx.continuous.continuousOn
  refine ⟨C.toNNReal ^ 2, fun f => ?_⟩
  simp only [pathSize]
  rw [← lintegral_const_mul' _ _ (by simp)]
  have h1 : ∀ᵐ p ∂cylinderMeasure e, p.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  refine lintegral_mono_ae (h1.mono fun p hp => ?_)
  rw [enorm_mul, mul_pow, mul_comm, ENNReal.coe_pow]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC p ⟨hp, mem_univ _⟩)

variable {f x : ℕ → ℝ → Y → ℝ} {M : ℝ≥0}

/-- **Products of a bounded Cauchy sequence with a Cauchy sequence** in square mean. -/
theorem IsCauchyPath.mul (hfc : IsCauchyPath e 0 f) (hf : ∀ n, IsSmoothFunctionFamily (f n))
    (hM : ∀ n t y, |f n t y| ≤ M) (hxc : IsCauchyPath e 0 x)
    (hx : ∀ n, IsSmoothFunctionFamily (x n)) : IsCauchyPath e 0 fun n t y => f n t y * x n t y := by
  refine hfc.tendsto_mul (fun x y => pathSize_add_le he 0) (fun x hx => ?_) hf hx hM fun ε hε => ?_
  · obtain ⟨C, hC⟩ := exists_pathSize_zero_mul_le he hx
    exact ⟨C, fun f _ => hC f⟩
  · have h1 := ENNReal.Tendsto.const_mul hxc (.inr (ENNReal.coe_ne_top (r := (2 * M) ^ 2)))
    rw [mul_zero] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h1 ε hε)
    refine ⟨max N.1 N.2, fun n hn m hm g _ hg => le_trans ?_
      (hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩)⟩
    rw [ENNReal.coe_pow]
    exact pathSize_zero_mul_le hg

/-- **Bounded functions of a Cauchy sequence** in the norm of order one. -/
theorem IsCauchyPath.comp (hfc : IsCauchyPath e 1 f) (hf : ∀ n, IsSmoothFunctionFamily (f n))
    {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ) : IsCauchyPath e 1 fun n t y => φ (f n t y) := by
  have h0 : ∀ {φ : ℝ → ℝ}, IsBoundedSmooth φ → IsCauchyPath e 0 fun n t y => φ (f n t y) :=
    fun {φ} hφ => by
    obtain ⟨C, hC⟩ := hφ.exists_lipschitzWith
    refine ((isCauchyPath_one_iff hf).1 hfc none).of_le (C := C ^ 2) fun n m => ?_
    simp only [pathSize]
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun p => ?_
    rw [ENNReal.coe_pow, ← mul_pow]
    gcongr
    simpa only [edist_eq_enorm_sub, firstDeriv] using hC (f n p.1 p.2) (f m p.1 p.2)
  have hs : ∀ {φ : ℝ → ℝ}, IsBoundedSmooth φ → ∀ n, IsSmoothFunctionFamily fun t y => φ (f n t y) :=
    fun hφ n => hφ.contDiff.contMDiff.comp (hf n)
  refine (isCauchyPath_one_iff (hs hφ)).2 fun j => ?_
  cases j with
  | none => exact h0 hφ
  | some i =>
    simp only [firstDeriv, pathDeriv_comp hφ.contDiff (hf _)]
    obtain ⟨C, hC⟩ := hφ.deriv.exists_abs_le
    exact IsCauchyPath.mul he (h0 hφ.deriv) (hs hφ.deriv) (fun n t y => hC _)
      ((isCauchyPath_one_iff hf).1 hfc (some i)) fun n => (hf n).pathDeriv he i

/-- The size of a bounded function of a path. -/
theorem exists_pathSize_comp_le {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ) : ∃ C : ℝ≥0, ∀ f : ℝ → Y → ℝ,
    IsSmoothFunctionFamily f →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t y => φ (f t y)) ≤
        C * (1 + pathSize e (cylinderMeasure e) Finset.univ 1 f) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  obtain ⟨C, hC⟩ := hφ.exists_abs_le
  obtain ⟨C', hC'⟩ := hφ.deriv.exists_abs_le
  set v := cylinderMeasure e univ
  have hv : (v.toNNReal : ℝ≥0∞) = v := ENNReal.coe_toNNReal (measure_ne_top _ _)
  refine ⟨C ^ 2 * v.toNNReal + C' ^ 2, fun f hf => ?_⟩
  have h1 : ∫⁻ p, ‖φ (f p.1 p.2)‖ₑ ^ 2 ∂cylinderMeasure e ≤ C ^ 2 * v := by
    rw [← lintegral_const]
    refine lintegral_mono fun p => ?_
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hC _)
  have h2 : ∀ i, pathSize e (cylinderMeasure e) Finset.univ 0 (pathDeriv e i fun t y => φ (f t y)) ≤
      C' ^ 2 * pathSize e (cylinderMeasure e) Finset.univ 0 (pathDeriv e i f) := fun i => by
    rw [pathDeriv_comp hφ.contDiff hf]
    exact pathSize_zero_mul_le fun t y => hC' _
  calc _ ≤ C ^ 2 * v * 1 + C' ^ 2 * pathSize e (cylinderMeasure e) Finset.univ 1 f := by
        refine add_le_add (by simpa using h1) ((Finset.sum_le_sum fun i _ => h2 i).trans ?_)
        rw [← Finset.mul_sum]
        exact mul_le_mul' le_rfl le_add_self
    _ ≤ _ := by
        push_cast
        rw [hv, add_mul]
        gcongr
        exacts [le_self_add, le_add_self]

variable [Nonempty Y] [FiniteDimensional ℝ V]

/-- **Products with functions of the time** are bounded in the norm of order one. -/
theorem exists_pathSize_smul_le_of_time : ∃ C : ℝ≥0, ∀ (c : ℝ → ℝ) (g : ℝ → Y → V),
    ContDiff ℝ ∞ c → IsSmoothFunctionFamily g →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t y => c t • g t y) ≤
        C * (pathSize e (cylinderMeasure e) Finset.univ 1 (fun t (_ : Y) => c t) *
          pathSize e (cylinderMeasure e) Finset.univ 1 g) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have := isOpenPosMeasure_frameVolume he
  set v := frameVolume e univ
  have hv0 : v ≠ 0 := (isOpen_univ.measure_pos (frameVolume e) univ_nonempty).ne'
  have hvt : v ≠ ⊤ := measure_ne_top _ _
  have hvi : (v⁻¹.toNNReal : ℝ≥0∞) = v⁻¹ := ENNReal.coe_toNNReal (by simpa using hv0)
  have hQ : ∀ {c : ℝ → ℝ} {g : ℝ → Y → V}, ContDiff ℝ ∞ c → IsSmoothFunctionFamily g →
      pathSize e (cylinderMeasure e) Finset.univ 0 (fun t y => c t • g t y) =
        ∫⁻ t in Icc (0 : ℝ) 1, ‖c t‖ₑ ^ 2 * ∫⁻ y, ‖g t y‖ₑ ^ 2 ∂frameVolume e := by
    intro c g hc hg
    have hs : IsSmoothFunctionFamily fun t y => c t • g t y :=
      (hc.contMDiff.comp contMDiff_fst).smul hg
    refine (lintegral_cylinderMeasure he (f := fun p => ‖c p.1 • g p.1 p.2‖ₑ ^ 2)
      (hs.continuous.enorm.measurable.pow_const 2)).trans (lintegral_congr fun t => ?_)
    simp only [enorm_smul, mul_pow]
    exact lintegral_const_mul' _ _ (by simp)
  have hc0 : ∀ {c : ℝ → ℝ}, ContDiff ℝ ∞ c → ∫⁻ t in Icc (0 : ℝ) 1, ‖c t‖ₑ ^ 2 =
      v⁻¹ * pathSize e (cylinderMeasure e) Finset.univ 0 fun t (_ : Y) => c t := fun {c} hc => by
    have h := lintegral_cylinderMeasure he (f := fun p => ‖c p.1‖ₑ ^ 2)
      ((hc.continuous.comp continuous_fst).enorm.measurable.pow_const 2)
    simp only [lintegral_const] at h
    rw [lintegral_mul_const' _ _ hvt] at h
    rw [pathSize, h, mul_comm, mul_assoc, ENNReal.mul_inv_cancel hv0 hvt, mul_one]
  refine ⟨52 * v⁻¹.toNNReal, fun c g hc hg => ?_⟩
  set S := pathSize e (cylinderMeasure e) Finset.univ 1 fun t (_ : Y) => c t
  set G := pathSize e (cylinderMeasure e) Finset.univ 1 g
  have hcs : IsSmoothFunctionFamily fun t (_ : Y) => c t := hc.contMDiff.comp contMDiff_fst
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hS0 : pathSize e (cylinderMeasure e) Finset.univ 0 (fun t (_ : Y) => c t) ≤ S :=
    pathSize_mono zero_le_one _
  have hS1 : pathSize e (cylinderMeasure e) Finset.univ 0 (fun t (_ : Y) => deriv c t) ≤ S :=
    pathSize_pathDeriv_le (Finset.mem_univ none) _
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ₑ ^ 2 ≤ 4 * v⁻¹ * S := fun t ht => by
    refine (enorm_sq_le_lintegral hc ht).trans ?_
    rw [hc0 hc, hc0 hd]
    calc _ ≤ 2 * (v⁻¹ * S + v⁻¹ * S) := by gcongr
      _ = _ := by ring
  have h2 : ∀ {h : ℝ → Y → V}, IsSmoothFunctionFamily h →
      pathSize e (cylinderMeasure e) Finset.univ 0 (fun t y => c t • h t y) ≤
        4 * v⁻¹ * S * pathSize e (cylinderMeasure e) Finset.univ 0 h := fun {h} hh => by
    rw [hQ hc hh]
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => mul_le_mul' (h1 t ht) le_rfl).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simpa))
      (pathSize_cylinderMeasure_ne_top he 1 hcs))]
    gcongr
    exact (lintegral_cylinderMeasure he (hh.continuous.enorm.measurable.pow_const 2)).ge
  have h3 : pathSize e (cylinderMeasure e) Finset.univ 0 (fun t y => deriv c t • g t y) ≤
      2 * v⁻¹ * S * G := by
    rw [hQ hd hg]
    refine (setLIntegral_mono' measurableSet_Icc fun t ht =>
      mul_le_mul' le_rfl (lintegral_slice_le he hg ht)).trans ?_
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by simp)
      (pathSize_cylinderMeasure_ne_top he 1 hg)), hc0 hd]
    calc _ ≤ v⁻¹ * S * (2 * G) := by gcongr
      _ = _ := by ring
  have h4 : ∀ i, pathSize e (cylinderMeasure e) Finset.univ 0
      (pathDeriv e i fun t y => c t • g t y) ≤ 12 * v⁻¹ * S * G := fun i => by
    have h5 : pathSize e (cylinderMeasure e) Finset.univ 0
        (fun t y => pathDeriv e i (fun t (_ : Y) => c t) t y • g t y) ≤ 2 * v⁻¹ * S * G := by
      cases i with
      | none => exact h3
      | some i =>
        have h6 : pathDeriv e (some i) (fun t (_ : Y) => c t) = fun _ _ => 0 := by
          funext t y
          simp only [pathDeriv, frameDeriv, mfderiv_const]
          rfl
        simp [h6, pathSize]
    rw [pathDeriv_smul hcs hg]
    refine (pathSize_add_le he 0 (hcs.smul (hg.pathDeriv he i))
      ((hcs.pathDeriv he i).smul hg)).trans ?_
    calc _ ≤ 2 * (4 * v⁻¹ * S * G + 2 * v⁻¹ * S * G) := by
          gcongr
          exact (h2 (hg.pathDeriv he i)).trans
            (by gcongr; exact pathSize_pathDeriv_le (Finset.mem_univ i) g)
      _ = _ := by ring
  calc _ ≤ 4 * v⁻¹ * S * G + ∑ _i : Option (Fin 3), 12 * v⁻¹ * S * G :=
        add_le_add ((h2 hg).trans (by gcongr; exact pathSize_mono zero_le_one g))
          (Finset.sum_le_sum fun i _ => h4 i)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [hvi]
        ring

/-- **Products with functions of the time** of Cauchy sequences in the norm of order one. -/
theorem IsCauchyPath.smul {c : ℕ → ℝ → ℝ} {g : ℕ → ℝ → Y → V}
    (hcc : IsCauchyPath e 1 fun n t (_ : Y) => c n t) (hc : ∀ n, ContDiff ℝ ∞ (c n))
    (hgc : IsCauchyPath e 1 g) (hg : ∀ n, IsSmoothFunctionFamily (g n)) :
    IsCauchyPath e 1 fun n t y => c n t • g n t y := by
  obtain ⟨C, hC⟩ := exists_pathSize_smul_le_of_time (V := V) he
  have hcs : ∀ n, IsSmoothFunctionFamily fun t (_ : Y) => c n t := fun n =>
    (hc n).contMDiff.comp contMDiff_fst
  obtain ⟨R, hR⟩ := hcc.exists_le he hcs
  obtain ⟨R', hR'⟩ := hgc.exists_le he hg
  have h1 := ENNReal.Tendsto.const_mul (Tendsto.add
    (ENNReal.Tendsto.const_mul hgc (.inr (ENNReal.coe_ne_top (r := C * R))))
    (ENNReal.Tendsto.const_mul hcc (.inr (ENNReal.coe_ne_top (r := C * R')))))
    (.inr (ENNReal.ofNat_ne_top (n := 2)))
  simp only [mul_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun p => ?_
  have hd : ContDiff ℝ ∞ fun t => c p.1 t - c p.2 t := (hc _).sub (hc _)
  calc _ = pathSize e (cylinderMeasure e) Finset.univ 1 fun t y =>
          c p.1 t • (g p.1 t y - g p.2 t y) + (c p.1 t - c p.2 t) • g p.2 t y :=
        congrArg _ (funext fun t => funext fun y => by module)
    _ ≤ _ := by
        refine (pathSize_add_le he 1 ((hcs p.1).smul ((hg _).sub (hg _)))
          (((hcs p.1).sub (hcs p.2)).smul (hg _))).trans ?_
        push_cast
        gcongr
        · refine (hC _ _ (hc _) ((hg _).sub (hg _))).trans ?_
          rw [mul_assoc]
          gcongr
          exact hR _
        · refine (hC _ _ hd (hg _)).trans ?_
          rw [mul_assoc, mul_comm (R' : ℝ≥0∞)]
          gcongr
          exact hR' _

end FurtherProofs.MonopoleKnot
