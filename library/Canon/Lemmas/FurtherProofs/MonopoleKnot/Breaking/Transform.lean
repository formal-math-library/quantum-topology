/-
Broken limits of trajectories, backwards in time and after a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Breaking
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families

/-!
# Transforms of broken limits

If paths tend to a broken path, the paths run backwards tend to the broken path run backwards, and
their gauge transforms tend to the gauge transform.

## Main results

* `FurtherProofs.MonopoleKnot.TendsToBroken.comp`: subsequences.
* `FurtherProofs.MonopoleKnot.TendsToPath.shift`: translates.
* `FurtherProofs.MonopoleKnot.TendsToBroken.neg`: paths run backwards.
* `FurtherProofs.MonopoleKnot.TendsToBroken.gaugeField`: gauge transforms.
* `FurtherProofs.MonopoleKnot.exists_tendsToBroken_of_gaugeField`: a broken limit of gauge
  transforms gives one of the paths if they converge near one of the times.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The norms of the negative of a function. -/
theorem sobolevSize_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set M) (k : ℕ) (f : M → V) : sobolevSize e K k (-f) = sobolevSize e K k f := by
  induction k generalizing f with
  | zero => exact eLpNorm_neg f 2 _
  | succ k ih =>
    have h (i : ι) : frameDeriv e i (-f) = -frameDeriv e i f := funext fun x => by
      simp only [frameDeriv, mfderiv_neg]
      rfl
    simp only [sobolevSize_succ, h, ih]

/-- **Subsequences** of broken limits, if the times of the limit are those of the sequence. -/
theorem TendsToBroken.comp {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {N : ℕ} {J : ℕ → Set ℝ}
    {τ : Fin N → ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : Fin N → ℝ → MonopoleFloer.Field Y}
    {x : Fin (N + 1) → MonopoleFloer.Field Y} (h : TendsToBroken e J τ z w x) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) (hJ : ∀ i s, (∀ᶠ n in atTop, τ i (χ n) + s ∈ J (χ n)) →
      ∀ᶠ n in atTop, τ i n + s ∈ J n) :
    TendsToBroken e (J ∘ χ) (fun i => τ i ∘ χ) (z ∘ χ) w x where
  mem i _ := h.mem i _
  tendsto_sub i j hij := (h.tendsto_sub i j hij).comp hχ
  tendsToPath i a ha b hb k := (h.tendsToPath i a (hJ i a ha) b (hJ i b hb) k).comp hχ
  tendsto_between k ε hε := (h.tendsto_between k ε hε).imp fun _ hR => hχ.eventually hR

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

omit [T2Space Y] in
/-- **The norms do not change** if the time runs backwards. -/
theorem sobolevSize_comp_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (ℝ × Y)} (hK : MeasurableSet K) (k : ℕ)
    {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) :
    sobolevSize (cylinderFrame e) ((fun p : ℝ × Y => (-p.1, p.2)) ⁻¹' K) k
      (fun p => f (-p.1, p.2)) = sobolevSize (cylinderFrame e) K k f := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  induction k generalizing f with
  | zero =>
    have h : MeasurePreserving (fun p : ℝ × Y => (-p.1, p.2)) (frameVolume (cylinderFrame e))
        (frameVolume (cylinderFrame e)) := by
      rw [frameVolume_cylinderFrame he]
      exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id _)
    exact eLpNorm_comp_measurePreserving hf.continuous.aestronglyMeasurable (h.restrict_preimage hK)
  | succ k ih =>
    have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f (-p.1, p.2) :=
      hf.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    simp only [sobolevSize_succ, ih hf]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [← ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (isLocalFrameOn_cylinderFrame he) i) hf)]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [← sobolevSize_neg _ _ (frameDeriv (cylinderFrame e) 0 fun p : ℝ × Y => f (-p.1, p.2))]
      refine congrArg _ (funext fun p => ?_)
      rw [Pi.neg_apply, PropertyP.frameDeriv_cylinderFrame_zero (hr.mdifferentiableAt (by simp)),
        PropertyP.frameDeriv_cylinderFrame_zero (hf.mdifferentiableAt (by simp)),
        deriv_comp_neg (fun r => f (r, p.2)), neg_neg]
    · refine congrArg _ (funext fun p => ?_)
      rw [PropertyP.frameDeriv_cylinderFrame_succ (hr.mdifferentiableAt (by simp)),
        PropertyP.frameDeriv_cylinderFrame_succ (hf.mdifferentiableAt (by simp))]

/-- Paths which converge do so if they are run backwards. -/
theorem TendsToPath.neg {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) :
    TendsToPath e {s | -s ∈ J} (fun n s => z n (-s)) fun s => w (-s) := by
  refine (tendsToPath_iff he (fun n => isSmoothFamily_comp (hz n) contDiff_neg)
    (isSmoothFamily_comp hw contDiff_neg)).2 fun a ha b hb k =>
      ((tendsToPath_iff he hz hw).1 h (-b) hb (-a) ha k).congr fun n => ?_
  refine (sobolevSize_comp_neg he (measurableSet_Icc.prod MeasurableSet.univ) k
    ((contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw))).symm.trans ?_
  refine congrArg (fun K => sobolevSize (cylinderFrame e) K k _) (ext fun p => ?_)
  simp [and_comm]

/-- Translates of paths which converge. -/
theorem TendsToPath.shift {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) (r : ℝ) :
    TendsToPath e ((· + r) ⁻¹' J) (fun n s => z n (s + r)) fun s => w (s + r) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  refine (tendsToPath_iff he (fun n => isSmoothFamily_shift (hz n) r) (isSmoothFamily_shift hw r)).2
    fun a ha b hb k => ((tendsToPath_iff he hz hw).1 h _ ha _ hb k).congr fun n => ?_
  refine (sobolevSize_comp_add he r (measurableSet_Icc.prod MeasurableSet.univ) k
    ((contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw))).symm.trans ?_
  refine congrArg (fun K => sobolevSize (cylinderFrame e) K k _) (ext fun p => ?_)
  simp

variable {N : ℕ} {J : ℕ → Set ℝ} {τ : Fin N → ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
  {w : Fin N → ℝ → MonopoleFloer.Field Y} {x : Fin (N + 1) → MonopoleFloer.Field Y}
  (h : TendsToBroken e J τ z w x) (hz : ∀ n, IsSmoothFamily (z n))
  (hw : ∀ i, IsSmoothFamily (w i))
include h hz hw

/-- **Broken limits backwards in time.** -/
theorem TendsToBroken.neg : TendsToBroken e (fun n => {s | -s ∈ J n}) (fun i n => -τ i.rev n)
    (fun n s => z n (-s)) (fun i s => w i.rev (-s)) fun i => x i.rev := by
  refine ⟨fun i n => by simpa using h.mem i.rev n, fun i j hij =>
    (h.tendsto_sub j.rev i.rev (Fin.rev_lt_rev.2 hij)).congr fun n => by ring, fun i => ?_,
    fun k ε hε => ?_⟩
  · have h1 := (h.tendsToPath i.rev).neg he (fun n => ?_) (hw _)
    · simpa only [neg_add, neg_neg, mem_ofPred_eq] using h1
    · simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ i.rev n)
  · obtain ⟨R, hR⟩ := h.tendsto_between k ε hε
    refine ⟨R, hR.mono fun n hn i s hs h1 h2 => hn i.rev (-s) hs (fun j hj => ?_) fun j hj => ?_⟩
    · have h3 := h2 j.rev (by
        rw [← Fin.rev_succ]
        exact Fin.le_rev_iff.2 (Fin.castSucc_lt_iff_succ_le.1 hj))
      rw [Fin.rev_rev] at h3
      linarith
    · have h3 := h1 j.rev (by
        rw [Fin.castSucc_lt_iff_succ_le, ← Fin.rev_castSucc]
        exact Fin.rev_le_iff.2 hj)
      rw [Fin.rev_rev] at h3
      linarith

variable (hx : ∀ i, IsSmoothField (x i)) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hx hu hu0

/-- **Gauge transforms of broken limits**, for gauge transformations which converge on all paths
that converge. -/
theorem TendsToBroken.gaugeField {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {g₀ : Y → ℂ}
    (hg₀ : g₀ ∈ gaugeGroup Y) (hgg₀ : ∀ (J : Set ℝ) (v : ℕ → ℝ → MonopoleFloer.Field Y)
      (v₀ : ℝ → MonopoleFloer.Field Y), (∀ n, IsSmoothFamily (v n)) → IsSmoothFamily v₀ →
        TendsToPath e J v v₀ → TendsToPath e J
          (fun n t => MonopoleFloer.gaugeField he u (g n) (v n t)) fun t =>
            MonopoleFloer.gaugeField he u g₀ (v₀ t)) :
    TendsToBroken e J τ (fun n s => MonopoleFloer.gaugeField he u (g n) (z n s))
      (fun i s => MonopoleFloer.gaugeField he u g₀ (w i s)) fun i =>
        MonopoleFloer.gaugeField he u g₀ (x i) := by
  refine ⟨h.mem, h.tendsto_sub, fun i => hgg₀ _ _ _ (fun n => ?_) (hw i) (h.tendsToPath i),
    fun k ε hε => ?_⟩
  · simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ i n)
  have hn' := SeibergWitten.contMDiff_direction he u hu hu0
  have hs {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :=
    isSmoothField_gaugeField hn' hg hy
  -- transforms of one pair
  have hlim {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, fieldNorm e k (MonopoleFloer.gaugeField he u (g n) y -
        MonopoleFloer.gaugeField he u g₀ y) ≤ ε := by
    have h1 := hgg₀ univ (fun _ _ => y) (fun _ => y) (fun _ => isSmoothFamily_const hy)
      (isSmoothFamily_const hy) fun a _ b _ j => by
        simp only [sub_self]
        exact tendsto_const_nhds.congr fun n => sobolevSize_fun_zero.symm
    exact (TendsToPath.eventually_fieldNorm_le he h1 (fun n => isSmoothFamily_const (hs (hg n) hy))
      (isSmoothFamily_const (hs hg₀ hy)) (mem_univ 0) (mem_univ 1) (by norm_num) k hε).mono
        fun n hn => hn 0 ⟨le_rfl, zero_le_one⟩
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 k
    (max (fieldNorm e k 0) (1 + fieldNorm e k (MonopoleFloer.gaugeField he u g₀ 0)))
  obtain ⟨R, hR⟩ := h.tendsto_between k (ε / 2 / (C + 1)) (by positivity)
  refine ⟨R, ?_⟩
  filter_upwards [hR, hlim h0 one_pos, eventually_all.2 fun i => hlim (hx i) (half_pos hε)]
    with n hn h1 h2 i s hs' h3 h4
  have h5 := isSmoothField_slice (hz n) s
  have h6 := gaugeField_add_smul (he := he) (u := u) (g := g n) (x i) (z n s - x i) 1
  rw [one_smul, one_smul, add_sub_cancel] at h6
  have h7 : IsSmoothField (z n s - x i) := ⟨h5.1.sub (hx i).1, h5.2.sub (hx i).2⟩
  have h8 {y y' : MonopoleFloer.Field Y} (hy : IsSmoothField y) (hy' : IsSmoothField y') :
      IsSmoothField (y - y') := ⟨hy.1.sub hy'.1, hy.2.sub hy'.2⟩
  rw [h6, add_comm, add_sub_assoc]
  refine (fieldNorm_add_le he k (isSmoothField_turnField hn' (hg n) h7)
    (h8 (hs (hg n) (hx i)) (hs hg₀ (hx i)))).trans ?_
  refine (add_le_add ((hC' (g n) (hg n) 0 h0 (le_max_left _ _) (le_max_of_le_right ?_) _ h7).trans
    (mul_le_mul_of_nonneg_left (hn i s hs' h3 h4) hC)) (h2 i)).trans ?_
  · have h9 := fieldNorm_add_le he k (h8 (hs (hg n) h0) (hs hg₀ h0)) (hs hg₀ h0)
    rw [sub_add_cancel] at h9
    linarith
  · have h9 : C * (ε / 2 / (C + 1)) ≤ ε / 2 := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (half_pos hε).le ((div_le_one (by positivity)).2 (by linarith))
    linarith

omit h hz in
/-- **Broken limits without gauge transformations.**  If transforms of paths under gauge
transformations have a broken limit and the paths themselves converge near one of its times, a
subsequence of the paths has a broken limit. -/
theorem exists_tendsToBroken_of_gaugeField {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    (hz : ∀ n, IsSmoothFamily (z n)) (h : TendsToBroken e J τ (fun n s =>
      MonopoleFloer.gaugeField he u (g n) (z n s)) w x)
    (hJ : ∀ i s, (∃ᶠ n in atTop, τ i n + s ∈ J n) → ∀ᶠ n in atTop, τ i n + s ∈ J n) {i : Fin N}
    {a b : ℝ} (hab : a < b) (hi : ∀ s ∈ Icc a b, ∀ᶠ n in atTop, τ i n + s ∈ J n)
    {y : ℝ → MonopoleFloer.Field Y} (hy : IsSmoothFamily y)
    (hzy : TendsToPath e (Icc a b) (fun n s => z n (τ i n + s)) y) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ k ∈ gaugeGroup Y,
      TendsToBroken e (J ∘ χ) (fun i => τ i ∘ χ) (z ∘ χ)
        (fun i s => MonopoleFloer.gaugeField he u k (w i s)) fun i =>
          MonopoleFloer.gaugeField he u k (x i) := by
  have hs (n : ℕ) : IsSmoothFamily fun s => MonopoleFloer.gaugeField he u (g n) (z n s) :=
    isSmoothFamily_gaugeField he hu hu0 (hz n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
      fun _ => (hg n).2
  have hinv (n : ℕ) (y : MonopoleFloer.Field Y) : MonopoleFloer.gaugeField he u (fun y => (g n y)⁻¹)
      (MonopoleFloer.gaugeField he u (g n) y) = y := by
    have h1 (y : Y) : g n y * (g n y)⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [(hg n).2 y]))
    simp only [gaugeField_gaugeField hu0 (inv_mem_gaugeGroup (hg n)) (hg n), h1, gaugeField_one]
  obtain ⟨χ, hχ, k, hk, -, hlim⟩ := exists_subseq_gaugeGroup he hu hu0 hab
    (z := fun n s => MonopoleFloer.gaugeField he u (g n) (z n (τ i n + s))) (w := w i) (w' := y)
    (fun n => by simpa only [add_comm] using isSmoothFamily_shift (hs n) (τ i n)) (hw i) hy
    (g := fun n y => (g n y)⁻¹) (fun n => inv_mem_gaugeGroup (hg n))
    (fun a ha b hb => h.tendsToPath i a (hi a ha) b (hi b hb)) (by simpa only [hinv] using hzy)
  refine ⟨χ, hχ, k, hk, ?_⟩
  have h1 := (h.comp hχ.tendsto_atTop fun i s hs => hJ i s
    (hχ.tendsto_atTop.frequently hs.frequently)).gaugeField (he := he) (fun n => hs _) hw hx hu hu0
      (g := fun n y => (g (χ n) y)⁻¹) (fun n => inv_mem_gaugeGroup (hg _)) hk hlim
  simpa only [Function.comp_def, hinv] using h1

end FurtherProofs.MonopoleKnot
