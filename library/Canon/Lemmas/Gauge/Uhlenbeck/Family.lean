/-
The path of periodic connection forms through a connection form on the four-ball.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Fold
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The path of periodic forms through a form on the ball

A connection form `A` near the closed unit ball gives the path `t ↦ t A(t x)`.  Each of these is
pulled back by the fold of `ℝ⁴` onto the ball, cut off at a large distance, scaled into the unit
cube and repeated periodically.  At time one the result is a scaled copy of `A` on a small ball,
and the curvature energy stays below a multiple of that of `A` on the ball up to any given error.

## Main results

* `Gauge.Uhlenbeck.integral_density_cutForm_le`: the energy of the folded and cut off form.
* `Gauge.Uhlenbeck.exists_torusFamily`: the path of periodic forms.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The partial derivatives of a smooth map are smooth. -/
theorem contDiff_pd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : (Fin 4 → ℝ) → W} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The curvature of a smooth form is continuous. -/
theorem continuous_curv {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (i j : Fin 4) : Continuous (curv A i j) :=
  (((contDiff_pd (hA j) i).continuous.sub (contDiff_pd (hA i) j).continuous).add
    (((hA i).continuous.mul (hA j).continuous).sub ((hA j).continuous.mul (hA i).continuous)))

/-- The curvature density of a smooth form is continuous. -/
theorem continuous_density {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    Continuous (density A) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_curv hA i j).norm.pow 2)

/-- Forms that agree near a point have the same curvature there. -/
theorem curv_congr {A B : Fin 4 → (Fin 4 → ℝ) → 𝔹} {x : Fin 4 → ℝ}
    (h : ∀ i, A i =ᶠ[𝓝 x] B i) (i j : Fin 4) : curv A i j x = curv B i j x := by
  simp only [curv, pd, (h i).fderiv_eq, (h j).fderiv_eq, (h i).eq_of_nhds, (h j).eq_of_nhds]

/-- Forms that agree near a point have the same curvature density there. -/
theorem density_congr {A B : Fin 4 → (Fin 4 → ℝ) → 𝔹} {x : Fin 4 → ℝ}
    (h : ∀ i, A i =ᶠ[𝓝 x] B i) : density A x = density B x := by
  simp only [density, curv_congr h]

/-- A component of the curvature is bounded by the root of the density. -/
theorem norm_curv_le_sqrt_density (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i j : Fin 4) (x : Fin 4 → ℝ) :
    ‖curv A i j x‖ ≤ √(density A x) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact le_trans (Finset.single_le_sum (f := fun b => ‖curv A i b x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun a => ∑ b, ‖curv A a b x‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The set where the squared length is at most `r` is compact. -/
theorem isCompact_sqSum_le (r : ℝ) : IsCompact {x : Fin 4 → ℝ | sqSum x ≤ r} := by
  refine (isCompact_Icc (a := fun _ => -√r) (b := fun _ => √r)).of_isClosed_subset
    (isClosed_le contDiff_sqSum.continuous continuous_const) fun x hx => ?_
  have h : ∀ k, |x k| ≤ √r := fun k =>
    Real.abs_le_sqrt ((sq_le_sqSum x k).trans hx)
  exact ⟨fun k => (abs_le.1 (h k)).1, fun k => (abs_le.1 (h k)).2⟩

/-- The closed unit ball in coordinates, in terms of the squared length. -/
theorem unitBall_eq : unitBall = {x : Fin 4 → ℝ | sqSum x ≤ 1} :=
  rfl

/-- The volume of the set where the squared length is at most `2 T`. -/
theorem volume_real_sqSum_le {T : ℝ} (hT : 0 ≤ T) :
    volume.real {x : Fin 4 → ℝ | sqSum x ≤ 2 * T} ≤ 256 * T ^ 2 := by
  have hs : 0 ≤ √T := Real.sqrt_nonneg T
  have hsub : {x : Fin 4 → ℝ | sqSum x ≤ 2 * T} ⊆
      Set.Icc (fun _ => -(2 * √T)) fun _ => 2 * √T := by
    intro x hx
    have h : ∀ k, |x k| ≤ 2 * √T := fun k => by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hT]
      nlinarith [(sq_le_sqSum x k).trans (show sqSum x ≤ 2 * T from hx)]
    exact ⟨fun k => (abs_le.1 (h k)).1, fun k => (abs_le.1 (h k)).2⟩
  refine (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne).trans (le_of_eq ?_)
  rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by linarith]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (2 * √T - -(2 * √T)) ^ 4 = 256 * (√T ^ 2) ^ 2 := by ring
    _ = 256 * T ^ 2 := by rw [Real.sq_sqrt hT]

/-- The collar outside the unit ball can be made to have arbitrarily small volume. -/
theorem exists_collar_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1, volume.real {x : Fin 4 → ℝ | sqSum x ∈ Set.Ioc 1 (1 + δ)} < ε := by
  set s : ℕ → Set (Fin 4 → ℝ) := fun n =>
    sqSum ⁻¹' Set.Ioc (1 : ℝ) (1 + 1 / ((n : ℝ) + 1)) with hs
  have hanti : Antitone s := fun m n hmn x hx =>
    ⟨hx.1, hx.2.trans (add_le_add le_rfl (Nat.one_div_le_one_div hmn))⟩
  have hmeas : ∀ n, NullMeasurableSet (s n) volume := fun n =>
    (contDiff_sqSum.continuous.measurable measurableSet_Ioc).nullMeasurableSet
  have hfin : ∀ n, volume (s n) ≠ ⊤ := fun n => by
    refine ((measure_mono ?_).trans_lt (isCompact_sqSum_le (1 + 1 / (n + 1))).measure_lt_top).ne
    exact fun x hx => hx.2
  have hempty : ⋂ n, s n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [Set.mem_iInter] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (hx 0).1)
    linarith [(hx n).2]
  have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin 0⟩
  rw [hempty, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / (n + 1), ⟨Nat.one_div_pos_of_nat, by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩, ?_⟩
  exact ENNReal.toReal_lt_of_lt_ofReal (show volume (s n) < ENNReal.ofReal ε from hn)

/-- The form `t A(t x)`. -/
def scaleForm (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (t : ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : 𝔹 :=
  t • A i (t • x)

/-- The curvature density of `t A(t x)`. -/
theorem density_scaleForm {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i, ContDiff ℝ ∞ (A i)) (t : ℝ)
    (x : Fin 4 → ℝ) : density (scaleForm A t) x = t ^ 4 * density A (t • x) := by
  have h : scaleForm A t = fun k y => t • A k (t • y + 0) := by
    funext k y
    simp [scaleForm]
  rw [h]
  simp only [density, curv_scale (fun k => (hA k).differentiable (by simp))]
  simp only [add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Contracting towards the centre does not increase the energy on the ball. -/
theorem integral_density_scaleForm_le {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in unitBall, density (scaleForm A t) x ≤ ∫ x in unitBall, density A x := by
  rcases ht.1.eq_or_lt with rfl | h0
  · simp only [density_scaleForm hA]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, integral_zero]
    exact integral_nonneg fun x => density_nonneg A x
  · simp only [density_scaleForm hA, integral_const_mul]
    rw [Measure.setIntegral_comp_smul_of_pos volume (density A) unitBall h0]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0.ne'), one_mul]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => density_nonneg A x) ?_
    · exact (continuous_density hA).continuousOn.integrableOn_compact
        (unitBall_eq ▸ isCompact_sqSum_le 1)
    · refine LE.le.eventuallyLE ?_
      rintro y ⟨x, hx, rfl⟩
      rw [unitBall_eq, Set.mem_ofPred_eq] at hx ⊢
      show sqSum (t • x) ≤ 1
      rw [sqSum_smul]
      nlinarith [sqSum_nonneg x, ht.2, pow_le_one₀ (n := 2) ht.1 ht.2]

/-- The cut-off at squared radius between `T` and `2 T`. -/
def cutoff (T : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  1 - Real.smoothTransition (sqSum x / T - 1)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff (T : ℝ) : ContDiff ℝ ∞ (cutoff T) :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_sqSum.div_const T).sub contDiff_const))

/-- The cut-off is one up to squared radius `T`. -/
theorem cutoff_of_le {T : ℝ} (hT : 0 < T) {x : Fin 4 → ℝ} (hx : sqSum x ≤ T) :
    cutoff T x = 1 := by
  simp [cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hT).2 hx))]

/-- The cut-off is zero from squared radius `2 T` on. -/
theorem cutoff_of_ge {T : ℝ} (hT : 0 < T) {x : Fin 4 → ℝ} (hx : 2 * T ≤ sqSum x) :
    cutoff T x = 0 := by
  have : 1 ≤ sqSum x / T - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hT]
    linarith
  simp [cutoff, Real.smoothTransition.one_of_one_le this]

/-- The gradient of the cut-off is small. -/
theorem abs_pd_cutoff_le {K : ℝ} (hK : ∀ s, |deriv Real.smoothTransition s| ≤ K) {T : ℝ}
    (hT : 0 < T) {x : Fin 4 → ℝ} (hx : sqSum x ≤ 2 * T) (i : Fin 4) :
    |pd i (cutoff T) x| ≤ 4 * K / √T := by
  have hs : HasFDerivAt sqSum (fderiv ℝ sqSum x) x :=
    (contDiff_sqSum.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (cutoff T)
      (-(deriv Real.smoothTransition (sqSum x / T - 1) • (T⁻¹ • fderiv ℝ sqSum x))) x := by
    refine HasFDerivAt.const_sub ?_ 1
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
      _).hasDerivAt.comp_hasFDerivAt x (by
        simpa [div_eq_inv_mul] using (hs.const_mul T⁻¹).sub_const 1)
  have hp : fderiv ℝ sqSum x (Pi.single i 1) = 2 * x i := pd_sqSum i x
  rw [pd, h.fderiv]
  simp only [neg_apply, smul_apply, hp, smul_eq_mul, abs_neg, abs_mul, abs_inv, abs_of_pos hT,
    abs_two]
  have hxi : |x i| ≤ 2 * √T := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hT.le]
    nlinarith [sq_le_sqSum x i]
  calc |deriv Real.smoothTransition (sqSum x / T - 1)| * (T⁻¹ * (2 * |x i|))
      ≤ K * (T⁻¹ * (2 * (2 * √T))) := by
        gcongr
        · exact (abs_nonneg _).trans (hK 0)
        · exact hK _
    _ = 4 * K / √T := by
        field_simp
        rw [Real.sq_sqrt hT.le]
        ring

/-- The form `t A(t x)` pulled back by the fold and cut off. -/
def cutForm (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (δ T t : ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : 𝔹 :=
  cutoff T x • pullback (radial (foldFactor δ)) (scaleForm A t) i x

section CutForm

variable {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {δ T : ℝ}

/-- The folded and cut off form is smooth in time and place. -/
theorem contDiff_cutForm (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hδ : 0 < δ) (i : Fin 4) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin 4 → ℝ) => cutForm A δ T p.1 i p.2 := by
  have hφ := (contDiff_fold hδ).comp (contDiff_snd (E := ℝ) (F := Fin 4 → ℝ))
  refine ((contDiff_cutoff T).comp contDiff_snd).smul (ContDiff.sum fun k _ => ?_)
  exact ((contDiff_pi.1 (contDiff_pd (contDiff_fold hδ) i) k).comp contDiff_snd).smul
    (contDiff_fst.smul ((hA k).comp (contDiff_fst.smul hφ)))

/-- The folded form at a fixed time is smooth. -/
theorem contDiff_pullback_fold (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hδ : 0 < δ) (t : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (pullback (radial (foldFactor δ)) (scaleForm A t) i) :=
  ContDiff.sum fun k _ => (contDiff_pi.1 (contDiff_pd (contDiff_fold hδ) i) k).smul
    (((hA k).comp ((contDiff_fold hδ).const_smul t)).const_smul t)

/-- The folded and cut off form vanishes outside squared radius `2 T`. -/
theorem cutForm_of_ge (hT : 0 < T) {x : Fin 4 → ℝ} (hx : 2 * T ≤ sqSum x) (t : ℝ) (i : Fin 4) :
    cutForm A δ T t i x = 0 := by
  simp [cutForm, cutoff_of_ge hT hx]

/-- The folded and cut off form takes its values in every space containing those of the form. -/
theorem cutForm_mem {𝔤 : Submodule ℝ 𝔹} (hA : ∀ i x, A i x ∈ 𝔤) (δ T t : ℝ) (i : Fin 4)
    (x : Fin 4 → ℝ) : cutForm A δ T t i x ∈ 𝔤 :=
  𝔤.smul_mem _ (𝔤.sum_mem fun k _ => 𝔤.smul_mem _ (𝔤.smul_mem t (hA k _)))

/-- The curvature density of the folded form on the unit ball. -/
theorem density_pullback_fold_of_le_one (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hδ : 0 < δ) (t : ℝ)
    {x : Fin 4 → ℝ} (hx : sqSum x ≤ 1) :
    density (pullback (radial (foldFactor δ)) (scaleForm A t)) x = density (scaleForm A t) x := by
  have hS : ∀ k, ContDiff ℝ ∞ (scaleForm A t k) := fun k =>
    ((hA k).comp (contDiff_id.const_smul t)).const_smul t
  simp only [density, curv_pullback ((contDiff_fold hδ).contDiffAt.of_le
      (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞))
    (fun k => (hS k).differentiable (by simp) _), pd_fold_of_le_one hδ hx,
    fold_of_le_one hδ hx]
  simp

/-- The energy of the folded and cut off form: the energy on the ball, the energy of its image
under the inversion, and two errors, one small with the collar and one small with `1 / T`. -/
theorem integral_density_cutForm_le (hA : ∀ i, ContDiff ℝ ∞ (A i)) {K L M₀ M₁ : ℝ}
    (hK : ∀ s, |deriv Real.smoothTransition s| ≤ K)
    (hL : ∀ x : Fin 4 → ℝ, sqSum x ∈ Set.Icc 1 (1 + δ) →
      ∀ i k, |pd i (radial (foldFactor δ)) x k| ≤ L)
    (hM₀ : ∀ y, sqSum y ≤ 2 → ∀ i, ‖A i y‖ ≤ M₀)
    (hM₁ : ∀ y, sqSum y ≤ 2 → density A y ≤ M₁)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hT : 4 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, density (cutForm A δ T t) x ≤ 20737 * (∫ x in unitBall, density A x) +
      256 * L ^ 4 * M₁ * volume.real {x : Fin 4 → ℝ | sqSum x ∈ Set.Ioc 1 (1 + δ)} +
      4096 * (144 * √M₁ + 96 * K * M₀ + 288 * M₀ ^ 2) ^ 2 / T := by
  have hδ0 := hδ.1
  have hT0 : 0 < T := by linarith
  set S := scaleForm A t with hS_def
  set φ := radial (foldFactor δ) with hφ_def
  set P := pullback φ S with hP_def
  set Q := cutForm A δ T t with hQ_def
  have hS : ∀ k, ContDiff ℝ ∞ (S k) := fun k =>
    ((hA k).comp (contDiff_id.const_smul t)).const_smul t
  have hP : ∀ k, ContDiff ℝ ∞ (P k) := fun k => contDiff_pullback_fold hA hδ0 t k
  have hQ : ∀ k, ContDiff ℝ ∞ (Q k) := fun k => (contDiff_cutoff T).smul (hP k)
  have hφ : ContDiff ℝ ∞ φ := contDiff_fold hδ0
  have hφ2 : ∀ x, ContDiffAt ℝ 2 φ x := fun x => hφ.contDiffAt.of_le
    (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
  have hSd : ∀ k y, DifferentiableAt ℝ (S k) y := fun k y => (hS k).differentiable (by simp) y
  have hty : ∀ {y : Fin 4 → ℝ}, sqSum y ≤ 2 → sqSum (t • y) ≤ 2 := fun {y} hy => by
    rw [sqSum_smul]
    nlinarith [pow_le_one₀ (n := 2) ht.1 ht.2, sqSum_nonneg y]
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (by simp [sqSum]) 0)
  have hSM₀ : ∀ y, sqSum y ≤ 2 → ∀ i, ‖S i y‖ ≤ M₀ := fun y hy i => by
    simp only [hS_def, scaleForm, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hM₀ _ (hty hy) i)
  have hSM₁ : ∀ y, sqSum y ≤ 2 → density S y ≤ M₁ := fun y hy => by
    rw [hS_def, density_scaleForm hA]
    exact (mul_le_of_le_one_left (density_nonneg A _) (pow_le_one₀ ht.1 ht.2)).trans
      (hM₁ _ (hty hy))
  have hφ2le : ∀ x, sqSum (φ x) ≤ 2 := fun x =>
    (sqSum_fold_le hδ0 x).trans (by linarith [hδ.2])
  -- the regions
  set R₀ : Set (Fin 4 → ℝ) := {x | sqSum x ≤ 1} with hR₀
  set R₁ : Set (Fin 4 → ℝ) := {x | sqSum x ∈ Set.Ioc 1 (1 + δ)} with hR₁
  set R₂ : Set (Fin 4 → ℝ) := {x | sqSum x ∈ Set.Ioc (1 + δ) T} with hR₂
  set R₃ : Set (Fin 4 → ℝ) := {x | sqSum x ∈ Set.Ioc T (2 * T)} with hR₃
  have hm : ∀ s : Set ℝ, MeasurableSet s → MeasurableSet {x : Fin 4 → ℝ | sqSum x ∈ s} :=
    fun s hs => contDiff_sqSum.continuous.measurable hs
  have hcont : Continuous (density Q) := continuous_density hQ
  have hint : ∀ r, IntegrableOn (density Q) {x : Fin 4 → ℝ | sqSum x ≤ r} :=
    fun r => hcont.continuousOn.integrableOn_compact (isCompact_sqSum_le r)
  have hzero : ∀ x ∉ {x : Fin 4 → ℝ | sqSum x ≤ 2 * T}, density Q x = 0 := by
    intro x hx
    rw [Set.mem_ofPred_eq, not_le] at hx
    have : ∀ i, Q i =ᶠ[𝓝 x] fun _ => 0 := fun i => by
      filter_upwards [(isOpen_lt continuous_const contDiff_sqSum.continuous).mem_nhds hx] with z hz
      exact cutForm_of_ge hT0 (le_of_lt hz) t i
    rw [density_congr (B := fun _ _ => 0) this]
    simp [density, curv, pd]
  have hlt : ∀ x, sqSum x < T → ∀ i, Q i =ᶠ[𝓝 x] P i := fun x hx i => by
    filter_upwards [(isOpen_lt contDiff_sqSum.continuous continuous_const).mem_nhds hx] with z hz
    show cutoff T z • P i z = P i z
    rw [cutoff_of_le hT0 (le_of_lt hz), one_smul]
  -- the ball
  have h0 : ∫ x in R₀, density Q x ≤ ∫ x in unitBall, density A x := by
    refine le_trans (le_of_eq ?_) (integral_density_scaleForm_le hA ht)
    rw [unitBall_eq]
    refine setIntegral_congr_fun (hm _ measurableSet_Iic) fun x hx => ?_
    rw [density_congr (hlt x (lt_of_le_of_lt hx (by linarith))),
      hP_def, hφ_def, hS_def, density_pullback_fold_of_le_one hA hδ0 t hx]
  -- the collar
  have h1 : ∫ x in R₁, density Q x ≤ 256 * L ^ 4 * M₁ * volume.real R₁ := by
    have hfin : volume R₁ < ⊤ :=
      (measure_mono fun x (hx : x ∈ R₁) => hx.2).trans_lt (isCompact_sqSum_le _).measure_lt_top
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hfin fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _),
      density_congr (hlt x (lt_of_le_of_lt hx.2 (by linarith [hδ.2])))]
    have hL' := hL x (Set.Ioc_subset_Icc_self hx)
    refine (density_pullback_le (hφ2 x) (fun k => hSd k _) hL').trans ?_
    exact mul_le_mul_of_nonneg_left (hSM₁ _ (hφ2le x))
      (mul_nonneg (by norm_num) (pow_nonneg ((abs_nonneg _).trans (hL' 0 0)) 4))
  -- outside the collar the fold is the inversion
  have hfar : ∀ x, 1 + δ < sqSum x → φ x = radial (fun u => u⁻¹) x ∧
      ∀ i k, |pd i φ x k| ≤ 3 / sqSum x := fun x hx => by
    refine ⟨(fold_eventuallyEq_inversion hδ0 hx).eq_of_nhds, fun i k => ?_⟩
    rw [pd, (fold_eventuallyEq_inversion hδ0 hx).fderiv_eq, ← pd]
    exact abs_pd_inversion_le (by linarith) i k
  have h2 : ∫ x in R₂, density Q x ≤ 20736 * ∫ x in unitBall, density A x := by
    set ι := radial fun u : ℝ => u⁻¹ with hι
    have hsub : R₂ ⊆ {x : Fin 4 → ℝ | sqSum x ≤ T} := fun x hx => hx.2
    have hpos : ∀ x ∈ R₂, 0 < sqSum x := fun x hx => by linarith [hx.1]
    have hdι : ∀ x ∈ R₂, HasFDerivWithinAt ι (fderiv ℝ ι x) R₂ x := fun x hx =>
      ((((contDiffAt_inv ℝ (n := 1) (hpos x hx).ne').comp x
        (contDiff_sqSum.contDiffAt.of_le (by simp))).smul contDiffAt_id).differentiableAt
          (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn ι R₂ := fun x hx y hy hxy => by
      rw [← inversion_inversion (hpos x hx), ← inversion_inversion (hpos y hy)]
      exact congrArg (radial fun u => u⁻¹) hxy
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume
      (hm _ measurableSet_Ioc) hdι hinj (density S)
    have hbound : ∀ x ∈ R₂, density Q x ≤ 20736 * (|(fderiv ℝ ι x).det| • density S (ι x)) := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hxT | hxT
      · rw [density_congr (hlt x hxT)]
        obtain ⟨hval, hjac⟩ := hfar x hx.1
        refine (density_pullback_le (hφ2 x) (fun k => hSd k _) hjac).trans (le_of_eq ?_)
        rw [hval, abs_det_fderiv_inversion (hpos x hx), smul_eq_mul, div_pow]
        ring
      · have hc : ∀ i, pd i (cutoff T) x = 0 := fun i => by
          have hmax : IsLocalMax (cutoff T) x := Eventually.of_forall fun z => by
            rw [cutoff_of_le hT0 hxT.le, cutoff]
            linarith [Real.smoothTransition.nonneg (sqSum z / T - 1)]
          rw [pd, hmax.fderiv_eq_zero]
          rfl
        have : density Q x = density P x := by
          simp only [density]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hQ_def]
          unfold cutForm
          rw [curv_smul_fun ((contDiff_cutoff T).differentiable (by simp) x)
            (fun k => (hP k).differentiable (by simp) x), hc, hc, cutoff_of_le hT0 hxT.le]
          simp [hP_def, hφ_def, hS_def]
        rw [this]
        obtain ⟨hval, hjac⟩ := hfar x hx.1
        refine (density_pullback_le (hφ2 x) (fun k => hSd k _) hjac).trans (le_of_eq ?_)
        rw [hval, abs_det_fderiv_inversion (hpos x hx), smul_eq_mul, div_pow]
        ring
    have hint' : IntegrableOn (fun x => |(fderiv ℝ ι x).det| • density S (ι x)) R₂ :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hm _ measurableSet_Ioc)
        hdι hinj (density S)).1 (((continuous_density hS).continuousOn.integrableOn_compact
          (isCompact_sqSum_le 1)).mono_set (by
            rintro _ ⟨x, hx, rfl⟩
            show sqSum (radial _ x) ≤ 1
            rw [sqSum_radial]
            have := hpos x hx
            field_simp
            linarith [hx.1]))
    calc ∫ x in R₂, density Q x
        ≤ ∫ x in R₂, 20736 * (|(fderiv ℝ ι x).det| • density S (ι x)) :=
          setIntegral_mono_on ((hint T).mono_set hsub) (hint'.const_mul _)
            (hm _ measurableSet_Ioc) hbound
      _ = 20736 * ∫ y in ι '' R₂, density S y := by rw [integral_const_mul, hcv]
      _ ≤ 20736 * ∫ x in unitBall, density A x := by
          gcongr
          refine le_trans ?_ (integral_density_scaleForm_le hA ht)
          refine setIntegral_mono_set ((continuous_density hS).continuousOn.integrableOn_compact
            (unitBall_eq ▸ isCompact_sqSum_le 1))
            (Eventually.of_forall fun x => density_nonneg S x) (LE.le.eventuallyLE ?_)
          rintro _ ⟨x, hx, rfl⟩
          show sqSum (radial _ x) ≤ 1
          rw [sqSum_radial]
          have := hpos x hx
          field_simp
          linarith [hx.1]
  -- the cut-off
  set G := 144 * √M₁ + 96 * K * M₀ + 288 * M₀ ^ 2 with hG
  have h3 : ∫ x in R₃, density Q x ≤ 4096 * G ^ 2 / T := by
    have hvol : volume.real R₃ ≤ 256 * T ^ 2 :=
      (measureReal_mono (fun x (hx : x ∈ R₃) => hx.2)
        (isCompact_sqSum_le _).measure_lt_top.ne).trans (volume_real_sqSum_le hT0.le)
    have hfin : volume R₃ < ⊤ :=
      (measure_mono fun x (hx : x ∈ R₃) => hx.2).trans_lt (isCompact_sqSum_le _).measure_lt_top
    have hb : ∀ x ∈ R₃, ‖density Q x‖ ≤ 16 * G ^ 2 / T ^ 3 := by
      intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _)]
      have hq : 1 + δ < sqSum x := by linarith [hx.1, hδ.2]
      have hq0 : 0 < sqSum x := by linarith
      obtain ⟨hval, hjac⟩ := hfar x hq
      have hsT : 0 < √T := Real.sqrt_pos.2 hT0
      have hT1 : √T ≤ T := by
        nlinarith [Real.sq_sqrt hT0.le, Real.one_le_sqrt.2 (show (1 : ℝ) ≤ T by linarith)]
      have hpt : ∀ i, ‖P i x‖ ≤ 12 * M₀ / T := fun i => by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k, ‖pd i φ x k • S k (φ x)‖ ≤ ∑ _k : Fin 4, 3 / T * M₀ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul ((hjac i k).trans ?_) (hSM₀ _ (hφ2le x) k) (norm_nonneg _)
                (by positivity)
              gcongr
              exact hx.1.le
          _ = 12 * M₀ / T := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hden : √(density P x) ≤ 144 * √M₁ / T ^ 2 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        refine (density_pullback_le (hφ2 x) (fun k => hSd k _) hjac).trans ?_
        have hM₁0 : 0 ≤ M₁ := (density_nonneg S _).trans (hSM₁ (φ x) (hφ2le x))
        rw [div_pow (144 * √M₁), mul_pow 144, Real.sq_sqrt hM₁0]
        calc 256 * (3 / sqSum x) ^ 4 * density S (φ x) ≤ 256 * (3 / T) ^ 4 * M₁ := by
              gcongr
              exacts [density_nonneg _ _, hx.1.le, hSM₁ _ (hφ2le x)]
          _ = _ := by ring
      have hc1 : |cutoff T x| ≤ 1 := by
        rw [cutoff, abs_of_nonneg (by linarith [Real.smoothTransition.le_one (sqSum x / T - 1)])]
        linarith [Real.smoothTransition.nonneg (sqSum x / T - 1)]
      have hc2 : |cutoff T x ^ 2 - cutoff T x| ≤ 1 := by
        obtain ⟨ha, hb⟩ := abs_le.1 hc1
        rw [abs_le]
        have : 0 ≤ cutoff T x := by
          rw [cutoff]; linarith [Real.smoothTransition.le_one (sqSum x / T - 1)]
        constructor <;> nlinarith
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
      have hcurv : ∀ i j, ‖curv Q i j x‖ ≤ G / (T * √T) := by
        intro i j
        rw [hQ_def]
        unfold cutForm
        rw [curv_smul_fun ((contDiff_cutoff T).differentiable (by simp) x)
          (fun k => (hP k).differentiable (by simp) x)]
        refine (norm_add_le _ _).trans ?_
        calc ‖cutoff T x • curv P i j x + pd i (cutoff T) x • P j x -
              pd j (cutoff T) x • P i x‖ +
              ‖(cutoff T x ^ 2 - cutoff T x) • (P i x * P j x - P j x * P i x)‖
            ≤ (144 * √M₁ / T ^ 2 + 4 * K / √T * (12 * M₀ / T) + 4 * K / √T * (12 * M₀ / T)) +
              1 * (2 * (12 * M₀ / T) ^ 2) := by
              refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                (add_le_add ?_ ?_)) ?_)) ?_
              · rw [norm_smul, Real.norm_eq_abs]
                exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans
                  ((norm_curv_le_sqrt_density P i j x).trans hden)
              · rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (abs_pd_cutoff_le hK hT0 hx.2 i) (hpt j) (norm_nonneg _)
                  (by positivity)
              · rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (abs_pd_cutoff_le hK hT0 hx.2 j) (hpt i) (norm_nonneg _)
                  (by positivity)
              · rw [norm_smul, Real.norm_eq_abs]
                refine mul_le_mul hc2 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) zero_le_one
                rw [two_mul, sq]
                exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hpt i) (hpt j)
                  (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
                    (mul_le_mul (hpt j) (hpt i) (norm_nonneg _) (by positivity)))
          _ = (144 * √M₁ + 288 * M₀ ^ 2) / T ^ 2 + 96 * K * M₀ / (T * √T) := by
              field_simp
              ring
          _ ≤ (144 * √M₁ + 288 * M₀ ^ 2) / (T * √T) + 96 * K * M₀ / (T * √T) := by
              gcongr
              rw [sq]
              gcongr
          _ = G / (T * √T) := by rw [hG]; ring
      calc density Q x ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (G / (T * √T)) ^ 2 := by
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hcurv i j) 2
        _ = 16 * G ^ 2 / T ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              div_pow, mul_pow, Real.sq_sqrt hT0.le]
            field_simp
            ring
    calc ∫ x in R₃, density Q x ≤ 16 * G ^ 2 / T ^ 3 * volume.real R₃ :=
          (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const hfin hb)
      _ ≤ 16 * G ^ 2 / T ^ 3 * (256 * T ^ 2) := by gcongr
      _ = 4096 * G ^ 2 / T := by
          field_simp
          ring
  -- adding up
  have hu : {x : Fin 4 → ℝ | sqSum x ≤ 2 * T} = ((R₀ ∪ R₁) ∪ R₂) ∪ R₃ := by
    ext x
    simp only [hR₀, hR₁, hR₂, hR₃, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc]
    have := hδ.2
    constructor
    · intro h
      rcases le_or_gt (sqSum x) 1 with a | a
      · exact Or.inl (Or.inl (Or.inl a))
      rcases le_or_gt (sqSum x) (1 + δ) with b | b
      · exact Or.inl (Or.inl (Or.inr ⟨a, b⟩))
      rcases le_or_gt (sqSum x) T with c | c
      · exact Or.inl (Or.inr ⟨b, c⟩)
      · exact Or.inr ⟨c, h⟩
    · rintro (((h | h) | h) | h) <;> linarith [hδ.2, hT]
  have hi : ∀ {s : Set (Fin 4 → ℝ)}, s ⊆ {x | sqSum x ≤ 2 * T} → IntegrableOn (density Q) s :=
    fun hs => (hint _).mono_set hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hu]
  rw [hu] at hi
  rw [setIntegral_union (Set.disjoint_left.2 fun x hx hx' => ?_) (hm _ measurableSet_Ioc)
      (hi Set.subset_union_left) (hi Set.subset_union_right),
    setIntegral_union (Set.disjoint_left.2 fun x hx hx' => ?_) (hm _ measurableSet_Ioc)
      (hi (Set.subset_union_left.trans Set.subset_union_left))
      (hi (Set.subset_union_right.trans Set.subset_union_left)),
    setIntegral_union (Set.disjoint_left.2 fun x hx hx' => ?_) (hm _ measurableSet_Ioc)
      (hi (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
      (hi (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))]
  · linarith
  · exact absurd (show sqSum x ≤ 1 from hx) (not_le.2 hx'.1)
  · rcases hx with hx | hx
    · linarith [hx'.1, show sqSum x ≤ 1 from hx, hδ0]
    · linarith [hx'.1, hx.2]
  · rcases hx with (hx | hx) | hx
    · linarith [hx'.1, show sqSum x ≤ 1 from hx]
    · linarith [hx'.1, hx.2, hδ.2]
    · linarith [hx'.1, hx.2]

end CutForm

section Periodisation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The coordinatewise fractional part. -/
def fractVec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => Int.fract (x j)

/-- A smooth family that vanishes near the sides of the unit cube stays smooth when it is repeated
periodically. -/
theorem contDiff_comp_fractVec {P : ℝ × (Fin 4 → ℝ) → W} (hP : ContDiff ℝ ∞ P)
    (hzero : ∀ p : ℝ × (Fin 4 → ℝ), (∃ j, p.2 j ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → P p = 0) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin 4 → ℝ) => P (p.1, fractVec p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  by_cases h : ∀ j, 0 < Int.fract (p₀.2 j)
  · have hev : ∀ᶠ p in 𝓝 p₀, fractVec p.2 = fun j => p.2 j - (⌊p₀.2 j⌋ : ℝ) := by
      have hj : ∀ j, ∀ᶠ p in 𝓝 p₀, Int.fract ((p : ℝ × (Fin 4 → ℝ)).2 j) =
          p.2 j - (⌊p₀.2 j⌋ : ℝ) := by
        intro j
        have hc : ContinuousAt (fun p : ℝ × (Fin 4 → ℝ) => p.2 j) p₀ := by fun_prop
        have hmem : p₀.2 j ∈ Set.Ioo (⌊p₀.2 j⌋ : ℝ) (⌊p₀.2 j⌋ + 1) :=
          ⟨by linarith [h j, Int.floor_add_fract (p₀.2 j)], Int.lt_floor_add_one _⟩
        filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds hmem.1 hmem.2)] with p hp
        rw [Int.fract, Int.floor_eq_iff.2 ⟨hp.1.le, hp.2⟩]
      filter_upwards [eventually_all.2 hj] with p hp
      exact funext hp
    refine (hP.comp (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
      ((contDiff_apply ℝ ℝ j).comp contDiff_snd).sub
        (contDiff_const (c := (⌊p₀.2 j⌋ : ℝ)))))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp
    simp [hp]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    have hj0 : p₀.2 j = (⌊p₀.2 j⌋ : ℝ) := by
      linarith [Int.fract_nonneg (p₀.2 j), Int.floor_add_fract (p₀.2 j), not_lt.1 hj]
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun p : ℝ × (Fin 4 → ℝ) => p.2 j) p₀ := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds
      (show p₀.2 j - 1 / 8 < p₀.2 j by linarith) (show p₀.2 j < p₀.2 j + 1 / 8 by linarith))]
      with p hp
    refine hzero _ ⟨j, fun hmem => ?_⟩
    have h1 : ((⌊p₀.2 j⌋ : ℤ) : ℝ) ≤ p.2 j ∨ p.2 j < (⌊p₀.2 j⌋ : ℝ) := le_or_gt _ _
    have hp1 := hp.1
    have hp2 := hp.2
    simp only [fractVec] at hmem
    rcases h1 with h1 | h1
    · have : Int.fract (p.2 j) = p.2 j - (⌊p₀.2 j⌋ : ℝ) := by
        rw [Int.fract, Int.floor_eq_iff.2 ⟨h1, by linarith⟩]
      linarith [hmem.1]
    · have hf : ⌊p.2 j⌋ = ⌊p₀.2 j⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have : Int.fract (p.2 j) = p.2 j - ((⌊p₀.2 j⌋ : ℝ) - 1) := by
        rw [Int.fract, hf]
        push_cast
        ring
      linarith [hmem.2]

/-- The fractional part of a point with coordinates in `[0, 1)`. -/
theorem fractVec_of_mem {x : Fin 4 → ℝ} (hx : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1) : fractVec x = x :=
  funext fun j => Int.fract_eq_self.2 ⟨(hx j).1, (hx j).2⟩

end Periodisation

/-- The sum of the energies of the components of the curvature is the integral of the density. -/
theorem sum_energy_curv {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    ∑ i, ∑ j, energy (curv A i j) = ∫ x in cube, density A x := by
  have hi : ∀ i j, IntegrableOn (fun x => ‖curv A i j x‖ ^ 2) cube := fun i j =>
    ((continuous_curv hA i j).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  simp only [energy, density]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

/-- The energy over the unit cube of a form with compact support, scaled and repeated
periodically, is at most its energy on `ℝ⁴`. -/
theorem sum_energy_periodised_le {Q : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    {r : ℝ} (hsupp : ∀ x, r ≤ sqSum x → ∀ i, Q i x = 0) {R : ℝ} (hR : 0 < R) (b : Fin 4 → ℝ)
    (hper : ∀ i, ContDiff ℝ ∞ fun x => R • Q i (R • fractVec x + b)) :
    ∑ i, ∑ j, energy (curv (fun i x => R • Q i (R • fractVec x + b)) i j) ≤
      ∫ x, density Q x := by
  have hdens : ∀ y, density (fun i y => R • Q i (R • y + b)) y =
      R ^ 4 * density Q (R • y + b) := by
    intro y
    simp only [density, curv_scale (fun k => (hQ k).differentiable (by simp)), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hQi : Integrable (density Q) := by
    refine (continuous_density hQ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_sqSum_le r) fun x hx => ?_)
    rw [Set.mem_ofPred_eq, not_le] at hx
    have : ∀ i, Q i =ᶠ[𝓝 x] fun _ => 0 := fun i => by
      filter_upwards [(isOpen_lt continuous_const contDiff_sqSum.continuous).mem_nhds hx]
        with z hz
      exact hsupp z (le_of_lt hz) i
    rw [density_congr (B := fun _ _ => 0) this]
    simp [density, curv, pd]
  have hPi : Integrable fun y => R ^ 4 * density Q (R • y + b) :=
    ((hQi.comp_add_right b).comp_smul hR.ne').const_mul _
  have hopen : IsOpen (Set.univ.pi fun _ : Fin 4 => Set.Ioo (0 : ℝ) 1) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have he : (Set.univ.pi fun _ : Fin 4 => Set.Ioo (0 : ℝ) 1) =ᵐ[volume] cube :=
    Measure.univ_pi_Ioo_ae_eq_Icc
  rw [sum_energy_curv hper]
  calc ∫ x in cube, density (fun i x => R • Q i (R • fractVec x + b)) x
      = ∫ x in cube, R ^ 4 * density Q (R • x + b) := by
        rw [← setIntegral_congr_set he, ← setIntegral_congr_set he]
        refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
        rw [← hdens x]
        refine density_congr fun i => ?_
        filter_upwards [hopen.mem_nhds hx] with z hz
        simp only [fractVec_of_mem fun j => Set.Ioo_subset_Ico_self (hz j (Set.mem_univ j))]
    _ ≤ ∫ x, R ^ 4 * density Q (R • x + b) :=
        setIntegral_le_integral hPi (Eventually.of_forall fun x =>
          mul_nonneg (pow_nonneg hR.le 4) (density_nonneg _ _))
    _ = ∫ x, density Q x := by
        rw [integral_const_mul,
          Measure.integral_comp_smul volume (fun z => density Q (z + b)) R,
          integral_add_right_eq_self (fun z => density Q z) b]
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul,
          abs_inv, abs_pow, abs_of_pos hR]
        field_simp

/-- **The path of periodic forms.**  Through a smooth connection form on `ℝ⁴` there is a path of
periodic forms, pure gauge near the sides of the unit cube, trivial at time zero, equal to a
scaled copy of the form on a small ball at time one, and with curvature energy bounded by the
energy of the form on the unit ball up to an arbitrary error. -/
theorem exists_torusFamily :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (𝔤 : Submodule ℝ 𝔹),
      (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i x, A i x ∈ 𝔤) → ∀ η > 0,
      ∃ ρ ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ A' : ℝ → Fin 4 → (Fin 4 → ℝ) → 𝔹,
        (∀ i, ContDiff ℝ ∞ fun p : ℝ × (Fin 4 → ℝ) => A' p.1 i p.2) ∧
        (∀ t i, Periodic (A' t i)) ∧ (∀ t i x, A' t i x ∈ 𝔤) ∧
        (∀ t i, ∀ x ∈ slab, A' t i x = 0) ∧ (∀ i x, A' 0 i x = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i, ∑ j, energy (curv (A' t) i j) ≤
          C₀ * (∫ x in unitBall, ∑ i, ∑ j, ‖curv A i j x‖ ^ 2) + η) ∧
        ∀ i, ∀ x ∈ unitBall, A' 1 i ((fun _ => 1 / 2) + ρ • x) = ρ⁻¹ • A i x := by
  obtain ⟨K, hK0, hK⟩ := exists_smoothTransition_deriv_le
  obtain ⟨L, hL0, hL⟩ := exists_foldJacobian_le
  refine ⟨20737, by norm_num, fun A 𝔤 hA hA𝔤 η hη => ?_⟩
  -- bounds near the ball
  obtain ⟨M₁', hM₁'⟩ := (isCompact_sqSum_le 2).exists_bound_of_continuousOn
    (continuous_density hA).continuousOn
  have hcA : Continuous fun y => ∑ i, ‖A i y‖ :=
    continuous_finsetSum _ fun i _ => (hA i).continuous.norm
  obtain ⟨M₀', hM₀'⟩ := (isCompact_sqSum_le 2).exists_bound_of_continuousOn hcA.continuousOn
  have hM₁ : ∀ y, sqSum y ≤ 2 → density A y ≤ max M₁' 0 := fun y hy =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM₁' y hy).trans (le_max_left _ _))
  have hM₀ : ∀ y, sqSum y ≤ 2 → ∀ i, ‖A i y‖ ≤ max M₀' 0 := fun y hy i =>
    ((Finset.single_le_sum (f := fun i => ‖A i y‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_abs_self _)).trans
        ((Real.norm_eq_abs _ ▸ hM₀' y hy).trans (le_max_left _ _))
  set M₁ := max M₁' 0
  set M₀ := max M₀' 0
  -- the collar and the cut-off radius
  obtain ⟨δ, hδ, hvol⟩ := exists_collar_lt
    (show 0 < η / (2 * (256 * L ^ 4 * M₁ + 1)) from div_pos hη (by
      have : 0 ≤ M₁ := le_max_right _ _
      positivity))
  set G := 144 * √M₁ + 96 * K * M₀ + 288 * M₀ ^ 2 with hG
  set T := max 4 (8192 * G ^ 2 / η) with hTdef
  have hT : 4 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  set R := 6 * √T + 4 with hRdef
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  have hR : 0 < R := by positivity
  set b : Fin 4 → ℝ := fun _ => -(R / 2)
  set P : ℝ × (Fin 4 → ℝ) → Fin 4 → 𝔹 :=
    fun p i => R • cutForm A δ T p.1 i (R • p.2 + b) with hPdef
  have hzero : ∀ i, ∀ p : ℝ × (Fin 4 → ℝ),
      (∃ j, p.2 j ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → P p i = 0 := by
    intro i p ⟨j, hj⟩
    have h38 : (3 / 8 : ℝ) ^ 2 ≤ (p.2 j - 1 / 2) ^ 2 := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hj
      rcases hj with hj | hj <;> nlinarith
    have : 2 * T ≤ sqSum (R • p.2 + b) := by
      refine le_trans ?_ (sq_le_sqSum _ j)
      have e : (R • p.2 + b) j = R * (p.2 j - 1 / 2) := by
        simp [b]
        ring
      rw [e, mul_pow]
      have hR2 : 36 * T ≤ R ^ 2 := by nlinarith [Real.sq_sqrt hT0.le]
      nlinarith [mul_le_mul hR2 h38 (by norm_num) (by positivity)]
    simp [hPdef, cutForm_of_ge hT0 this]
  have hPs : ∀ i, ContDiff ℝ ∞ fun p => P p i := fun i =>
    ((contDiff_cutForm hA hδ.1 i).comp (contDiff_fst.prodMk
      ((contDiff_snd.const_smul R).add contDiff_const))).const_smul R
  refine ⟨R⁻¹, ⟨inv_pos.2 hR, ?_⟩, fun t i x => P (t, fractVec x) i,
    fun i => contDiff_comp_fractVec (hPs i) (hzero i), fun t i x m => ?_,
    fun t i x => 𝔤.smul_mem _ (cutForm_mem hA𝔤 _ _ _ _ _), fun t i x hx => ?_,
    fun i x => ?_, fun t ht => ?_, fun i x hx => ?_⟩
  · rw [one_div, inv_lt_inv₀ hR (by norm_num)]
    linarith
  · exact congrArg (fun y => P (t, y) i) (funext fun j => Int.fract_add_intCast (x j) (m j))
  · obtain ⟨j, hj⟩ := hx
    refine hzero i _ ⟨j, ?_⟩
    simp only [fractVec, Int.fract_eq_self.2 ⟨hj.1, by linarith [hj.2]⟩]
    exact fun h => absurd h.1 (not_lt.2 hj.2)
  · simp [hPdef, cutForm, pullback, scaleForm]
  · -- the energy
    have hQs : ∀ i, ContDiff ℝ ∞ (cutForm A δ T t i) := fun i =>
      (contDiff_cutoff T).smul (contDiff_pullback_fold hA hδ.1 t i)
    have hAts : ∀ i, ContDiff ℝ ∞ fun x => P (t, fractVec x) i := fun i => by
      have h := contDiff_comp_fractVec (P := fun p => P p i) (hPs i) (hzero i)
      have h' : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => (t, x) := contDiff_const.prodMk contDiff_id
      exact ContDiff.comp (g := fun p : ℝ × (Fin 4 → ℝ) => P (p.1, fractVec p.2) i)
        (f := fun x : Fin 4 → ℝ => (t, x)) h h'
    refine (sum_energy_periodised_le (Q := cutForm A δ T t) hQs
      (fun x hx => fun i => cutForm_of_ge hT0 hx t i) hR b hAts).trans ?_
    refine ((integral_density_cutForm_le hA (fun s => (hK s).1) (hL δ hδ) hM₀ hM₁ hδ hT
      ht).trans ?_)
    have h1 : 256 * L ^ 4 * M₁ * volume.real {x : Fin 4 → ℝ | sqSum x ∈ Set.Ioc 1 (1 + δ)} ≤
        η / 2 := by
      have hM : 0 ≤ 256 * L ^ 4 * M₁ := mul_nonneg (by positivity) (le_max_right _ _)
      refine (mul_le_mul_of_nonneg_left hvol.le hM).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : 4096 * G ^ 2 / T ≤ η / 2 := by
      have : 8192 * G ^ 2 / η ≤ T := le_max_right _ _
      rw [div_le_iff₀ hη] at this
      rw [div_le_iff₀ hT0]
      linarith
    show _ ≤ 20737 * (∫ x in unitBall, density A x) + η
    linarith
  · -- time one on the small ball
    have hco : ∀ j, |x j| ≤ 1 := fun j =>
      abs_le_of_sq_le_sq (by simpa using (sq_le_sqSum x j).trans hx) zero_le_one
    have hR4 : R⁻¹ ≤ 1 / 4 := by
      rw [one_div, inv_le_inv₀ hR (by norm_num)]
      linarith
    have hfr : fractVec ((fun _ => 1 / 2) + R⁻¹ • x) = (fun _ => 1 / 2) + R⁻¹ • x := by
      refine fractVec_of_mem fun j => ?_
      have hj : -(1 / 4 * 1 : ℝ) ≤ R⁻¹ * x j ∧ R⁻¹ * x j ≤ 1 / 4 * 1 := abs_le.1 <| by
        rw [abs_mul, abs_of_pos (inv_pos.2 hR)]
        exact mul_le_mul hR4 (hco j) (abs_nonneg _) (by norm_num)
      constructor <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith [hj.1, hj.2]
    have hback : R • ((fun _ => 1 / 2) + R⁻¹ • x) + b = x := by
      ext j
      simp [b, hR.ne']
      ring
    have hx1 : sqSum x ≤ 1 := hx
    simp only [hfr, hPdef, hback, cutForm, cutoff_of_le hT0 (hx1.trans (by linarith)), pullback,
      pd_fold_of_le_one hδ.1 hx1, fold_of_le_one hδ.1 hx1, scaleForm, inv_inv]
    simp

end Gauge.Uhlenbeck
