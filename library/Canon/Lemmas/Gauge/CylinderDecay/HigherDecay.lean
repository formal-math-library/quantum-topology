/-
Exponential convergence in all derivatives of a flow whose velocity decays on the slices.
-/
import Canon.Lemmas.Analysis.ExponentialSmoothDecay
import Canon.Lemmas.Analysis.SegmentInterpolation
import Canon.Lemmas.Gauge.CylinderDecay.FourDimSystem
import Canon.Lemmas.Gauge.CylinderDecay.TimeDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From decay on the slices to decay of all derivatives

Let `a` be a flow whose velocity has square integrals on compact sets of at most `C exp (-δ t)` and
whose curvature has bounded covariant derivatives of every order on four-space.  Since its
gradient is bounded, the velocity then decays uniformly.  Interpolation along segments makes the
rates of decay of the covariant derivatives concave in the order, so one rate serves for all of
them.  By induction the same holds for the derivatives, and the flow converges to a flat
connection with all derivatives at that rate.

## Main results

* `Gauge.CylinderDecay.Model.IsFlow.exists_limit_of_l2_decay`: the convergence.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Metric Gauge.CurvatureEstimates SmoothDecay

noncomputable section

namespace Gauge.CylinderDecay

/-- The point of four-space with the given time and place, as a linear map. -/
def joinCLM : ℝ × Coord →L[ℝ] Space 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => join p.1 p.2
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [join]
      map_smul' := fun c p => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [join] }

/-- The linear map to four-space takes a time and a place to their point. -/
@[simp]
theorem joinCLM_apply (p : ℝ × Coord) : joinCLM p = join p.1 p.2 :=
  rfl

/-- A point moved along a vector of four-space. -/
theorem join_add_smul (t s : ℝ) (x : Coord) (e : Space 4) :
    join t x + s • e = join (t + s * timeOf e) (x + s • placeOf e) := by
  rw [← join_timeOf_placeOf (join t x + s • e)]
  simp

/-- A linear map on four-space through its values on the coordinate vectors. -/
theorem apply_eq_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Space 4 →L[ℝ] V) (v : Space 4) : L v = ∑ μ, v μ • L (basisVec μ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp

/-- The coordinates of a point of four-space are bounded by the size of its time and place. -/
theorem abs_join_apply_le (t : ℝ) (x : Coord) (μ : Fin 4) : |join t x μ| ≤ max |t| ‖x‖ := by
  refine Fin.cases ?_ (fun k => ?_) μ
  · exact le_max_left _ _
  · exact (norm_le_pi_norm x k).trans (le_max_right _ _)

/-- A nonnegative function with Lipschitz constant `L` at the centre of a box is small there when
its integral is. -/
theorem pow_four_le_integral {f : Coord → ℝ} {x : Coord} {h L : ℝ} (hL : 0 < L)
    (hf : ContinuousOn f (closedBall x h)) (h0 : ∀ y ∈ closedBall x h, 0 ≤ f y)
    (hlip : ∀ y ∈ closedBall x h, |f y - f x| ≤ L * ‖y - x‖) (hh : 0 ≤ h) (hx : f x ≤ 2 * L * h) :
    f x ^ 4 ≤ 2 * L ^ 3 * ∫ y in closedBall x h, f y := by
  set m := f x with hm
  have hm0 : 0 ≤ m := h0 x (mem_closedBall_self hh)
  set ρ := m / (2 * L) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρh : ρ ≤ h := by
    rw [hρ, div_le_iff₀ (by positivity)]
    linarith
  have hsub : closedBall x ρ ⊆ closedBall x h := closedBall_subset_closedBall hρh
  have hint : IntegrableOn f (closedBall x h) := hf.integrableOn_compact (isCompact_closedBall x h)
  have hvol : (volume : Measure Coord).real (closedBall x ρ) = (2 * ρ) ^ 3 := by
    rw [measureReal_def, Real.volume_pi_closedBall x hρ0, ENNReal.toReal_ofReal (by positivity)]
    simp
  have h1 : m / 2 * (2 * ρ) ^ 3 ≤ ∫ y in closedBall x h, f y := by
    have h2 : ∫ _ in closedBall x ρ, m / 2 ≤ ∫ y in closedBall x ρ, f y := by
      refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall x ρ).measure_lt_top.ne)
        (hint.mono_set hsub) measurableSet_closedBall fun y hy => ?_
      have h3 := (abs_le.1 (hlip y (hsub hy))).1
      have h4 : L * ‖y - x‖ ≤ m / 2 := by
        rw [mem_closedBall, dist_eq_norm] at hy
        refine (mul_le_mul_of_nonneg_left hy hL.le).trans (le_of_eq ?_)
        rw [hρ]
        field_simp
      linarith
    rw [setIntegral_const, hvol, smul_eq_mul, mul_comm] at h2
    exact h2.trans (setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_closedBall).mono h0) hsub.eventuallyLE)
  calc m ^ 4 = 2 * L ^ 3 * (m / 2 * (2 * ρ) ^ 3) := by
        rw [hρ]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

variable {ι : Type*}

/-- The covariant derivatives of the curvature of a path of connections in a coordinate system, as
functions of time and place. -/
def covPath (a : ℝ → ι → Fin 3 → Coord → Fib) (γ : ι) (k : ℕ) (I : Fin (k + 2) → Fin 4)
    (p : ℝ × Coord) : Fib :=
  covTensor fibBracket (flowForm a γ) k I (joinCLM p)

/-- The components of the form on four-space, as functions of time and place. -/
def formPath (a : ℝ → ι → Fin 3 → Coord → Fib) (γ : ι) (μ : Fin 4) (p : ℝ × Coord) : Fib :=
  flowForm a γ μ (joinCLM p)

/-- Time and place of the coordinate system give a point of its cylinder. -/
theorem mapsTo_joinCLM [Fintype ι] (Y : Model ι) (γ : ι) :
    MapsTo joinCLM (Ioi 0 ×ˢ Y.Q γ) (cylinder (Y.Q γ)) :=
  fun p hp => by simpa [cylinder] using hp

namespace Model.IsFlow

variable [Fintype ι] {Y : Model ι} {a : ℝ → ι → Fin 3 → Coord → Fib} {γ : ι}

/-- The covariant derivatives are smooth in time and place. -/
theorem contDiffOn_covPath (ha : Y.IsFlow a) (k : ℕ) (I : Fin (k + 2) → Fin 4) :
    ContDiffOn ℝ ∞ (covPath a γ k I) (Ioi 0 ×ˢ Y.Q γ) :=
  (CurvatureEstimates.contDiffOn_covTensor (isOpen_cylinder (Y.isOpen_Q γ))
    (ha.contDiffOn_flowForm γ) k I).comp joinCLM.contDiff.contDiffOn (mapsTo_joinCLM Y γ)

/-- The components of the form are smooth in time and place. -/
theorem contDiffOn_formPath (ha : Y.IsFlow a) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (formPath a γ μ) (Ioi 0 ×ˢ Y.Q γ) :=
  (ha.contDiffOn_flowForm γ μ).comp joinCLM.contDiff.contDiffOn (mapsTo_joinCLM Y γ)

/-- The differential of a covariant derivative in terms of the next ones. -/
theorem fderiv_covPath (ha : Y.IsFlow a) (k : ℕ) (I : Fin (k + 2) → Fin 4) {p : ℝ × Coord}
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Y.Q γ) :
    fderiv ℝ (covPath a γ k I) p = ∑ μ : Fin 4,
      ContinuousLinearMap.smulRightL ℝ (ℝ × Coord) Fib
        ((EuclideanSpace.proj μ : Space 4 →L[ℝ] ℝ).comp joinCLM)
        (covPath a γ (k + 1) (Fin.cons μ I) p - br (formPath a γ μ p) (covPath a γ k I p)) := by
  have hT : DifferentiableAt ℝ (covTensor fibBracket (flowForm a γ) k I) (joinCLM p) :=
    CurvatureEstimates.differentiableAt_of_contDiffOn (isOpen_cylinder (Y.isOpen_Q γ))
      (CurvatureEstimates.contDiffOn_covTensor (isOpen_cylinder (Y.isOpen_Q γ))
        (ha.contDiffOn_flowForm γ) k I) (mapsTo_joinCLM Y γ hp)
  have h : HasFDerivAt (covPath a γ k I) _ p := hT.hasFDerivAt.comp p joinCLM.hasFDerivAt
  rw [h.fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, apply_eq_sum, sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [covPath, formPath, covTensor_cons, covD, CurvatureEstimates.pd, fibBracket]

/-- The velocity is the part of the curvature along the time. -/
theorem velocity_eq_covPath (ha : Y.IsFlow a) (i : Fin 3) :
    EqOn (fun p : ℝ × Coord => velocity a p.1 γ i p.2) (covPath a γ 0 ![0, i.succ])
      (Ioi 0 ×ˢ Y.Q γ) := fun p hp => by
  simp only [covPath, covTensor_pair]
  rw [ha.curv_flowForm_zero (mapsTo_joinCLM Y γ hp)]
  simp

/-- Decay of the curvature in some order makes the connection bounded in that order. -/
theorem decayBound_formPath (ha : Y.IsFlow a) {m : ℕ} {r : ℝ} (hr : 0 < r)
    (h : ∀ I, DecayBound (Y.Q γ) m r (covPath a γ 0 I)) (μ : Fin 4) :
    DecayBound (Y.Q γ) m 0 (formPath a γ μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · intro K _ _
    refine ⟨0, fun t _ x _ => ?_⟩
    rw [show formPath a γ 0 = fun _ => 0 from rfl,
      iteratedFDeriv_fun_zero]
    simp
  · refine (decayBound_zero_of_timeDeriv (Y.isOpen_Q γ) (ha.smooth γ i) (fun t ht x hx => ?_) hr
      ((h ![0, i.succ]).congr (Y.isOpen_Q γ) (ha.velocity_eq_covPath i))).congr (Y.isOpen_Q γ)
      fun p _ => ?_
    · exact ha.hasDerivAt ht γ i hx
    · simp [formPath]

/-- Decay of all covariant derivatives at one rate is decay of all derivatives. -/
theorem decayBound_covPath (ha : Y.IsFlow a) {r : ℝ} (hr : 0 < r)
    (h : ∀ k I, DecayBound (Y.Q γ) 0 r (covPath a γ k I)) (m : ℕ) :
    ∀ k I, DecayBound (Y.Q γ) m r (covPath a γ k I) := by
  suffices hm : ∀ i ≤ m, ∀ k I, DecayBound (Y.Q γ) i r (covPath a γ k I) from hm m le_rfl
  induction m with
  | zero => exact fun i hi => by rw [Nat.le_zero.1 hi]; exact h
  | succ m ih =>
    intro i hi k I
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact ih i (Nat.le_of_lt_succ hlt) k I
    have hQ := Y.isOpen_Q γ
    have hA : ∀ j ≤ m, ∀ μ, DecayBound (Y.Q γ) j 0 (formPath a γ μ) := fun j hj =>
      ha.decayBound_formPath hr (ih j hj 0)
    have hbr : ∀ μ, ContDiffOn ℝ ∞ (fun p => br (formPath a γ μ p) (covPath a γ k I p))
        (Ioi 0 ×ˢ Y.Q γ) := fun μ =>
      (br.contDiff.comp_contDiffOn (ha.contDiffOn_formPath μ)).clm_apply (ha.contDiffOn_covPath k I)
    have hd : ∀ μ, ContDiffOn ℝ ∞ (fun p => covPath a γ (k + 1) (Fin.cons μ I) p -
        br (formPath a γ μ p) (covPath a γ k I p)) (Ioi 0 ×ˢ Y.Q γ) := fun μ =>
      (ha.contDiffOn_covPath (k + 1) _).sub (hbr μ)
    refine DecayBound.of_fderiv ((DecayBound.sum hQ Finset.univ (fun μ _ => ?_) fun μ _ =>
      (ContinuousLinearMap.contDiff _).comp_contDiffOn (hd μ)).congr hQ
        fun p hp => ha.fderiv_covPath k I hp)
    exact (((ih m le_rfl (k + 1) _).sub hQ (DecayBound.bilinear hQ br (ha.contDiffOn_formPath μ)
      (ha.contDiffOn_covPath k I) (fun j hj => hA j hj μ) fun j hj => ih j hj k I)
      (ha.contDiffOn_covPath (k + 1) _) (hbr μ)).clm_comp hQ (hd μ)
      (ContinuousLinearMap.smulRightL ℝ (ℝ × Coord) Fib
        ((EuclideanSpace.proj μ : Space 4 →L[ℝ] ℝ).comp joinCLM)))

/-- Bounds on the tensors are bounds on their components. -/
theorem decayBound_zero_of_covNormSq
    (hb : ∀ K ⊆ Y.Q γ, IsCompact K → ∀ k, ∃ C : ℝ, ∀ t ≥ 1, ∀ x ∈ K,
      covNormSq fibBracket (flowForm a γ) k (join t x) ≤ C) (k : ℕ) (I : Fin (k + 2) → Fin 4) :
    DecayBound (Y.Q γ) 0 0 (covPath a γ k I) := fun K hKQ hK => by
  obtain ⟨C, hC⟩ := hb K hKQ hK k
  refine ⟨Real.sqrt C, fun t ht x hx => ?_⟩
  rw [norm_iteratedFDeriv_zero]
  simpa [covPath] using (norm_covTensor_le k I (join t x)).trans (Real.sqrt_le_sqrt (hC t ht x hx))

/-- **Uniform decay of the velocity** from bounded derivatives and decay of its square
integrals. -/
theorem decayBound_velocity (ha : Y.IsFlow a) {δ : ℝ}
    (hb : ∀ k I, DecayBound (Y.Q γ) 0 0 (covPath a γ k I))
    (hd : ∀ K ⊆ Y.Q γ, IsCompact K → ∃ C : ℝ, ∀ t ≥ 1,
      ∫ x in K, ∑ i, ‖velocity a t γ i x‖ ^ 2 ≤ C * Real.exp (-δ * t)) (i : Fin 3) :
    DecayBound (Y.Q γ) 0 (δ / 8) (covPath a γ 0 ![0, i.succ]) := by
  intro K hKQ hK
  obtain ⟨h, hh, hKh⟩ := hK.exists_cthickening_subset_open (Y.isOpen_Q γ) hKQ
  set K' := cthickening h K
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨M, hM0, hM⟩ := (hb 0 ![0, i.succ]).exists_nonneg hKh hK'
  choose Bμ hBμ0 hBμ using fun μ : Fin 4 =>
    (hb 1 (Fin.cons μ ![0, i.succ])).exists_nonneg hKh hK'
  set B := ∑ μ, Bμ μ
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun μ _ => hBμ0 μ
  obtain ⟨C, hC⟩ := hd K' hKh hK'
  simp only [norm_iteratedFDeriv_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hM hBμ
  set L := 8 * M * B + M ^ 2 / (2 * h) + 1
  have hL : 0 < L := by positivity
  set A := max (2 * L ^ 3 * C) 1
  refine ⟨A, fun t ht x hx => ?_⟩
  have ht0 : (0 : ℝ) < t := one_pos.trans_le ht
  set T := covTensor fibBracket (flowForm a γ) 0 ![0, i.succ] with hTdef
  have hball : closedBall x h ⊆ K' := closedBall_subset_cthickening hx h
  have hmem : ∀ y ∈ closedBall x h, join t y ∈ cylinder (Y.Q γ) := fun y hy =>
    mapsTo_joinCLM Y γ (show (t, y) ∈ Ioi (0 : ℝ) ×ˢ Y.Q γ from ⟨ht0, hKh (hball hy)⟩)
  have hΩ := isOpen_cylinder (Y.isOpen_Q γ)
  have hT : ∀ y ∈ closedBall x h, DifferentiableAt ℝ T (join t y) := fun y hy =>
    CurvatureEstimates.differentiableAt_of_contDiffOn hΩ
      (CurvatureEstimates.contDiffOn_covTensor hΩ (ha.contDiffOn_flowForm γ) 0 _) (hmem y hy)
  set f : Coord → ℝ := fun y =>
    ⟪covPath a γ 0 ![0, i.succ] (t, y), covPath a γ 0 ![0, i.succ] (t, y)⟫
  have hder : ∀ y ∈ closedBall x h, HasFDerivWithinAt f
      ((fderiv ℝ (fun q => ⟪T q, T q⟫) (join t y)).comp
        (joinCLM.comp (ContinuousLinearMap.inr ℝ ℝ Coord))) (closedBall x h) y := fun y hy => by
    have h1 : HasFDerivAt (fun y : Coord => joinCLM (t, y))
        (joinCLM.comp (ContinuousLinearMap.inr ℝ ℝ Coord)) y :=
      joinCLM.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
    exact (((hT y hy).inner ℝ (hT y hy)).hasFDerivAt.comp y h1).hasFDerivWithinAt
  have hgrad : ∀ y ∈ closedBall x h, ‖(fderiv ℝ (fun q => ⟪T q, T q⟫) (join t y)).comp
      (joinCLM.comp (ContinuousLinearMap.inr ℝ ℝ Coord))‖ ≤ L := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun w => ?_
    rw [ContinuousLinearMap.comp_apply, apply_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ μ : Fin 4, ‖(joinCLM.comp (ContinuousLinearMap.inr ℝ ℝ Coord)) w μ •
        fderiv ℝ (fun q => ⟪T q, T q⟫) (join t y) (basisVec μ)‖ ≤ ‖w‖ * (2 * M * Bμ μ) := by
      intro μ
      rw [norm_smul]
      refine mul_le_mul ((abs_join_apply_le _ _ μ).trans (by simp)) ?_ (norm_nonneg _)
        (norm_nonneg _)
      have e := CurvatureEstimates.pd_inner (β := fibBracket) (a := flowForm a γ)
        (hT y hy) (hT y hy) μ
      rw [real_inner_comm (covD fibBracket (flowForm a γ) μ T (join t y)), ← two_mul,
        hTdef, ← covTensor_cons] at e
      rw [show fderiv ℝ (fun q => ⟪T q, T q⟫) (join t y) (basisVec μ) = _ from e, norm_mul,
        Real.norm_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hBμ μ t ht y (hball hy)) (hM t ht y (hball hy)) (norm_nonneg _)
          (hBμ0 μ)).trans_eq (mul_comm _ _)))
        two_pos.le
    refine (Finset.sum_le_sum fun μ _ => hterm μ).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm L]
    have : 0 ≤ M ^ 2 / (2 * h) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hM0 hB0]) (norm_nonneg _)
  have hlip : ∀ y ∈ closedBall x h, |f y - f x| ≤ L * ‖y - x‖ := fun y hy =>
    (convex_closedBall x h).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hgrad
      (mem_closedBall_self hh.le) hy
  have hfx : f x ≤ 2 * L * h := by
    have h1 : f x ≤ M ^ 2 := by
      simp only [f, real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM t ht x (hball (mem_closedBall_self hh.le))) 2
    have h2 : M ^ 2 = 2 * (M ^ 2 / (2 * h)) * h := by field_simp
    have h3 : M ^ 2 / (2 * h) ≤ L := by
      have := mul_nonneg hM0 hB0
      simp only [L]
      linarith
    nlinarith
  have h4 := pow_four_le_integral hL (fun y hy => (hder y hy).continuousWithinAt)
    (fun y _ => real_inner_self_nonneg) hlip hh.le hfx
  have hcont : ContinuousOn (fun y => ∑ j, ‖velocity a t γ j y‖ ^ 2) K' :=
    continuousOn_finsetSum _ fun j _ => (((ha.isForm_velocity ht0).smooth γ j).continuousOn.mono
      hKh).norm.pow 2
  have hint : ∫ y in closedBall x h, f y ≤ C * Real.exp (-δ * t) := by
    refine le_trans ?_ (hC t ht)
    refine le_trans ?_ (setIntegral_mono_set (hcont.integrableOn_compact hK')
      (Eventually.of_forall fun y => Finset.sum_nonneg fun j _ => sq_nonneg _) hball.eventuallyLE)
    refine setIntegral_mono_on
      (ContinuousOn.integrableOn_compact (isCompact_closedBall x h)
        fun y hy => (hder y hy).continuousWithinAt)
      ((hcont.mono hball).integrableOn_compact (isCompact_closedBall x h))
      measurableSet_closedBall fun y hy => ?_
    simp only [f, real_inner_self_eq_norm_sq]
    rw [← ha.velocity_eq_covPath i (show (t, y) ∈ Ioi (0 : ℝ) ×ˢ Y.Q γ from ⟨ht0, hKh (hball hy)⟩)]
    exact Finset.single_le_sum (f := fun j => ‖velocity a t γ j y‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [norm_iteratedFDeriv_zero]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
  calc ‖covPath a γ 0 ![0, i.succ] (t, x)‖ ^ 8 = f x ^ 4 := by
        simp only [f, real_inner_self_eq_norm_sq]
        ring
    _ ≤ 2 * L ^ 3 * (C * Real.exp (-δ * t)) :=
        h4.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    _ ≤ A ^ 8 * Real.exp (-δ * t) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
          (le_self_pow₀ (le_max_right _ _) (by norm_num))) (Real.exp_pos _).le
    _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- The components of the curvature decay at the rate of the velocity. -/
theorem decayBound_curv (ha : Y.IsFlow a) {r : ℝ}
    (h : ∀ i : Fin 3, DecayBound (Y.Q γ) 0 r (covPath a γ 0 ![0, i.succ]))
    (I : Fin 2 → Fin 4) : DecayBound (Y.Q γ) 0 r (covPath a γ 0 I) := by
  intro K hKQ hK
  choose C hC0 hC using fun i => (h i).exists_nonneg hKQ hK
  choose D hD using fun i j => hK.exists_bound_of_continuousOn
    ((Y.N_smooth γ i j).continuousOn.mono hKQ)
  refine ⟨∑ i, C i + ∑ i, ∑ j, |D i j| * C j, fun t ht x hx => ?_⟩
  have ht0 : (0 : ℝ) < t := one_pos.trans_le ht
  have hp : join t x ∈ cylinder (Y.Q γ) :=
    mapsTo_joinCLM Y γ (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ Y.Q γ from ⟨ht0, hKQ hx⟩)
  set e := Real.exp (-r * t)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hsC : ∀ i, C i ≤ ∑ i, C i := fun i =>
    Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)
  have hD0 : ∀ i, 0 ≤ ∑ j, |D i j| * C j := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC0 j)
  have hS0 : 0 ≤ ∑ i, ∑ j, |D i j| * C j := Finset.sum_nonneg fun i _ => hD0 i
  set S := (∑ i, C i + ∑ i, ∑ j, |D i j| * C j) * e
  have hS : 0 ≤ S := mul_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hC0 i) hS0) he
  have hvel : ∀ i, ‖velocity a t γ i x‖ ≤ C i * e := fun i => by
    have h1 := hC i t ht x hx
    rwa [norm_iteratedFDeriv_zero,
      ← ha.velocity_eq_covPath i (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ Y.Q γ from ⟨ht0, hKQ hx⟩)] at h1
  have htime : ∀ i : Fin 3,
      ‖CurvatureEstimates.curv fibBracket (flowForm a γ) 0 i.succ (join t x)‖ ≤ S := fun i => by
    rw [ha.curv_flowForm_zero hp, timeOf_join, placeOf_join]
    exact (hvel i).trans (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (hsC i) hS0) he)
  have hplace : ∀ i : Fin 3, ‖CurvatureEstimates.curv fibBracket (flowForm a γ)
      (i + 1).succ (i + 2).succ (join t x)‖ ≤ S := fun i => by
    rw [ha.curv_flowForm_succ hp, timeOf_join, placeOf_join, ← norm_neg,
      ← ha.eqn t ht0 γ i x (hKQ hx)]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (show ∑ j, |D i j| * C j * e ≤ S from ?_)
    · rw [norm_smul, mul_assoc]
      exact mul_le_mul ((hD i j x hx).trans (le_abs_self _)) (hvel j) (norm_nonneg _) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        (Finset.sum_nonneg fun j _ => hC0 j)
        (Finset.single_le_sum (fun j _ => hD0 j) (Finset.mem_univ i))) he
  have hdiag : ∀ p : Fin 4,
      CurvatureEstimates.curv fibBracket (flowForm a γ) p p (join t x) = 0 := fun p => by
    simp [CurvatureEstimates.curv, fibBracket]
  rw [norm_iteratedFDeriv_zero]
  simp only [covPath, covTensor, joinCLM_apply]
  rcases Fin.eq_zero_or_eq_succ (I 0) with h0 | ⟨p, hp'⟩
  · rcases Fin.eq_zero_or_eq_succ (I 1) with h1 | ⟨q, hq⟩
    · rw [h0, h1, hdiag, norm_zero]
      exact hS
    · rw [h0, hq]
      exact htime q
  · rcases Fin.eq_zero_or_eq_succ (I 1) with h1 | ⟨q, hq⟩
    · rw [hp', h1, CurvatureEstimates.curv_swap, norm_neg]
      exact htime p
    · rw [hp', hq]
      obtain ⟨e1, e2, e3, e4, e5⟩ : p + 2 + 1 = p ∧ p + 2 + 2 = p + 1 ∧ p + 1 + 1 = p + 2 ∧
          p + 1 + 2 = p ∧ (q = p ∨ q = p + 1 ∨ q = p + 2) :=
        (by decide : ∀ p q : Fin 3, p + 2 + 1 = p ∧ p + 2 + 2 = p + 1 ∧ p + 1 + 1 = p + 2 ∧
          p + 1 + 2 = p ∧ (q = p ∨ q = p + 1 ∨ q = p + 2)) p q
      rcases e5 with rfl | rfl | rfl
      · rw [hdiag, norm_zero]
        exact hS
      · have := hplace (p + 2)
        rwa [e1, e2] at this
      · have := hplace (p + 1)
        rw [e3, e4] at this
        rwa [CurvatureEstimates.curv_swap, norm_neg]

/-- **Interpolation of the rates of decay.** -/
theorem decayBound_interpolate (ha : Y.IsFlow a) (k : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : ∀ I, DecayBound (Y.Q γ) 0 r (covPath a γ k I))
    (h2 : ∀ I, DecayBound (Y.Q γ) 0 s (covPath a γ (k + 2) I))
    (h0 : ∀ I, DecayBound (Y.Q γ) 0 0 (covPath a γ (k + 1) I)) (I : Fin (k + 1 + 2) → Fin 4) :
    DecayBound (Y.Q γ) 0 (min r ((r + s) / 2)) (covPath a γ (k + 1) I) := by
  obtain ⟨μ, J, rfl⟩ : ∃ μ J, I = Fin.cons μ J := ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
  intro K hKQ hK
  obtain ⟨h', hh', hKh⟩ := hK.exists_cthickening_subset_open (Y.isOpen_Q γ) hKQ
  set h := min h' 1
  have hh : 0 < h := lt_min hh' one_pos
  have hh1 : h ≤ 1 := min_le_right _ _
  set K' := cthickening h' K
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨C₁, hC₁0, hC₁⟩ := (h1 J).exists_nonneg hKh hK'
  obtain ⟨C₂, hC₂0, hC₂⟩ := (h2 (Fin.cons μ (Fin.cons μ J))).exists_nonneg hKh hK'
  obtain ⟨C₀, hC₀0, hC₀⟩ := (h0 (Fin.cons μ J)).exists_nonneg hKQ hK
  simp only [norm_iteratedFDeriv_zero, neg_zero, zero_mul, Real.exp_zero, mul_one,
    covPath, joinCLM_apply, covTensor_cons] at hC₁ hC₂ hC₀
  set q := min r ((r + s) / 2)
  have hq0 : 0 ≤ q := le_min hr (by linarith)
  set A := 8 * C₁ * C₂ * Real.exp (r + s) + 4 * C₁ ^ 2 * Real.exp (2 * r) / h ^ 2
  have hA : 0 ≤ A := by positivity
  refine ⟨Real.sqrt A + C₀ * Real.exp (2 * q), fun t ht x hx => ?_⟩
  rw [norm_iteratedFDeriv_zero]
  simp only [covPath, joinCLM_apply, covTensor_cons]
  rw [add_mul]
  rcases lt_or_ge t 2 with ht2 | ht2
  · refine (hC₀ t ht x hx).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hC₀0 (Real.one_le_exp (by nlinarith))
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have hΩ := isOpen_cylinder (Y.isOpen_Q γ)
  set A₄ := flowForm a γ with hA₄
  set T := covTensor fibBracket A₄ k J
  set D := covD fibBracket A₄ μ T
  set E := covD fibBracket A₄ μ D
  set line : ℝ → Space 4 := fun u => join t x + u • basisVec μ
  set tu : ℝ → ℝ := fun u => t + u * timeOf (basisVec μ)
  set xu : ℝ → Coord := fun u => x + u • placeOf (basisVec μ)
  have hline : ∀ u, line u = join (tu u) (xu u) := fun u => join_add_smul _ _ _ _
  have htime : |timeOf (basisVec μ)| ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [timeOf_basisVec_zero]
    · simp [timeOf_basisVec_succ]
  have hplace : ‖placeOf (basisVec μ)‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [placeOf_basisVec_zero]
    · simp [placeOf_basisVec_succ, Pi.norm_single]
  have hu : ∀ u ∈ Icc (-h) h, t - 1 ≤ tu u ∧ xu u ∈ K' := by
    intro u hu
    have hu' : |u| ≤ h := abs_le.2 hu
    refine ⟨?_, closedBall_subset_cthickening hx h' ?_⟩
    · have h3 : |u * timeOf (basisVec μ)| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (hu'.trans hh1) (abs_nonneg _) htime
      simp only [tu]
      linarith [(abs_le.1 h3).1]
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact ((mul_le_of_le_one_right (abs_nonneg u) hplace).trans hu').trans (min_le_left _ _)
  have hmem : ∀ u ∈ Icc (-h) h, line u ∈ cylinder (Y.Q γ) := fun u hu' => by
    rw [hline]
    exact mapsTo_joinCLM Y γ (show (tu u, xu u) ∈ Ioi (0 : ℝ) ×ˢ Y.Q γ from
      ⟨show 0 < tu u by linarith [(hu u hu').1], hKh (hu u hu').2⟩)
  set M := C₁ * Real.exp (-r * (t - 1))
  set B := C₂ * Real.exp (-s * (t - 1))
  have hM : ∀ u ∈ Icc (-h) h, ‖T (line u)‖ ≤ M := fun u hu' => by
    rw [hline]
    exact (hC₁ (tu u) (by linarith [(hu u hu').1]) _ (hu u hu').2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [(hu u hu').1])) hC₁0)
  have hB : ∀ u ∈ Icc (-h) h, ‖E (line u)‖ ≤ B := fun u hu' => by
    rw [hline]
    exact (hC₂ (tu u) (by linarith [(hu u hu').1]) _ (hu u hu').2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [(hu u hu').1])) hC₂0)
  have hsT : ContDiffOn ℝ ∞ T (cylinder (Y.Q γ)) :=
    CurvatureEstimates.contDiffOn_covTensor hΩ (ha.contDiffOn_flowForm γ) k J
  have hsD : ContDiffOn ℝ ∞ D (cylinder (Y.Q γ)) :=
    CurvatureEstimates.contDiffOn_covD hΩ (ha.contDiffOn_flowForm γ) hsT μ
  have hder : ∀ {f g : Space 4 → Fib}, ContDiffOn ℝ ∞ f (cylinder (Y.Q γ)) →
      ContDiffOn ℝ ∞ g (cylinder (Y.Q γ)) → ∀ u ∈ Icc (-h) h,
      HasDerivAt (fun u => ⟪f (line u), g (line u)⟫)
        (⟪covD fibBracket A₄ μ f (line u), g (line u)⟫ +
          ⟪f (line u), covD fibBracket A₄ μ g (line u)⟫) u := by
    intro f g hf hg u hu'
    have hf' := CurvatureEstimates.differentiableAt_of_contDiffOn hΩ hf (hmem u hu')
    have hg' := CurvatureEstimates.differentiableAt_of_contDiffOn hΩ hg (hmem u hu')
    have h3 : HasDerivAt line (basisVec μ) u := by
      simpa [line] using ((hasDerivAt_id' u).smul_const (basisVec μ)).const_add (join t x)
    have h4 := (hf'.inner ℝ hg').hasFDerivAt.comp_hasDerivAt u h3
    refine h4.congr_deriv ?_
    exact CurvatureEstimates.pd_inner (β := fibBracket) (a := A₄) hf' hg' μ
  have key := SegmentInterpolation.le_of_deriv2 (M := M) (B := B)
    (φ' := fun u => ⟪D (line u), T (line u)⟫ + ⟪T (line u), D (line u)⟫)
    (ψ := fun u => ⟪D (line u), D (line u)⟫) hh (by positivity) (by positivity)
    (hder hsT hsT) (fun u hu' => (hder hsD hsT u hu').add (hder hsT hsD u hu'))
    (hder hsD hsD)
    (fun u hu' => ⟨real_inner_self_nonneg, by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM u hu') 2⟩)
    (fun u _ => real_inner_self_nonneg)
    (fun u hu' => by
      have h3 : |⟪E (line u), T (line u)⟫| ≤ M * B := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hB u hu') (hM u hu') (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
      show _ ≤ ⟪E (line u), T (line u)⟫ + ⟪D (line u), D (line u)⟫ +
        (⟪D (line u), D (line u)⟫ + ⟪T (line u), E (line u)⟫)
      rw [real_inner_comm (E (line u)) (T (line u))]
      linarith [(abs_le.1 h3).1])
    (fun u hu' => by
      show |⟪E (line u), D (line u)⟫ + ⟪D (line u), E (line u)⟫| ≤ _
      rw [real_inner_comm (E (line u)) (D (line u)), ← two_mul, abs_mul, abs_two,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hB u hu') (norm_nonneg _))) two_pos.le)
  simp only [line, zero_smul, add_zero, real_inner_self_eq_norm_sq] at key
  refine (abs_le_of_sq_le_sq' ((key.trans (b := 8 * M * B + 4 * M ^ 2 / h ^ 2) le_rfl).trans
    ((show 8 * M * B + 4 * M ^ 2 / h ^ 2 ≤ A * Real.exp (-q * t) ^ 2 from ?_).trans_eq ?_))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).2
  · show 8 * M * B + 4 * M ^ 2 / h ^ 2 ≤ A * Real.exp (-q * t) ^ 2
    have e1 : Real.exp (-r * (t - 1)) * Real.exp (-s * (t - 1)) ≤
        Real.exp (r + s) * Real.exp (-q * t) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith [min_le_right r ((r + s) / 2)]
    have e2 : Real.exp (-r * (t - 1)) ^ 2 ≤ Real.exp (2 * r) * Real.exp (-q * t) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith [min_le_left r ((r + s) / 2)]
    calc 8 * M * B + 4 * M ^ 2 / h ^ 2
        = 8 * C₁ * C₂ * (Real.exp (-r * (t - 1)) * Real.exp (-s * (t - 1))) +
          4 * C₁ ^ 2 / h ^ 2 * Real.exp (-r * (t - 1)) ^ 2 := by simp only [M, B]; ring
      _ ≤ 8 * C₁ * C₂ * (Real.exp (r + s) * Real.exp (-q * t) ^ 2) +
          4 * C₁ ^ 2 / h ^ 2 * (Real.exp (2 * r) * Real.exp (-q * t) ^ 2) := by gcongr
      _ = _ := by simp only [A]; ring
  · rw [mul_pow, Real.sq_sqrt hA]

/-- **Convergence in all derivatives.**  A flow whose velocity decays exponentially in the square
norm on compact sets and whose curvature has bounded covariant derivatives converges to a flat
connection, with all derivatives at one exponential rate. -/
theorem exists_limit_of_l2_decay (ha : Y.IsFlow a) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ γ, ∀ K ⊆ Y.Q γ, IsCompact K → ∀ k, ∃ C : ℝ, ∀ t ≥ 1, ∀ x ∈ K,
      covNormSq fibBracket (cylinderForm fun s => a s γ) k (join t x) ≤ C)
    (hd : ∀ γ, ∀ K ⊆ Y.Q γ, IsCompact K → ∃ C : ℝ, ∀ t ≥ 1,
      ∫ x in K, ∑ i, ‖velocity a t γ i x‖ ^ 2 ≤ C * Real.exp (-δ * t)) :
    ∃ δ' > 0, ∃ b : ι → Fin 3 → Coord → Fib, Y.IsConn b ∧
      (∀ γ i, ∀ x ∈ Y.Q γ, Gauge.CylinderDecay.curv (b γ) i x = 0) ∧
      ∀ γ i (m : ℕ), ∀ K ⊆ Y.Q γ, IsCompact K → ∃ C : ℝ, ∀ t ≥ 1, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun p : ℝ × Coord => a p.1 γ i p.2 - b γ i p.2) (t, x)‖ ≤
          C * Real.exp (-δ' * t) := by
  set r := δ / 16
  have hr : 0 < r := by positivity
  have hcov : ∀ γ k I, DecayBound (Y.Q γ) 0 r (covPath a γ k I) := by
    intro γ
    have h0 := decayBound_zero_of_covNormSq (hb γ)
    intro k
    have := SegmentInterpolation.half_rate_all_orders
      (P := fun k q => ∀ I, DecayBound (Y.Q γ) 0 q (covPath a γ k I)) (r₀ := δ / 8) (by positivity)
      (fun k q q' hq h I => (h I).mono hq) h0
      (ha.decayBound_curv (ha.decayBound_velocity h0 (hd γ)))
      (fun k q q' hq hq' h h' => ha.decayBound_interpolate k hq hq' h h' (h0 (k + 1))) k
    intro I
    exact (this I).mono (by simp only [r]; linarith)
  have hvel : ∀ γ i m,
      DecayBound (Y.Q γ) m r fun p : ℝ × Coord => velocity a p.1 γ i p.2 := fun γ i m =>
    (ha.decayBound_covPath hr (hcov γ) m 0 _).congr (Y.isOpen_Q γ) (ha.velocity_eq_covPath i)
  choose b hbs hbd using fun γ i => SmoothDecay.exists_limit (Y.isOpen_Q γ) (ha.smooth γ i)
    (fun t ht x hx => ha.hasDerivAt ht γ i hx) hr (hvel γ i)
  have hlim : ∀ γ i, ∀ x ∈ Y.Q γ, Tendsto (fun t => a t γ i x) atTop (𝓝 (b γ i x)) :=
    fun γ i x hx => by
    have h := (hbd γ i 0).tendsto_zero hr hx
    simp only [norm_iteratedFDeriv_zero] at h
    exact tendsto_iff_norm_sub_tendsto_zero.2 h
  have hpd : ∀ γ i l, ∀ x ∈ Y.Q γ,
      Tendsto (fun t => pd l (a t γ i) x) atTop (𝓝 (pd l (b γ i) x)) := by
    intro γ i l x hx
    have hQ := Y.isOpen_Q γ
    have hg : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => a p.1 γ i p.2 - b γ i p.2) (Ioi 0 ×ˢ Y.Q γ) :=
      (ha.smooth γ i).sub ((hbs γ i).comp contDiff_snd.contDiffOn fun p hp => hp.2)
    have h := (hbd γ i 1).tendsto_zero hr hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_
      (by simpa using h.mul_const ‖((0, Pi.single l 1) : ℝ × Coord)‖)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← Gauge.CylinderDecay.pd_sub
      ((((ha.isConn t ht).smooth γ i).contDiffAt (hQ.mem_nhds hx)).differentiableAt (by simp))
      (((hbs γ i).contDiffAt (hQ.mem_nhds hx)).differentiableAt (by simp)),
      pd_slice (F := fun t y => a t γ i y - b γ i y) hQ hg ht hx]
    simpa using ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun p : ℝ × Coord => a p.1 γ i p.2 - b γ i p.2) (t, x)) (0, Pi.single l 1)
  refine ⟨r, hr, b, ⟨hbs, fun γ δ' x hx i v => ?_⟩, fun γ i x hx => ?_,
    fun γ i m K hKQ hK => hbd γ i m K hKQ hK⟩
  · have hxQ := Y.O_subset γ δ' hx
    have hyQ := Y.O_subset δ' γ (Y.τ_mem γ δ' hx)
    have h1 : Tendsto (fun t => pd i (Y.g γ δ') x v + br (a t γ i x) (Y.g γ δ' x v)) atTop
        (𝓝 (pd i (Y.g γ δ') x v + br (b γ i x) (Y.g γ δ' x v))) :=
      tendsto_const_nhds.add (((br.flip (Y.g γ δ' x v)).continuous.tendsto _).comp (hlim γ i x hxQ))
    refine tendsto_nhds_unique h1 ?_
    refine Tendsto.congr'
      ((eventually_gt_atTop 0).mono fun t ht => ((ha.isConn t ht).trans γ δ' x hx i v).symm) ?_
    exact ((Y.g γ δ' x).comp (br.flip v)).continuous.tendsto _ |>.comp
      (tendsto_finsetSum _ fun j _ => (hlim δ' j _ hyQ).const_smul _)
  · have hv : ∀ j, Tendsto (fun t => velocity a t γ j x) atTop (𝓝 0) := fun j => by
      have h := (hvel γ j 0).tendsto_zero hr hx
      simp only [norm_iteratedFDeriv_zero] at h
      exact tendsto_zero_iff_norm_tendsto_zero.2 h
    have hbr : Tendsto (fun t => br (a t γ (i + 1) x) (a t γ (i + 2) x)) atTop
        (𝓝 (br (b γ (i + 1) x) (b γ (i + 2) x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((br.continuous.tendsto _).comp (hlim γ (i + 1) x hx)).prodMk_nhds (hlim γ (i + 2) x hx))
    have h1 : Tendsto (fun t => Gauge.CylinderDecay.curv (a t γ) i x) atTop
        (𝓝 (Gauge.CylinderDecay.curv (b γ) i x)) :=
      ((hpd γ (i + 2) (i + 1) x hx).sub (hpd γ (i + 1) (i + 2) x hx)).add hbr
    have h2 : Tendsto (fun t => Gauge.CylinderDecay.curv (a t γ) i x) atTop (𝓝 0) := by
      refine Tendsto.congr' (f₁ := fun t => -weight (Y.N γ) (velocity a t γ) i x) ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [ha.eqn t ht γ i x hx, neg_neg]
      · simpa [weight] using
          (tendsto_finsetSum Finset.univ fun j _ => (hv j).const_smul (Y.N γ x i j)).neg
    exact tendsto_nhds_unique h1 h2

end Model.IsFlow

end Gauge.CylinderDecay

end
