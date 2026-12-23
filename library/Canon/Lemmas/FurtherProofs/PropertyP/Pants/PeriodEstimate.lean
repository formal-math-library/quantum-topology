/-
The periods of a one-form round the loops of a family are bounded by its exterior derivative.
-/
import Canon.Lemmas.Analysis.ShortArc
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Sweep
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Periods of twisted one-forms

A loop is moved through a framed manifold, so that it sweeps out a square whose sides in the
direction of the motion agree.  The period of a one-form changes by at most the integral of its
exterior derivative over the square.  If a loop can be moved to two of its translates under a twist,
by elements whose values do not commute, then the period of a twisted form with imaginary values is
bounded by these integrals; and for a family of loops whose points are coordinates of the manifold
at all times, its mean square is bounded by that of the exterior derivative.

## Main definitions

* `FurtherProofs.PropertyP.period he A γ`: the integral of the form `A` along the path `γ`.
* `FurtherProofs.PropertyP.IsLoopMotion I q Q O L K`: loops which are moved to two translates.

## Main results

* `FurtherProofs.PropertyP.exists_enorm_period_sub_sq_le`: the change of the periods.
* `FurtherProofs.PropertyP.IsLoopMotion.exists_sq_period_le`: the mean square of the periods.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Stokes' theorem** for a square, for a form with the components `a` and `b`. -/
theorem integral_square_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ × ℝ → V}
    (ha : ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ContDiffAt ℝ 1 b x)
    (hab : ∀ r ∈ Ioo (0 : ℝ) 1, b (1, r) = b (0, r)) :
    (∫ s in (0 : ℝ)..1, a (s, 0)) - ∫ s in (0 : ℝ)..1, a (s, 1) =
      ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
        (fderiv ℝ b (s, r) (1, 0) - fderiv ℝ a (s, r) (0, 1)) := by
  have h0 : uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1 = Icc (0 : ℝ × ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, Icc_prod_eq]
    rfl
  have h1 : Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1) \ ∅ ⊆
      Icc (0 : ℝ × ℝ) 1 := by
    rw [sdiff_empty, ← h0, uIcc]
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hd : ∀ {f : ℝ × ℝ → V}, (∀ x ∈ Icc (0 : ℝ × ℝ) 1, ContDiffAt ℝ 1 f x) → ∀ v,
      ContinuousOn (fun x => fderiv ℝ f x v) (Icc 0 1) := fun hf v x hx =>
    (((hf x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have h := integral2_divergence_prod_of_hasFDerivAt_off_countable b (-a) (fderiv ℝ b)
    (-fderiv ℝ a) 0 0 1 1 ∅ countable_empty
    (h0 ▸ fun x hx => (hb x hx).continuousAt.continuousWithinAt)
    (h0 ▸ fun x hx => (ha x hx).continuousAt.continuousWithinAt.neg)
    (fun x hx => ((hb x (h1 hx)).differentiableAt (by simp)).hasFDerivAt)
    (fun x hx => ((ha x (h1 hx)).differentiableAt (by simp)).hasFDerivAt.neg) (by
      rw [h0]
      exact ((hd hb _).add (hd ha (0, 1)).neg).integrableOn_compact isCompact_Icc)
  simp only [Pi.neg_apply, neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  rw [h, intervalIntegral.integral_congr_Ioo_of_le zero_le_one hab]
  abel

/-- The square of an integral over a square. -/
theorem enorm_integral_square_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : ℝ × ℝ → V} (hD : ContinuousOn D (Icc 0 1)) :
    ‖∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, D (s, r)‖ₑ ^ 2 ≤
      ∫⁻ x in Icc (0 : ℝ × ℝ) 1, ‖D x‖ₑ ^ 2 := by
  have h0 : Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := Icc_prod_eq _ _
  have hm : AEMeasurable (fun x => ‖D x‖ₑ) (volume.restrict (Icc (0 : ℝ × ℝ) 1)) :=
    hD.enorm.aemeasurable measurableSet_Icc
  have hle : ∀ g : ℝ → V, ‖∫ s in (0 : ℝ)..1, g s‖ₑ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖g s‖ₑ := fun g => by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set Ioc_subset_Icc_self)
  have h1 : ‖∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, D (s, r)‖ₑ ≤
      ∫⁻ x in Icc (0 : ℝ × ℝ) 1, ‖D x‖ₑ := by
    rw [h0, Measure.volume_eq_prod, ← Measure.prod_restrict] at hm ⊢
    rw [lintegral_prod _ hm]
    exact (hle _).trans (lintegral_mono fun s => hle _)
  refine (pow_le_pow_left' h1 2).trans ((Analysis.ShortArc.sq_lintegral_le _ hm).trans_eq ?_)
  rw [Measure.restrict_apply_univ, h0, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The square of a sum with bounded coefficients. -/
theorem enorm_sum_smul_sq_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ι → ι → ℝ} {B : ℝ} (hc : ∀ i j, |c i j| ≤ B) (y : ι → ι → V) :
    ‖∑ i, ∑ j, c i j • y i j‖ₑ ^ 2 ≤
      ((Fintype.card ι * Fintype.card ι : ℝ) * B ^ 2).toNNReal * ∑ i, ∑ j, ‖y i j‖ₑ ^ 2 := by
  have h1 : ‖∑ i, ∑ j, c i j • y i j‖ ≤ ∑ x : ι × ι, B * ‖y x.1 x.2‖ := by
    rw [Fintype.sum_prod_type]
    refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc i j) (norm_nonneg _)
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum_le_card_mul_sum_sq
  simp only [mul_pow, ← Finset.mul_sum, Finset.card_univ, Fintype.card_prod,
    Fintype.sum_prod_type, ← mul_assoc] at h2
  push_cast at h2
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
    fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _]
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The integral of the one-form with the components `A` along the path `γ`. -/
def period (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) (γ : ℝ → M) : ℍ[ℝ] :=
  ∫ s in (0 : ℝ)..1, formPullback he γ A s 1

section Square

variable {he : IsLocalFrameOn I E ∞ e univ} {p : P → M} {O : Set P} {A : ι → M → ℍ[ℝ]}

/-- The components of the images of vectors are bounded on compact sets. -/
theorem exists_abs_coeff_mfderiv_le [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
    (hO : IsOpen O) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p O) {K : Set P} (hK : IsCompact K)
    (hKO : K ⊆ O) : ∃ B : ℝ, ∀ x ∈ K, ∀ (i : ι) (v : P),
      |he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v)| ≤ B * ‖v‖ := by
  classical
  choose B hB using fun i => hK.exists_bound_of_continuousOn
    (f := formPullback he p fun j _ => if j = i then 1 else 0)
    ((contDiffOn_formPullback hO hp fun j => contMDiff_const).continuousOn.mono hKO)
  refine ⟨∑ i, |B i|, fun x hx i v => ?_⟩
  have h1 : ‖formPullback he p (fun j _ => if j = i then (1 : ℍ[ℝ]) else 0) x v‖ =
      |he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v)| := by
    rw [formPullback_apply]
    simp [norm_smul]
  rw [← h1]
  refine (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  exact (hB i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

/-- The exterior derivative of the pull-back of a form. -/
theorem fderiv_formPullback_sub [BoundarylessManifold I M] (hO : IsOpen O)
    (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p O) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {x : P}
    (hx : x ∈ O) (v w : P) :
    fderiv ℝ (formPullback he p A) x v w - fderiv ℝ (formPullback he p A) x w v =
      ∑ i, ∑ j, (he.coeff i (p x) (mfderiv 𝓘(ℝ, P) I p x v) *
        he.coeff j (p x) (mfderiv 𝓘(ℝ, P) I p x w)) • extDeriv he A i j (p x) := by
  have h := curvature_formPullback (he := he) hO hp hA hx v w
  simp only [formCurvature, curvature, smul_add, Finset.sum_add_distrib, formPullback_apply] at h
  refine add_right_cancel (h.trans (congrArg _ ?_))
  simp only [Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]
  refine congrArg _ (Eq.trans ?_ Finset.sum_comm)
  simp only [mul_comm]

/-- The exterior derivative of a smooth form is continuous. -/
theorem continuous_extDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j : ι) : Continuous (extDeriv he A i j) := by
  have h := fun k l => (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k))
    (hA l)).continuous
  exact ((h i j).sub (h j i)).sub (continuous_finsetSum _ fun k _ =>
    (contMDiff_structureFunction he i j k).continuous.smul (hA k).continuous)

/-- The pull-back along a path. -/
theorem formPullback_path {φ : ℝ → P} {v : P} {s : ℝ} (hφ : HasDerivAt φ v s)
    (hp : MDifferentiableAt 𝓘(ℝ, P) I p (φ s)) :
    formPullback he (fun s => p (φ s)) A s 1 = formPullback he p A (φ s) v := by
  have h := DFunLike.congr_fun (formPullback_comp (he := he) (A := A) hp hφ.differentiableAt)
    (1 : ℝ)
  rw [ContinuousLinearMap.comp_apply, hφ.hasFDerivAt.fderiv] at h
  exact h.trans (by simp)

end Square

section Family

variable [BoundarylessManifold I M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {Q : (ℝ × ℝ) × Λ → M} {O : Set ((ℝ × ℝ) × Λ)} {L : Set Λ}

/-- **The change of a period** is bounded by the exterior derivative on the square. -/
theorem exists_enorm_period_sub_sq_le (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O)
    (hQ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Λ) I ∞ Q O) (hL : IsCompact L) (hLO : Icc 0 1 ×ˢ L ⊆ O)
    (hc : ∀ l ∈ L, ∀ r ∈ Ioo (0 : ℝ) 1, Q ((1, r), l) = Q ((0, r), l)) :
    ∃ C : ℝ≥0, ∀ A : ι → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) → ∀ l ∈ L,
      ‖period he A (fun s => Q ((s, 0), l)) - period he A fun s => Q ((s, 1), l)‖ₑ ^ 2 ≤
        C * ∫⁻ x in Icc (0 : ℝ × ℝ) 1, ∑ i, ∑ j, ‖extDeriv he A i j (Q (x, l))‖ₑ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_abs_coeff_mfderiv_le he hO hQ (isCompact_Icc.prod hL) hLO
  refine ⟨((Fintype.card ι * Fintype.card ι : ℝ) * (B * B) ^ 2).toNNReal, fun A hA l hl => ?_⟩
  set α := formPullback he Q A with hα
  have hl' : ∀ {x}, x ∈ Icc (0 : ℝ × ℝ) 1 → (x, l) ∈ O := fun hx => hLO ⟨hx, hl⟩
  have hαd : ∀ {x}, x ∈ Icc (0 : ℝ × ℝ) 1 → ContDiffAt ℝ ∞ α (x, l) := fun hx =>
    (contDiffOn_formPullback hO hQ hA).contDiffAt (hO.mem_nhds (hl' hx))
  have hi : ∀ x : ℝ × ℝ, HasFDerivAt (fun x => (x, l)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Λ) x :=
    fun x => hasFDerivAt_prodMk_left x l
  have hv : ∀ (v : ℝ × ℝ), ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
      ContDiffAt ℝ 1 (fun x => α (x, l) (v, 0)) x := fun v x hx =>
    (((hαd hx).comp x (f := fun x => (x, l)) (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
      contDiffAt_const).of_le (by simp)
  have hf : ∀ (v w : ℝ × ℝ), ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
      fderiv ℝ (fun x => α (x, l) (v, 0)) x w = fderiv ℝ α (x, l) (w, 0) (v, 0) :=
    fun v w x hx => by
      have h1 := ((((hαd hx).differentiableAt (by simp)).hasFDerivAt.comp x (hi x)).clm_apply
        (hasFDerivAt_const ((v, 0) : (ℝ × ℝ) × Λ) x)).fderiv
      exact (DFunLike.congr_fun h1 w).trans (by simp)
  have hQd : ∀ {x}, x ∈ Icc (0 : ℝ × ℝ) 1 → MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × Λ) I Q (x, l) :=
    fun hx => (hQ.contMDiffAt (hO.mem_nhds (hl' hx))).mdifferentiableAt (by simp)
  -- the sides of the square
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, period he A (fun s => Q ((s, r), l)) =
      ∫ s in (0 : ℝ)..1, α ((s, r), l) ((1, 0), 0) := fun r hr =>
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      exact formPullback_path (φ := fun s => ((s, r), l))
        (((hasDerivAt_id s).prodMk (hasDerivAt_const s r)).prodMk (hasDerivAt_const s l))
        (hQd ⟨⟨hs.1, hr.1⟩, hs.2, hr.2⟩)
  have h2 : ∀ r ∈ Ioo (0 : ℝ) 1, α ((1, r), l) ((0, 1), 0) = α ((0, r), l) ((0, 1), 0) :=
    fun r hr => by
      have h3 : ∀ s ∈ Icc (0 : ℝ) 1, formPullback he (fun r => Q ((s, r), l)) A r 1 =
          α ((s, r), l) ((0, 1), 0) := fun s hs => formPullback_path (φ := fun r => ((s, r), l))
        (((hasDerivAt_const r s).prodMk (hasDerivAt_id r)).prodMk (hasDerivAt_const r l))
        (hQd ⟨⟨hs.1, hr.1.le⟩, hs.2, hr.2.le⟩)
      rw [← h3 1 ⟨zero_le_one, le_rfl⟩, ← h3 0 ⟨le_rfl, zero_le_one⟩, formPullback_congr]
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr' using hc l hl r' hr'
  rw [h1 0 ⟨le_rfl, zero_le_one⟩, h1 1 ⟨zero_le_one, le_rfl⟩,
    integral_square_eq (hv (1, 0)) (hv (0, 1)) h2]
  have hcont : ∀ v w : ℝ × ℝ,
      ContinuousOn (fun x => fderiv ℝ (fun x => α (x, l) (v, 0)) x w) (Icc 0 1) := fun v w x hx =>
    (((hv v x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  refine (enorm_integral_square_le ((hcont (0, 1) (1, 0)).sub (hcont (1, 0) (0, 1)))).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
  rw [Pi.sub_apply, hf _ _ x hx, hf _ _ x hx, fderiv_formPullback_sub hO hQ hA (hl' hx)]
  refine enorm_sum_smul_sq_le (fun i j => ?_) _
  have h3 := hB (x, l) ⟨hx, hl⟩ i ((1, 0), 0)
  have h4 := hB (x, l) ⟨hx, hl⟩ j ((0, 1), 0)
  simp only [Prod.norm_def, norm_one, norm_zero, zero_le_one, sup_of_le_left, sup_of_le_right,
    mul_one] at h3 h4
  rw [abs_mul]
  exact mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)

variable [FiniteDimensional ℝ Λ] [MeasurableSpace Λ] [BorelSpace Λ] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Integrals over the squares** of a family are bounded by integrals over the manifold. -/
theorem exists_lintegral_square_le (μ : Measure Λ) [μ.IsAddHaarMeasure]
    (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O)
    (hQ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Λ) I ∞ Q O) (hL : IsCompact L) (hLO : Icc 0 1 ×ˢ L ⊆ O)
    (hd : ∀ p ∈ Icc 0 1 ×ˢ L, Function.Bijective fun v : Λ =>
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × Λ) I Q p (0, v)) :
    ∃ C : ℝ≥0, ∀ f : M → ℝ≥0∞, Measurable f →
      AEMeasurable (fun l => ∫⁻ x in Icc (0 : ℝ × ℝ) 1, f (Q (x, l))) (μ.restrict L) ∧
        ∫⁻ l in L, (∫⁻ x in Icc (0 : ℝ × ℝ) 1, f (Q (x, l))) ∂μ ≤ C * ∫⁻ x, f x ∂frameVolume e := by
  obtain ⟨C, hC⟩ := exists_setLIntegral_comp_le μ he (isCompact_Icc.prod hL)
    (fun p hp => (hQ.contMDiffAt (hO.mem_nhds (hLO hp))).of_le (by simp)) hd
  refine ⟨C, fun f hf => ?_⟩
  have hm : AEMeasurable (fun p => f (Q p))
      ((volume.restrict (Icc (0 : ℝ × ℝ) 1)).prod (μ.restrict L)) := by
    rw [Measure.prod_restrict]
    exact hf.comp_aemeasurable ((hQ.continuousOn.mono hLO).aemeasurable
      (measurableSet_Icc.prod hL.measurableSet))
  refine ⟨hm.lintegral_prod_left', ?_⟩
  rw [← lintegral_lintegral_swap hm]
  refine (setLIntegral_mono' measurableSet_Icc fun x hx => (lintegral_mono_set
    (t := {l | (x, l) ∈ Icc (0 : ℝ × ℝ) 1 ×ˢ L}) fun l hl => ⟨hx, hl⟩).trans
      (hC x f hf)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Icc_prod_eq, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

end Family

section Twist

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A : ι → M → ℍ[ℝ]} {γ γ' : ℝ → M}

/-- Periods along paths which agree in the interior. -/
theorem period_congr (h : EqOn γ γ' (Ioo 0 1)) : period he A γ = period he A γ' :=
  intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun s hs => by
    rw [formPullback_congr]
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using h hr

theorem re_period (hA : ∀ i x, (A i x).re = 0) : (period he A γ).re = 0 := by
  by_cases h : IntervalIntegrable (fun s => formPullback he γ A s 1) volume 0 1
  · have h1 := imaginaryPart.intervalIntegral_comp_comm h
    have h2 : ∀ s, imaginaryPart (formPullback he γ A s 1) = formPullback he γ A s 1 := fun s => by
      ext <;> simp [imaginaryPart_apply, re_formPullback hA]
    simp only [h2] at h1
    rw [period, h1, imaginaryPart_apply, Quaternion.re_im]
  · rw [period, intervalIntegral.integral_undef h, Quaternion.re_zero]

/-- The period of a twisted form along a translate. -/
theorem period_smul (ht : IsTwist e q) (hA : IsConnection I q A) (g : G)
    (hγ : ∀ s ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) :
    period he A (fun s => g • γ s) = q g * period he A γ * (q g)⁻¹ := by
  have h0 := ht.ne_zero g
  set L : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹)
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g)⁻¹ (q g)) (fun x => by simp [mul_assoc, h0])
    fun x => by simp [mul_assoc, h0]
  have h1 : period he A (fun s => g • γ s) = ∫ s in (0 : ℝ)..1, L (formPullback he γ A s 1) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun s hs =>
      formPullback_smul ht hA (hγ s hs) g (1 : ℝ)
  rw [h1, period, intervalIntegral.integral_of_le zero_le_one, L.integral_comp_comm,
    ← intervalIntegral.integral_of_le zero_le_one]
  rfl

variable [BoundarylessManifold I M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [MeasurableSpace Λ] [BorelSpace Λ] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

variable (I q) in
/-- The loops `s ↦ Q 0 ((s, 0), l)` for the points `l` of `L` are moved through the part `K` of the
manifold, first together by `Q 0`, and then by `Q 1` and `Q 2` to two translates, by elements whose
values do not commute.  At all times of the motions the points `l` are coordinates of the
manifold. -/
structure IsLoopMotion (Q : Fin 3 → (ℝ × ℝ) × Λ → M) (O : Set ((ℝ × ℝ) × Λ)) (L : Set Λ)
    (K : Set M) : Prop where
  isOpen : IsOpen O
  contMDiffOn (j : Fin 3) : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Λ) I ∞ (Q j) O
  isCompact : IsCompact L
  subset : Icc 0 1 ×ˢ L ⊆ O
  mapsTo (j : Fin 3) : MapsTo (Q j) (Icc 0 1 ×ˢ L) K
  bijective (j : Fin 3) (p : (ℝ × ℝ) × Λ) : p ∈ Icc 0 1 ×ˢ L →
    Function.Bijective fun v : Λ => mfderiv 𝓘(ℝ, (ℝ × ℝ) × Λ) I (Q j) p (0, v)
  closed (j : Fin 3) (l : Λ) (r : ℝ) : l ∈ L → r ∈ Ioo 0 1 → Q j ((1, r), l) = Q j ((0, r), l)
  start (j : Fin 3) (l : Λ) (s : ℝ) : j ≠ 0 → l ∈ L → s ∈ Ioo 0 1 →
    Q j ((s, 0), l) = Q 0 ((s, 1), l)
  exists_end : ∃ g : Fin 3 → G, q (g 1) * q (g 2) = -(q (g 2) * q (g 1)) ∧
    ∀ j l s, j ≠ 0 → l ∈ L → s ∈ Ioo 0 1 → Q j ((s, 1), l) = g j • Q 0 ((s, 1), l)

/-- **The mean square of the periods** of a twisted one-form round loops which can be moved to two
translates. -/
theorem IsLoopMotion.exists_sq_period_le {Q : Fin 3 → (ℝ × ℝ) × Λ → M} {O : Set ((ℝ × ℝ) × Λ)}
    {L : Set Λ} {K : Set M} (h : IsLoopMotion I q Q O L K) (μ : Measure Λ) [μ.IsAddHaarMeasure]
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hK : MeasurableSet K) :
    ∃ C : ℝ≥0, ∀ A : ι → M → ℍ[ℝ], IsConnection I q A → ∃ f : Λ → ℝ≥0∞,
      AEMeasurable f (μ.restrict L) ∧
        (∀ l ∈ L, ‖period he A fun s => Q 0 ((s, 0), l)‖ₑ ^ 2 ≤ f l) ∧
          ∫⁻ l in L, f l ∂μ ≤
            C * ∫⁻ x in K, ∑ i, ∑ j, ‖extDeriv he A i j x‖ₑ ^ 2 ∂frameVolume e := by
  obtain ⟨g, hg, hQg⟩ := h.exists_end
  have hq := ht.norm_eq_one
  choose B hB using fun j => exists_enorm_period_sub_sq_le he h.isOpen (h.contMDiffOn j) h.isCompact
    h.subset fun l hl r => h.closed j l r hl
  choose C hC using fun j => exists_lintegral_square_le μ he h.isOpen (h.contMDiffOn j) h.isCompact
    h.subset (h.bijective j)
  refine ⟨∑ j, 3 * B j * C j, fun A hA => ?_⟩
  have hE : Measurable fun x => ∑ i, ∑ j, ‖extDeriv he A i j x‖ₑ ^ 2 :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (continuous_extDeriv he (fun i => (hA i).1) i j).enorm.measurable.pow_const 2
  set F : M → ℝ≥0∞ := K.indicator fun x => ∑ i, ∑ j, ‖extDeriv he A i j x‖ₑ ^ 2
  have hF : Measurable F := hE.indicator hK
  have h1 : ∀ l ∈ L, ‖period he A fun s => Q 0 ((s, 0), l)‖ₑ ^ 2 ≤
      ∑ j, 3 * B j * ∫⁻ x in Icc (0 : ℝ × ℝ) 1, F (Q j (x, l)) := fun l hl => by
    have h2 : ∀ j, ‖period he A (fun s => Q j ((s, 0), l)) -
        period he A fun s => Q j ((s, 1), l)‖ₑ ^ 2 ≤
          B j * ∫⁻ x in Icc (0 : ℝ × ℝ) 1, F (Q j (x, l)) := fun j => by
      refine (hB j A (fun i => (hA i).1) l hl).trans_eq (congrArg _ ?_)
      refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      exact (indicator_of_mem (h.mapsTo j (⟨hx, hl⟩ : (x, l) ∈ Icc (0 : ℝ × ℝ) 1 ×ˢ L)) fun x =>
        ∑ i, ∑ j, ‖extDeriv he A i j x‖ₑ ^ 2).symm
    have h3 : ∀ s ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => Q 0 ((s, 1), l)) s :=
      fun s hs => by
        have h4 := (h.contMDiffOn 0).contMDiffAt (h.isOpen.mem_nhds (h.subset (a := ((s, 1), l))
          ⟨⟨⟨hs.1.le, zero_le_one⟩, hs.2.le, le_rfl⟩, hl⟩))
        exact (h4.mdifferentiableAt (by simp)).comp s (f := fun s : ℝ => ((s, (1 : ℝ)), l))
          (((differentiableAt_id.prodMk (differentiableAt_const _)).prodMk
            (differentiableAt_const _)).mdifferentiableAt)
    have h4 : ∀ j, j ≠ 0 → period he A (fun s => Q j ((s, 0), l)) =
        period he A fun s => Q 0 ((s, 1), l) := fun j hj =>
      period_congr fun s hs => h.start j l s hj hl hs
    have h5 : ∀ j, j ≠ 0 → period he A (fun s => Q j ((s, 1), l)) =
        q (g j) * (period he A fun s => Q 0 ((s, 1), l)) * (q (g j))⁻¹ := fun j hj =>
      (period_congr fun s hs => hQg j l s hj hl hs).trans (period_smul ht hA (g j) h3)
    have h6 := h2 1
    have h7 := h2 2
    rw [h4 1 (by decide), h5 1 (by decide)] at h6
    rw [h4 2 (by decide), h5 2 (by decide)] at h7
    set X := period he A fun s => Q 0 ((s, 0), l)
    set Y := period he A fun s => Q 0 ((s, 1), l)
    have h8 : ∀ g, ‖Y * q g - q g * Y‖ = ‖Y - q g * Y * (q g)⁻¹‖ := fun g => by
      have h8 : Y * q g - q g * Y = (Y - q g * Y * (q g)⁻¹) * q g := by
        rw [sub_mul, mul_assoc _ (q g)⁻¹, inv_mul_cancel₀ (ht.ne_zero g), mul_one]
      rw [h8, norm_mul, hq, mul_one]
    have h9 := norm_le_of_norm_anticommutator_le (re_period fun i => (hA i).2.1 : Y.re = 0)
      (hq (g 1)) (hq (g 2)) (by simp [hg])
    rw [h8, h8] at h9
    set Z := fun j => Y - q (g j) * Y * (q (g j))⁻¹
    have h10 : ‖X‖ ^ 2 ≤ 3 * (‖X - Y‖ ^ 2 + ‖Z 1‖ ^ 2 + ‖Z 2‖ ^ 2) := by
      have h10 := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_norm_sub_add X Y).trans (add_le_add_right h9 _)) 2
      nlinarith [sq_nonneg (‖X - Y‖ - ‖Z 1‖), sq_nonneg (‖X - Y‖ - ‖Z 2‖),
        sq_nonneg (‖Z 1‖ - ‖Z 2‖)]
    simp only [mul_assoc, ← Finset.mul_sum, Fin.sum_univ_three]
    refine le_trans ?_ (mul_le_mul_right (add_le_add (add_le_add (h2 0) h6) h7) _)
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal h10).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]
  refine ⟨_, Finset.aemeasurable_fun_sum _ fun j _ => (hC j F hF).1.const_mul _, h1, ?_⟩
  rw [lintegral_finsetSum' _ fun j _ => (hC j F hF).1.const_mul _]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [lintegral_const_mul'' _ (hC j F hF).1, mul_assoc _ (C j : ℝ≥0∞), ← lintegral_indicator hK]
  exact mul_le_mul_right (hC j F hF).2 _

end Twist

end FurtherProofs.PropertyP
