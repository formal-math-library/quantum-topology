/-
Parallel functions of flat matrix forms which are only once continuously differentiable.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Gauge.RadialGauge.Transport

/-!
# Flat forms of class `C¹`

A form on a ball with values in a normed algebra, continuously differentiable and flat, annihilates
a function with the value one at the centre: the transport along the radii.  For forms of this class
the transport is no derivative with respect to a parameter, so the first order expansion is compared
with it by Grönwall's inequality.

## Main statements

* `FurtherTheory.EmptyLink.exists_parallel`: the function.
-/

open Metric Set Filter Topology
open scoped ContDiff
open Gauge.RadialGauge (smul_mem_ball)

noncomputable section

namespace FurtherTheory.EmptyLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The derivative of the first order expansion of the transport along a radius. -/
theorem hasDerivAt_sub_smul_mul {g p : ℝ → 𝔸} {a p' : 𝔸} {t : ℝ} (hg : HasDerivAt g (-a * g t) t)
    (hp : HasDerivAt p p' t) :
    HasDerivAt (fun s => g s - s • (p s * g s))
      (-(a * g t + p t * g t + t • (p' * g t - p t * (a * g t)))) t := by
  refine (hg.sub ((hasDerivAt_id t).smul (hp.mul hg))).congr_deriv ?_
  simp only [id_eq, neg_mul, mul_neg, one_smul, ← sub_eq_add_neg]
  abel

/-- The error of the first order expansion of the transport along a radius, for a flat form with
the value `b` and the derivative `D` at the point `t x` and the value `b'` at `t (x + v)`. -/
theorem transport_error {b b' : E →L[ℝ] 𝔸} {D : E →L[ℝ] E →L[ℝ] 𝔸} {x v : E} (g : 𝔸) (t : ℝ)
    (hflat : D v x - D x v + (b v * b x - b x * b v) = 0) :
    b' (x + v) * (g - t • (b v * g)) - (b x * g + b v * g + t • (D x v * g - b v * (b x * g))) =
      t • (D v v * g) + (b' - b - t • D v) (x + v) * g - t • ((b' (x + v) - b x) * (b v * g)) := by
  have h : t • ((D v x - D x v + (b v * b x - b x * b v)) * g) = 0 := by rw [hflat]; simp
  rw [← sub_eq_zero, ← h]
  simp only [map_add, sub_apply, smul_apply, mul_sub, sub_mul, add_mul, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

/-- The bound on the error. -/
theorem norm_transport_error_le {b b' : E →L[ℝ] 𝔸} {D : E →L[ℝ] E →L[ℝ] 𝔸} {x v : E} {g : 𝔸}
    {t : ℝ} (hflat : D v x - D x v + (b v * b x - b x * b v) = 0) (ht : t ∈ Icc (0 : ℝ) 1)
    {C ε : ℝ} (hC : 1 ≤ C) (hε : ε ≤ 1) (hb : ‖b‖ ≤ C) (hD : ‖D‖ ≤ C) (hg : ‖g‖ ≤ C)
    (hxv : ‖x + v‖ ≤ C) (hρ : ‖b' - b - t • D v‖ ≤ ε * ‖v‖) :
    ‖b' (x + v) * (g - t • (b v * g)) -
      (b x * g + b v * g + t • (D x v * g - b v * (b x * g)))‖ ≤
        ‖v‖ * (ε * C ^ 2 + 4 * C ^ 4 * ‖v‖) := by
  have hv := norm_nonneg v
  have ht1 : ∀ q : 𝔸, ‖t • q‖ ≤ ‖q‖ := fun q => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h1 : ‖D v v‖ ≤ C * ‖v‖ * ‖v‖ := ((D v).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD hv)) hv)
  have h2 : ‖(b' - b - t • D v) (x + v)‖ ≤ ε * ‖v‖ * C :=
    ((b' - b - t • D v).le_opNorm _).trans (mul_le_mul hρ hxv (norm_nonneg _)
      ((norm_nonneg _).trans hρ))
  have hbv : ‖b v‖ ≤ C * ‖v‖ := (b.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb hv)
  have h3 : ‖b' (x + v) - b x‖ ≤ 3 * C ^ 2 * ‖v‖ := by
    have he : b' (x + v) - b x = (b' - b - t • D v) (x + v) + t • D v (x + v) + b v := by
      simp only [map_add, sub_apply, smul_apply, smul_add]
      abel
    have h4 : ‖t • D v (x + v)‖ ≤ C * ‖v‖ * C := (ht1 _).trans (((D v).le_opNorm _).trans
      (mul_le_mul ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD hv)) hxv (norm_nonneg _)
        (by positivity)))
    rw [he]
    refine (norm_add₃_le).trans ?_
    nlinarith [mul_nonneg hv (sub_nonneg.2 hC), mul_nonneg hv (sub_nonneg.2 hε),
      mul_nonneg (mul_nonneg hv (sub_nonneg.2 hC)) (sub_nonneg.2 hC),
      mul_nonneg (mul_nonneg hv (sub_nonneg.2 hε)) (by linarith : 0 ≤ C)]
  rw [transport_error g t hflat]
  have e1 : ‖t • (D v v * g)‖ ≤ C * ‖v‖ * ‖v‖ * C :=
    (ht1 _).trans ((norm_mul_le _ _).trans (mul_le_mul h1 hg (norm_nonneg _) (by positivity)))
  have e2 : ‖(b' - b - t • D v) (x + v) * g‖ ≤ ε * ‖v‖ * C * C :=
    (norm_mul_le _ _).trans (mul_le_mul h2 hg (norm_nonneg _) ((norm_nonneg _).trans h2))
  have e3 : ‖t • ((b' (x + v) - b x) * (b v * g))‖ ≤ 3 * C ^ 2 * ‖v‖ * (C * ‖v‖ * C) :=
    (ht1 _).trans ((norm_mul_le _ _).trans (mul_le_mul h3 ((norm_mul_le _ _).trans
      (mul_le_mul hbv hg (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)))
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3).trans
    ?_)
  have hC2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hC2 (mul_nonneg hv hv)]

/-- Grönwall's inequality on the unit interval for a linear equation with an error. -/
theorem norm_le_of_hasDerivAt {f a e : ℝ → 𝔸} {M η : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (-a t * f t - e t) t) (h0 : f 0 = 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M) (he : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ ≤ η) :
    ‖f 1‖ ≤ η * Real.exp M := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := M) (ε := η)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [h0])
    (fun t ht => (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_neg _).trans_le (ha t (Ico_subset_Icc_self ht)))
        (norm_nonneg _))) (he t (Ico_subset_Icc_self ht)))) 1 (right_mem_Icc.2 zero_le_one)
  rw [sub_zero] at h
  exact h.trans (SmoothFlow.gronwallBound_zero_one_le ((norm_nonneg _).trans (ha 0 h01))
    ((norm_nonneg _).trans (he 0 h01)))

/-- The transports `g` and `g'` along the radii to `x` and `x + v`, compared to first order. -/
theorem norm_transport_sub_le {b b' : ℝ → E →L[ℝ] 𝔸} {D : ℝ → E →L[ℝ] E →L[ℝ] 𝔸} {x v : E}
    {g g' : ℝ → 𝔸} {C ε : ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (-b t x * g t) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (-b' t (x + v) * g' t) t) (h0 : g' 0 = g 0)
    (hbD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => b t v) (D t x v) t)
    (hflat : ∀ t ∈ Icc (0 : ℝ) 1, D t v x - D t x v + (b t v * b t x - b t x * b t v) = 0)
    (hC : 1 ≤ C) (hε : ε ≤ 1) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ ≤ C)
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, ‖b' t‖ ≤ C) (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ C)
    (hgC : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ C) (hxv : ‖x + v‖ ≤ C)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖b' t - b t - t • D t v‖ ≤ ε * ‖v‖) :
    ‖g' 1 - g 1 + b 1 v * g 1‖ ≤ ‖v‖ * (ε * C ^ 2 + 4 * C ^ 4 * ‖v‖) * Real.exp (C * C) := by
  have h := norm_le_of_hasDerivAt (f := fun t => g' t - (g t - t • (b t v * g t)))
    (a := fun t => b' t (x + v)) (M := C * C) (η := ‖v‖ * (ε * C ^ 2 + 4 * C ^ 4 * ‖v‖))
    (e := fun t => b' t (x + v) * (g t - t • (b t v * g t)) - (b t x * g t + b t v * g t +
      t • (D t x v * g t - b t v * (b t x * g t))))
    (fun t ht => ((hg' t ht).sub (hasDerivAt_sub_smul_mul (hg t ht) (hbD t ht))).congr_deriv ?_)
    (by simp [h0]) (fun t ht => ((b' t).le_opNorm _).trans (mul_le_mul (hb' t ht) hxv
      (norm_nonneg _) (by linarith))) fun t ht => norm_transport_error_le (hflat t ht) ht hC hε
        (hb t ht) (hD t ht) (hgC t ht) hxv (hρ t ht)
  · simpa [sub_sub_eq_add_sub, sub_add_eq_add_sub] using h
  · simp only [neg_mul, mul_sub]
    abel

/-- The derivative of a form along a radius. -/
theorem hasDerivAt_smul_apply {β : E → E →L[ℝ] 𝔸} {x : E} {t : ℝ}
    (h : DifferentiableAt ℝ β (t • x)) (v : E) :
    HasDerivAt (fun s : ℝ => β (s • x) v) (fderiv ℝ β (t • x) x v) t := by
  have h1 := h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
  have h2 := h1.clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero, one_smul] at h2
  exact h2

variable [FiniteDimensional ℝ E]

/-- A continuously differentiable function on a ball is uniformly differentiable on the smaller
balls. -/
theorem exists_forall_norm_sub_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {r R ε : ℝ} (hf : ContDiffOn ℝ 1 f (ball 0 r)) (hR : R < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ closedBall (0 : E) R, ∀ h, ‖h‖ ≤ δ →
      ‖f (y + h) - f y - fderiv ℝ f y h‖ ≤ ε * ‖h‖ := by
  set R' := (R + r) / 2
  have hRR : R < R' := by simp only [R']; linarith
  have hRr : R' < r := by simp only [R']; linarith
  have hsub : closedBall (0 : E) R' ⊆ ball 0 r := closedBall_subset_ball hRr
  have hc : ContinuousOn (fderiv ℝ f) (closedBall 0 R') :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) R').uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min (δ / 2) (R' - R), lt_min (by positivity) (by linarith), fun y hy k hk => ?_⟩
  have hk1 : ‖k‖ ≤ δ / 2 := hk.trans (min_le_left _ _)
  have hk2 : ‖k‖ ≤ R' - R := hk.trans (min_le_right _ _)
  have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
  have hseg : ∀ z ∈ closedBall y ‖k‖, z ∈ closedBall (0 : E) R' := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖z - y‖ ≤ ‖k‖ := mem_closedBall_iff_norm.1 hz
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R' := by linarith
  have h1 := (convex_closedBall y ‖k‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f)
    (f' := fderiv ℝ f) (φ := fderiv ℝ f y) (C := ε) (x := y) (y := y + k)
    (fun z hz => ((hf.differentiableOn one_ne_zero z (hsub (hseg z hz))).differentiableAt
      (isOpen_ball.mem_nhds (hsub (hseg z hz)))).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ?_) (mem_closedBall_self (norm_nonneg k)) (by simp)
  · simpa using h1
  · rw [← dist_eq_norm]
    refine (h z (hseg z hz) y (hseg y (mem_closedBall_self (norm_nonneg k))) ?_).le
    exact (mem_closedBall.1 hz).trans_lt (hk1.trans_lt (by linarith))

variable [CompleteSpace 𝔸]

/-- **Parallel functions.**  A continuously differentiable flat form on a ball has a function that
it annihilates, with the value `1` at the centre: the transport along the radii. -/
theorem exists_parallel {r : ℝ} {β : E → E →L[ℝ] 𝔸} (hβ : ContDiffOn ℝ 1 β (ball 0 r))
    (hflat : ∀ x ∈ ball (0 : E) r, ∀ v w, fderiv ℝ β x v w - fderiv ℝ β x w v +
      (β x v * β x w - β x w * β x v) = 0) :
    ∃ u : E → 𝔸, (0 < r → u 0 = 1) ∧ ∀ x ∈ ball (0 : E) r,
      HasFDerivAt u (-(((ContinuousLinearMap.mul ℝ 𝔸).flip (u x)).comp (β x))) x := by
  classical
  have hG : ∀ x ∈ ball (0 : E) r, ∃ G : ℝ → 𝔸, G 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (-(β (t • x) x) * G t) t := by
    intro x hx
    have hω : Continuous fun t : ℝ => -(β ((projIcc 0 1 zero_le_one t : ℝ) • x) x) :=
      ((hβ.continuousOn.comp_continuous
        (((continuous_subtype_val.comp continuous_projIcc)).smul continuous_const)
        fun t => smul_mem_ball hx (projIcc 0 1 zero_le_one t).2).clm_apply continuous_const).neg
    obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hω
    exact ⟨G, hG0, fun t ht => by simpa [projIcc_of_mem zero_le_one ht] using hG t⟩
  choose! G hG0 hGd using hG
  refine ⟨fun x => G x 1, fun hr => ?_, fun x hx => ?_⟩
  · have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (G 0) 0 (Icc 0 1) s := fun s hs => by
      simpa using (hGd 0 (mem_ball_self hr) s hs).hasDerivWithinAt (s := Icc 0 1)
    rw [← hG0 0 (mem_ball_self hr)]
    exact constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc (zero_lt_one' ℝ) s (Ico_subset_Icc_self hs)))
      1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨R, hxR, hRr⟩ := exists_between (mem_ball_zero_iff.1 hx)
  have hsub : closedBall (0 : E) R ⊆ ball 0 r := closedBall_subset_ball hRr
  have hcpt := isCompact_closedBall (0 : E) R
  obtain ⟨C₁, hC₁⟩ := hcpt.exists_bound_of_continuousOn (hβ.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := hcpt.exists_bound_of_continuousOn
    ((hβ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub)
  obtain ⟨C₃, hC₃⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := G x) fun t ht => (hGd x hx t ht).continuousAt.continuousWithinAt
  obtain ⟨C, hC1, hCβ, hCD, hCG, hCR⟩ : ∃ C : ℝ, 1 ≤ C ∧ (∀ y ∈ closedBall (0 : E) R, ‖β y‖ ≤ C) ∧
      (∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ β y‖ ≤ C) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖G x t‖ ≤ C) ∧
      R ≤ C :=
    ⟨max 1 (max C₁ (max C₂ (max C₃ R))), le_max_left _ _,
      fun y hy => (hC₁ y hy).trans (by simp), fun y hy => (hC₂ y hy).trans (by simp),
      fun t ht => (hC₃ t ht).trans (by simp), by simp⟩
  have hC0 : 0 < C := by linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set A := Real.exp (C * C)
  have hA : 0 < A := Real.exp_pos _
  set ε := min 1 (c / (2 * C ^ 2 * A)) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * C ^ 2 ≤ c / (2 * A) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  obtain ⟨δ, hδ, hρ⟩ := exists_forall_norm_sub_fderiv_le hβ hRr hε
  have hpos : 0 < min δ (min (R - ‖x‖) (c / (8 * C ^ 4 * A))) :=
    lt_min hδ (lt_min (by linarith) (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hpos] with v hv
  have hv' := (mem_ball_zero_iff.1 hv).le
  have hvδ : ‖v‖ ≤ δ := hv'.trans (min_le_left _ _)
  have hvR : ‖x‖ + ‖v‖ ≤ R := by
    have := hv'.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hvc : 4 * C ^ 4 * ‖v‖ ≤ c / (2 * A) :=
    (mul_le_mul_of_nonneg_left (hv'.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by positivity)).trans_eq (by field_simp; ring)
  have hxvR : x + v ∈ closedBall (0 : E) R :=
    mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans hvR)
  have hxv : x + v ∈ ball (0 : E) r := hsub hxvR
  have hmem : ∀ {y : E} {t : ℝ}, y ∈ closedBall (0 : E) R → t ∈ Icc (0 : ℝ) 1 →
      t • y ∈ closedBall (0 : E) R := fun {y t} hy ht => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_closedBall_zero_iff.1 hy)
  have hxR' : x ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.2 hxR.le
  have h := norm_transport_sub_le (b := fun t => β (t • x)) (b' := fun t => β (t • (x + v)))
    (D := fun t => fderiv ℝ β (t • x)) (hGd x hx) (hGd _ hxv) ((hG0 _ hxv).trans (hG0 x hx).symm)
    (fun t ht => ?_) (fun t ht => hflat _ (smul_mem_ball hx ht) v x) hC1 hε1
    (fun t ht => hCβ _ (hmem hxR' ht)) (fun t ht => hCβ _ (hmem hxvR ht))
    (fun t ht => hCD _ (hmem hxR' ht)) hCG ((mem_closedBall_zero_iff.1 hxvR).trans hCR)
    fun t ht => ?_
  · calc ‖G (x + v) 1 - G x 1 - -(((ContinuousLinearMap.mul ℝ 𝔸).flip (G x 1)).comp (β x)) v‖
        = ‖G (x + v) 1 - G x 1 + β ((1 : ℝ) • x) v * G x 1‖ := by simp
      _ ≤ ‖v‖ * (ε * C ^ 2 + 4 * C ^ 4 * ‖v‖) * A := h
      _ ≤ ‖v‖ * (c / (2 * A) + c / (2 * A)) * A := by gcongr
      _ = c * ‖v‖ := by field_simp; ring
  · exact hasDerivAt_smul_apply ((hβ.differentiableOn one_ne_zero _
      (smul_mem_ball hx ht)).differentiableAt (isOpen_ball.mem_nhds (smul_mem_ball hx ht))) v
  · have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have h := hρ _ (hmem hxR' ht) _ (htv.trans hvδ)
    rw [map_smul, ← smul_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left htv hε.le)

end FurtherTheory.EmptyLink
