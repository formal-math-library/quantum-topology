/-
The mean value inequality for harmonic two-forms twisted by a flat connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.PointBound

/-!
# Harmonic forms over a flat connection

Let `A` be a flat connection form on a ball of four-dimensional space and let `a` be a form whose
covariant derivative `d_A a` is anti-self-dual. Then the square of `d_A a` at the centre is bounded
by its mean over the ball. In the radial gauge `A` vanishes, and `d_A a` is the derivative of a form
with four real components; small multiples of each of them, with values in one imaginary line, are
anti-self-dual connections of small energy.

## Main definitions

* `FurtherProofs.InstantonKnot.covDerivForm A a`: the two-form `d_A a`;
* `FurtherProofs.InstantonKnot.covDerivSq A a`: its square.

## Main results

* `FurtherProofs.InstantonKnot.exists_covDerivSq_le`: the bound at the centre.
-/

open scoped ContDiff Quaternion Topology
open Set MeasureTheory Metric FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The bound for the derivative of a real form. -/
private theorem exists_real_le : ∃ C : ℝ, 0 < C ∧
    ∀ {β : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
      {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ}, 0 < R → ContDiffOn ℝ ∞ β (closedBall c R) →
      let e (x : EuclideanSpace ℝ (Fin 4)) : ℝ := ∑ i, ∑ j,
        (fderiv ℝ β x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ β x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) ^ 2
      (∀ x ∈ ball c R, ∀ i, selfDual (fun j l =>
        fderiv ℝ β x (EuclideanSpace.single j 1) (EuclideanSpace.single l 1) -
          fderiv ℝ β x (EuclideanSpace.single l 1) (EuclideanSpace.single j 1)) i = 0) →
      R ^ 4 * e c ≤ C * ∫ x in ball c R, e x := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_curvatureSq_le
  refine ⟨C, hC, fun {β c R} hR hβ => ?_⟩
  intro e hsd
  let q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hq : ‖q‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg q) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    norm_num [q]
  let Λ (s : ℝ) := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 4)) ℍ[ℝ]).flip (s • q)
  let A (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) := Λ s (β x)
  have hA (s : ℝ) : ContDiffOn ℝ ∞ (A s) (closedBall c R) := (Λ s).contDiff.comp_contDiffOn hβ
  have hF (s : ℝ) {x} (hx : x ∈ ball c R) (v w) : formCurvature (A s) x v w =
      (s * (fderiv ℝ β x v w - fderiv ℝ β x w v)) • q := by
    have h1 := ((Λ s).hasFDerivAt.comp x ((hβ.contDiffAt
      (closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (A s) x = _ := h1
    rw [formCurvature, h2]
    simp only [A, Λ, Ring.lie_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      smul_mul_smul_comm, smul_smul]
    match_scalars <;> ring
  have he (s : ℝ) {x} (hx : x ∈ ball c R) : curvatureSq (A s) x = s ^ 2 * e x := by
    simp only [curvatureSq, hF s hx, norm_smul, hq, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, e,
      Finset.mul_sum]
  have hi (s : ℝ) : ∫ x in ball c R, curvatureSq (A s) x = s ^ 2 * ∫ x in ball c R, e x := by
    rw [setIntegral_congr_fun measurableSet_ball fun x hx => he s hx, integral_const_mul]
  have h0 : 0 ≤ ∫ x in ball c R, e x :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  generalize hI : ∫ x in ball c R, e x = I at hi h0 ⊢
  have hs : 0 < √(ε / (1 + I)) := Real.sqrt_pos.2 (by positivity)
  have hs' : √(ε / (1 + I)) ^ 2 * I ≤ ε := by
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := h hR (hA √(ε / (1 + I))) (fun x _ v => ?_) (fun x hx => ?_) ((hi _).trans_le hs')
  · rw [hi, he _ (mem_ball_self hR)] at h1
    refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
    linarith
  · show (β x v • √(ε / (1 + I)) • q).re = 0
    rw [smul_smul, Quaternion.re_smul, smul_eq_mul, mul_zero]
  · have h2 (i) := hsd x hx i
    simp only [selfDual] at h2
    simp only [selfDualSq, selfDual, hF _ hx, ← add_smul, ← mul_add, h2, mul_zero, zero_smul,
      norm_zero, Finset.sum_const_zero, zero_pow two_ne_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {A a : E → E →L[ℝ] 𝔸} {x : E}

/-- The covariant derivative `d_A a` of the form `a` on two vectors. -/
def covDerivForm (A a : E → E →L[ℝ] 𝔸) (x v w : E) : 𝔸 :=
  fderiv ℝ a x v w - fderiv ℝ a x w v + ⁅A x v, a x w⁆ - ⁅A x w, a x v⁆

/-- **The curvature of a sum.** -/
theorem formCurvature_add_eq (hA : DifferentiableAt ℝ A x) (ha : DifferentiableAt ℝ a x) (v w : E) :
    formCurvature (A + a) x v w =
      formCurvature A x v w + covDerivForm A a x v w + ⁅a x v, a x w⁆ := by
  rw [formCurvature, fderiv_add hA ha, formCurvature, covDerivForm]
  simp only [Pi.add_apply, add_apply, Ring.lie_def]
  noncomm_ring

/-- In the radial gauge a flat connection is zero, and the covariant derivative of a form is its
derivative. -/
theorem exists_flat_gauge {A a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {R : ℝ} (hA : ContDiffOn ℝ ∞ A (ball 0 R)) (hre : ∀ x ∈ ball 0 R, ∀ v, (A x v).re = 0)
    (ha : ContDiffOn ℝ ∞ a (ball 0 R)) (hF : ∀ x ∈ ball 0 R, ∀ v w, formCurvature A x v w = 0) :
    ∃ (u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ])
      (b : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]),
      ContDiffOn ℝ ∞ b (ball 0 R) ∧ ∀ x ∈ ball 0 R, ‖u x‖ = 1 ∧ ∀ v w,
        fderiv ℝ b x v w - fderiv ℝ b x w v = (u x)⁻¹ * covDerivForm A a x v w * u x := by
  obtain ⟨u, hu, hu1, hua⟩ := exists_radialGauge hA hre
  have h0 (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R) (v) : gaugeForm u A x v = 0 :=
    norm_le_zero_iff.1 (hua x hx v 0 fun y hy => by rw [hF y hy, norm_zero])
  have hu0 (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R) : u x ≠ 0 :=
    norm_pos_iff.1 ((hu1 x hx).symm ▸ one_pos)
  have hu' (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R) : ContDiffAt ℝ ∞ u x :=
    hu.contDiffAt (isOpen_ball.mem_nhds hx)
  have hA' (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R) : ContDiffAt ℝ ∞ A x :=
    hA.contDiffAt (isOpen_ball.mem_nhds hx)
  have ha' (x) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) R) : ContDiffAt ℝ ∞ a x :=
    ha.contDiffAt (isOpen_ball.mem_nhds hx)
  refine ⟨u, gaugeForm u (A + a), fun x hx => (contDiffAt_gaugeForm (n := ∞) (hu' x hx) (hu0 x hx)
    ((hA' x hx).add (ha' x hx))).contDiffWithinAt, fun x hx => ⟨hu1 x hx, fun v w => ?_⟩⟩
  have h1 (v) : gaugeForm u (A + a) x v = (u x)⁻¹ * a x v * u x := by
    have h := h0 x hx v
    rw [gaugeForm_apply] at h ⊢
    rw [Pi.add_apply, add_apply, mul_add, add_mul, add_right_comm, h, zero_add]
  have h2 := formCurvature_gaugeForm (A := A + a) ((hu' x hx).of_le (WithTop.coe_le_coe.2 le_top))
    (hu0 x hx) (((hA' x hx).add (ha' x hx)).of_le (by simp)) v w
  rw [formCurvature_add_eq ((hA' x hx).differentiableAt (by simp))
    ((ha' x hx).differentiableAt (by simp)), hF x hx, zero_add, formCurvature, h1, h1] at h2
  have h3 : ⁅(u x)⁻¹ * a x v * u x, (u x)⁻¹ * a x w * u x⁆ = (u x)⁻¹ * ⁅a x v, a x w⁆ * u x := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ (hu0 x hx)]
  rw [h3, mul_add, add_mul] at h2
  exact add_right_cancel h2

/-- The square of the covariant derivative `d_A a`. -/
def covDerivSq (A a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, ∑ j, ‖covDerivForm A a x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2

/-- The covariant derivative is odd. -/
theorem covDerivForm_neg (A a : E → E →L[ℝ] 𝔸) (x v w : E) :
    covDerivForm A (-a) x v w = -covDerivForm A a x v w := by
  rw [covDerivForm, covDerivForm, fderiv_neg]
  simp only [Pi.neg_apply, neg_apply, Ring.lie_def]
  noncomm_ring

/-- The covariant derivative of a form which is smooth up to the boundary of a ball is square
integrable. -/
theorem integrableOn_covDerivSq
    {A a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ} (hR : 0 < R) (hA : ContDiffOn ℝ ∞ A (closedBall c R))
    (ha : ContDiffOn ℝ ∞ a (closedBall c R))
    (hF : ∀ x ∈ ball c R, ∀ v w, formCurvature A x v w = 0) :
    IntegrableOn (covDerivSq A a) (ball c R) := by
  have h1 := (integrableOn_curvatureSq (A := A + a) hR (hA.add ha)).add
    (integrableOn_curvatureSq (A := A + -a) hR (hA.add ha.neg))
  refine h1.mono' (ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_ball)
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
  · have hAx := hA.contDiffAt (closedBall_mem_nhds_of_mem hx)
    have hax := ha.contDiffAt (closedBall_mem_nhds_of_mem hx)
    have h2 : ContinuousAt (fderiv ℝ a) x := (hax.fderiv_right (m := 0) (by simp)).continuousAt
    have h3 := hAx.continuousAt
    have h4 := hax.continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    unfold covDerivSq covDerivForm
    simp only [Ring.lie_def]
    fun_prop
  · have hAx := (hA.contDiffAt (closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)
    have hax := (ha.contDiffAt (closedBall_mem_nhds_of_mem hx)).differentiableAt (by simp)
    rw [Real.norm_of_nonneg (show 0 ≤ covDerivSq A a x from
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [covDerivSq, curvatureSq, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [formCurvature_add_eq hAx hax, formCurvature_add_eq hAx hax.neg, hF x hx, zero_add, zero_add,
      covDerivForm_neg]
    generalize covDerivForm A a x _ _ = p
    simp only [Pi.neg_apply, neg_apply, Ring.lie_def, neg_mul_neg]
    generalize a x _ * a x _ - a x _ * a x _ = q
    have h1 := parallelogram_law_with_norm ℝ q p
    rw [show p + q = q + p by abel, show -p + q = q - p by abel]
    nlinarith [sq_nonneg ‖q‖, sq_nonneg ‖p‖]

/-- **The mean value inequality** for an anti-self-dual two-form `d_A a` over a flat connection. -/
theorem exists_covDerivSq_le : ∃ C : ℝ, 0 < C ∧
    ∀ {A a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {c : EuclideanSpace ℝ (Fin 4)} {R : ℝ}, 0 < R → ContDiffOn ℝ ∞ A (closedBall c R) →
      (∀ x ∈ closedBall c R, ∀ v, (A x v).re = 0) → ContDiffOn ℝ ∞ a (closedBall c R) →
      (∀ x ∈ ball c R, ∀ v w, formCurvature A x v w = 0) →
      (∀ x ∈ ball c R, ∀ i, selfDual (fun j l => covDerivForm A a x (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1)) i = 0) →
      R ^ 4 * covDerivSq A a c ≤ C * ∫ x in ball c R, covDerivSq A a x := by
  obtain ⟨C, hC, h⟩ := exists_real_le
  refine ⟨16 * C, by positivity, fun {A a c R} hR hA hre ha hF hsd => ?_⟩
  have hmem {y : EuclideanSpace ℝ (Fin 4)} {r : ℝ} (hy : y ∈ ball 0 r) : c + y ∈ ball c r := by
    rwa [mem_ball_iff_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
  have hs {β : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      (hβ : ContDiffOn ℝ ∞ β (closedBall c R)) : ContDiffOn ℝ ∞ (fun y => β (c + y)) (ball 0 R) :=
    hβ.comp (by fun_prop) fun y hy => ball_subset_closedBall (hmem hy)
  obtain ⟨u, b, hb, hub⟩ := exists_flat_gauge (hs hA)
    (fun y hy => hre _ (ball_subset_closedBall (hmem hy))) (hs ha) fun y hy v w => by
      have h1 := hF _ (hmem hy) v w
      rwa [formCurvature, ← fderiv_comp_add_left] at h1
  have hcov (y v w) : covDerivForm (fun y => A (c + y)) (fun y => a (c + y)) y v w =
      covDerivForm A a (c + y) v w := by
    rw [covDerivForm, fderiv_comp_add_left]
    rfl
  simp only [hcov] at hub
  let o := stdOrthonormalBasis ℝ ℍ[ℝ]
  let L (k) := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 4)) ℍ[ℝ] ℝ (innerSL ℝ (o k))
  let β (k) (y : EuclideanSpace ℝ (Fin 4)) := L k (b y)
  have hb' {y} (hy : y ∈ ball 0 R) : ContDiffAt ℝ ∞ b y := hb.contDiffAt (isOpen_ball.mem_nhds hy)
  have hβ (k) {y} (hy : y ∈ ball 0 R) (v w) : fderiv ℝ (β k) y v w - fderiv ℝ (β k) y w v =
      inner ℝ (o k) ((u y)⁻¹ * covDerivForm A a (c + y) v w * u y) := by
    have h1 := ((L k).hasFDerivAt.comp y ((hb' hy).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (β k) y = _ := h1
    rw [← (hub y hy).2, h2, inner_sub_right]
    rfl
  have hsum {y} (hy : y ∈ ball 0 R) : ∑ k, ∑ i, ∑ j,
      (fderiv ℝ (β k) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (β k) y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) ^ 2 =
      covDerivSq A a (c + y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hβ _ hy]
    have h1 := o.sum_sq_norm_inner_right ((u y)⁻¹ * covDerivForm A a (c + y)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * u y)
    simpa only [Real.norm_eq_abs, sq_abs, norm_mul, norm_inv, (hub y hy).1, inv_one, one_mul,
      mul_one] using h1
  have h2 : ball (0 : EuclideanSpace ℝ (Fin 4)) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have key (k) := h (β := β k) (c := 0) (R := R / 2) (by positivity)
    ((L k).contDiff.comp_contDiffOn (hb.mono (closedBall_subset_ball (by linarith))))
    fun y hy i => by
      simp only [hβ k (h2 hy)]
      rw [selfDual, ← inner_add_right, ← add_mul, ← mul_add]
      have h3 := hsd _ (hmem (h2 hy)) i
      rw [selfDual] at h3
      rw [h3, mul_zero, zero_mul, inner_zero_right]
  have key' := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [← Finset.mul_sum, hsum (mem_ball_self hR), ← Finset.mul_sum, ← integral_finsetSum] at key'
  · rw [add_zero] at key'
    have h3 : ∫ y in ball 0 (R / 2), covDerivSq A a (c + y) =
        ∫ x in ball c (R / 2), covDerivSq A a x := by
      have h3 := (measurePreserving_add_left volume c).setIntegral_preimage_emb
        (measurableEmbedding_addLeft c) (covDerivSq A a) (ball c (R / 2))
      rwa [preimage_add_ball, sub_self] at h3
    have h4 : ∫ x in ball c (R / 2), covDerivSq A a x ≤ ∫ x in ball c R, covDerivSq A a x :=
      setIntegral_mono_set (integrableOn_covDerivSq hR hA ha hF) (.of_forall fun x =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (ball_subset_ball (by linarith)).eventuallyLE
    rw [setIntegral_congr_fun measurableSet_ball fun y hy => hsum (h2 hy), h3] at key'
    have := key'.trans (mul_le_mul_of_nonneg_left h4 hC.le)
    linarith
  · intro k _
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R / 2)) (fun y hy => ?_)
      |>.mono_set ball_subset_closedBall
    have h3 : ContinuousAt (fderiv ℝ (β k)) y := (((L k).contDiff.contDiffAt.comp y
      (hb' (closedBall_subset_ball (by linarith) hy))).fderiv_right (m := 0) (by simp)).continuousAt
    exact ContinuousAt.continuousWithinAt (by fun_prop)

end FurtherProofs.InstantonKnot

end
