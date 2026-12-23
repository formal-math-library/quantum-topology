/-
The change of the Chern-Simons-Dirac functional is bounded by its gradient at the two ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy

/-!
# The trapezoid rule for the functional

Along a segment the gradient of the Chern-Simons-Dirac functional is a quadratic polynomial.  So the
difference of two values is the mean of the derivatives at the ends along the segment, less a term
cubic in the segment, and the fourth power of the spinors is bounded by the gradient at the ends.

## Main results

* `FurtherProofs.MonopoleKnot.chernSimonsDirac_sub_eq`: the trapezoid rule.
* `FurtherProofs.MonopoleKnot.exists_abs_chernSimonsDirac_sub_le`: the bound by the gradients.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The part of the gradient which is quadratic in the variation `h = (b, η)`. -/
def quadraticPart (h : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (fun y k => cliffordCLM k (h.2 y) (h.2 y * imQ (direction he u y)),
    fun y => ∑ i, (h.1 y i / 2) • (imQ (Pi.single i 1) * (h.2 y * imQ (direction he u y))))

/-- The gradient along a segment is a quadratic polynomial. -/
theorem gradient_add_smul {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (s : ℝ) :
    gradient he u (fun _ => 0) (x + s • h) = gradient he u (fun _ => 0) x +
      s • (gradient he u (fun _ => 0) (x + h) - gradient he u (fun _ => 0) x -
        quadraticPart he u h) + s ^ 2 • quadraticPart he u h := by
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : Y → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g → ∀ (s : ℝ) i y,
      frameDeriv e i (fun y => f y + s • g y) y =
        frameDeriv e i f y + s • frameDeriv e i g y := fun {V} _ _ {f g} hf hg s i y =>
    (frameDeriv_fun_add e i (hf.mdifferentiableAt (by simp))
      ((hg.mdifferentiableAt (by simp)).const_smul s)).trans (congrArg (_ + ·)
        (frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ V)
          (hg.mdifferentiableAt (by simp))))
  have h1 : ∀ (s : ℝ) i y, frameDeriv e i (x.2 + s • h.2) y =
      frameDeriv e i x.2 y + s • frameDeriv e i h.2 y := hd hx.2 hh.2
  have h2 : ∀ (s : ℝ) i j y, frameDeriv e i (fun y => x.1 y j + s * h.1 y j) y =
      frameDeriv e i (fun y => x.1 y j) y + s * frameDeriv e i (fun y => h.1 y j) y :=
    fun s i j y => hd (contMDiff_pi_space.1 hx.1 j) (contMDiff_pi_space.1 hh.1 j) s i y
  have h3 := h1 1
  have h4 := h2 1
  simp only [one_smul, one_mul] at h3 h4
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [gradient, im_quadratic_eq_cliffordCLM, starCurvature, curvature, h2, h4,
      quadraticPart, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Prod.fst_zero, Pi.zero_apply, smul_eq_mul, add_mul, map_add,
      _root_.add_apply, smul_mul_assoc, map_smul, _root_.smul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [gradient, diracOperator, dirac, clifford, spinorDeriv, h1, h3, quadraticPart,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.snd_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, Prod.snd_zero, Pi.zero_apply, smul_eq_mul, add_mul, mul_add,
      mul_sub, smul_mul_assoc, mul_smul_comm, Fin.sum_univ_three]
    module

/-- The inequality of Cauchy and Schwarz for integrals. -/
theorem integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun x => abs_nonneg (f x)) (ae_of_all μ fun x => abs_nonneg (g x))
    (h2 ▸ hf.abs) (h2 ▸ hg.abs)
  simp only [Real.rpow_ofNat, sq_abs, ← Real.sqrt_eq_rpow] at h
  exact (integral_mono (hf.integrable_mul hg) (hf.abs.integrable_mul hg.abs) fun x =>
    (le_abs_self _).trans_eq (abs_mul _ _)).trans h

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

include he

/-- The product of the length of a field with a function is bounded by the norms. -/
private theorem integral_length_mul_le {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    {g : Y → ℝ} (hg : Continuous g) :
    ∫ y, √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) * g y ∂frameVolume e ≤
      fieldNorm e 0 x * √(∫ y, g y ^ 2 ∂frameVolume e) := by
  have := isFiniteMeasure_frameVolume he
  have hc : Continuous fun y => √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) :=
    ((hx.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hx.1.continuous).pow 2)).sqrt
  refine (integral_mul_le_sqrt_mul_sqrt (hc.memLp_of_hasCompactSupport (.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (.of_compactSpace _))).trans_eq (congrArg (· * _) ?_)
  rw [← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 x from Real.sqrt_nonneg _), fieldNorm_zero_sq]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun y => Real.sq_sqrt (by positivity)))

/-- The scalar product of fields is bounded by the norms. -/
theorem abs_fieldInner_le {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) : |fieldInner e x h| ≤ fieldNorm e 0 x * fieldNorm e 0 h := by
  have hc : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x →
      Continuous fun y => √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) := fun hx =>
    ((hx.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hx.1.continuous).pow 2)).sqrt
  have hN : fieldNorm e 0 h =
      √(∫ y, √(‖h.2 y‖ ^ 2 + ∑ i, h.1 y i ^ 2) ^ 2 ∂frameVolume e) := by
    rw [← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 h from Real.sqrt_nonneg _), fieldNorm_zero_sq]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun y =>
      (Real.sq_sqrt (by positivity)).symm))
  rw [hN]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun y =>
    abs_nonneg _) (integrable_frameVolume he ((hc hx).mul (hc hh))) (ae_of_all _ fun y =>
      ?_))).trans (integral_length_mul_le he hx (hc hh))
  change _ ≤ √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) * √(‖h.2 y‖ ^ 2 + ∑ i, h.1 y i ^ 2)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  set A := ∑ i, x.1 y i ^ 2
  set B := ∑ i, h.1 y i ^ 2
  set S := ∑ i, x.1 y i * h.1 y i
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hS : S ^ 2 ≤ A * B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hp : ⟪x.2 y, h.2 y⟫ ^ 2 ≤ ‖x.2 y‖ ^ 2 * ‖h.2 y‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hpS : (⟪x.2 y, h.2 y⟫ * S) ^ 2 ≤ ((‖x.2 y‖ ^ 2 * B + ‖h.2 y‖ ^ 2 * A) / 2) ^ 2 := by
    rw [mul_pow]
    refine (mul_le_mul hp hS (sq_nonneg _) (by positivity)).trans ?_
    nlinarith [sq_nonneg (‖x.2 y‖ ^ 2 * B - ‖h.2 y‖ ^ 2 * A)]
  have h2 := (abs_le.1 (abs_le_of_sq_le_sq hpS (by positivity))).2
  nlinarith [mul_nonneg hA hB, mul_nonneg (sq_nonneg ‖x.2 y‖) hB,
    mul_nonneg (sq_nonneg ‖h.2 y‖) hA]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The quadratic part of the gradient is smooth. -/
theorem isSmoothField_quadraticPart {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    IsSmoothField (quadraticPart he u h) := by
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => h.2 y * imQ (direction he u y) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hh.2
      (imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0))
  exact ⟨contMDiff_pi_space.2 fun k => contMDiff_bilin (cliffordCLM k) hh.2 hn,
    ContMDiff.sum (t := Finset.univ) (f := fun i y => (h.1 y i / 2) •
      (imQ (Pi.single i 1) * (h.2 y * imQ (direction he u y)))) fun i _ =>
        ((contMDiff_pi_space.1 hh.1 i).div_const 2).smul
          (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) contMDiff_const hn)⟩

omit hu in
/-- The cubic term of the functional. -/
theorem abs_fieldInner_quadraticPart_le {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    |fieldInner e (quadraticPart he u h) h| ≤
      fieldNorm e 0 h * √(∫ y, ‖h.2 y‖ ^ 4 ∂frameVolume e) := by
  have h4 : ∀ y, ‖h.2 y‖ ^ 4 = (‖h.2 y‖ ^ 2) ^ 2 := fun y => by ring
  simp only [h4]
  have hc : Continuous fun y => √(‖h.2 y‖ ^ 2 + ∑ i, h.1 y i ^ 2) :=
    ((hh.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hh.1.continuous).pow 2)).sqrt
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun y =>
    abs_nonneg _) (integrable_frameVolume he (hc.mul (hh.2.continuous.norm.pow 2)))
      (ae_of_all _ fun y => ?_))).trans
      (integral_length_mul_le he hh (hh.2.continuous.norm.pow 2))
  have hn : direction he u y 0 ^ 2 + direction he u y 1 ^ 2 + direction he u y 2 ^ 2 = 1 := by
    simpa only [Fin.sum_univ_three] using sum_sq_direction he u (hu0 y)
  set c := fun k => cliffordCLM k (h.2 y) (h.2 y * imQ (direction he u y)) with hcdef
  have e1 : ⟪(quadraticPart he u h).2 y, h.2 y⟫ +
      (1 / 4) * ∑ k, (quadraticPart he u h).1 y k * h.1 y k = 3 / 4 * ∑ k, c k * h.1 y k := by
    have h1 : ⟪(quadraticPart he u h).2 y, h.2 y⟫ = 1 / 2 * ∑ k, c k * h.1 y k := by
      rw [real_inner_comm]
      simp only [quadraticPart, inner_sum, real_inner_smul_right, hcdef, cliffordCLM_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k, (quadraticPart he u h).1 y k * h.1 y k = ∑ k, c k * h.1 y k := rfl
    rw [h1, h2]
    ring
  have hS : (∑ k, c k * h.1 y k) ^ 2 ≤ (‖h.2 y‖ ^ 2) ^ 2 * ∑ k, h.1 y k ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq
      (congrArg (· * _) ((sum_cliffordCLM_sq hn (h.2 y)).trans (h4 y)))
  beta_reduce
  rw [e1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have h5 : |∑ k, c k * h.1 y k| ≤ √(‖h.2 y‖ ^ 2 + ∑ i, h.1 y i ^ 2) * ‖h.2 y‖ ^ 2 := by
    refine (Real.abs_le_sqrt (hS.trans ?_)).trans_eq ((Real.sqrt_mul (x := ‖h.2 y‖ ^ 2 +
      ∑ i, h.1 y i ^ 2) (by positivity) ((‖h.2 y‖ ^ 2) ^ 2)).trans
        (congrArg _ (Real.sqrt_sq (sq_nonneg _))))
    nlinarith [pow_nonneg (sq_nonneg ‖h.2 y‖) 3]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans h5

variable [T2Space Y]

/-- **The trapezoid rule.** -/
theorem chernSimonsDirac_sub_eq {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) : chernSimonsDirac he u (x + h) - chernSimonsDirac he u x =
      (fieldInner e (gradient he u (fun _ => 0) x) h +
        fieldInner e (gradient he u (fun _ => 0) (x + h)) h) / 2 -
          fieldInner e (quadraticPart he u h) h / 6 := by
  set g := gradient he u (fun _ => 0) x
  set g' := gradient he u (fun _ => 0) (x + h)
  set Q := quadraticPart he u h
  have hdir := contMDiff_direction he u hu hu0
  have hg : IsSmoothField g := isSmoothField_gradient he hdir hx
  have hg' : IsSmoothField g' := isSmoothField_gradient he hdir ⟨hx.1.add hh.1, hx.2.add hh.2⟩
  have hQ : IsSmoothField Q := isSmoothField_quadraticPart he u hu hu0 hh
  have hs : ∀ (s : ℝ) (z : MonopoleFloer.Field Y),
      fieldInner e (s • z) h = s * fieldInner e z h := fun s z => by
    rw [fieldInner, fieldInner, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, real_inner_smul_left, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  have hd : ∀ s, HasDerivAt (fun s : ℝ => chernSimonsDirac he u (x + s • h) -
      (s * fieldInner e g h + s ^ 2 / 2 * (fieldInner e g' h - fieldInner e g h -
        fieldInner e Q h) + s ^ 3 / 3 * fieldInner e Q h)) 0 s := fun s => by
    have h1 := (isGradientOf_chernSimonsDirac he u hu hu0).hasDerivAt_line hx hh s
    have h2 : fieldInner e (gradient he u (fun _ => 0) (x + s • h)) h = fieldInner e g h +
        s * (fieldInner e g' h - fieldInner e g h - fieldInner e Q h) +
          s ^ 2 * fieldInner e Q h := by
      have hsm : ∀ {z : MonopoleFloer.Field Y} (s : ℝ), IsSmoothField z → IsSmoothField (s • z) :=
        fun s hz => ⟨(s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hz.1,
          (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2⟩
      have h1 : IsSmoothField (g' - g) := ⟨hg'.1.sub hg.1, hg'.2.sub hg.2⟩
      have h2 : IsSmoothField (g' - g - Q) := ⟨h1.1.sub hQ.1, h1.2.sub hQ.2⟩
      rw [gradient_add_smul he u hx hh, fieldInner_add_left he ⟨hg.1.add (hsm s h2).1,
        hg.2.add (hsm s h2).2⟩ (hsm (s ^ 2) hQ) hh, fieldInner_add_left he hg (hsm s h2) hh,
        hs, hs, fieldInner_sub_left he h1 hQ hh, fieldInner_sub_left he hg' hg hh]
    have h3 := ((((hasDerivAt_id s).mul_const (fieldInner e g h)).add
      (((hasDerivAt_pow 2 s).div_const 2).mul_const (fieldInner e g' h - fieldInner e g h -
        fieldInner e Q h))).add (((hasDerivAt_pow 3 s).div_const 3).mul_const (fieldInner e Q h)))
    refine (h1.sub h3).congr_deriv ?_
    rw [h2]
    norm_num
  have h01 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    1 0
  simp only [one_smul, zero_smul, add_zero] at h01
  linarith

/-- **The change of the functional is bounded by the gradients at the ends.** -/
theorem exists_abs_chernSimonsDirac_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x x' : MonopoleFloer.Field Y,
    IsSmoothField x → IsSmoothField x' →
    |chernSimonsDirac he u x' - chernSimonsDirac he u x| ≤
      C * (1 + fieldNorm e 0 (gradient he u (fun _ => 0) x) +
        fieldNorm e 0 (gradient he u (fun _ => 0) x')) * fieldNorm e 0 (x' - x) := by
  have := isFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu hu0
  obtain ⟨C, hC⟩ := exists_sliceEnergy_le he u hu hu0
  refine ⟨1 + √(16 * |C|), by positivity, fun x x' hx hx' => ?_⟩
  set h := x' - x
  have hh : IsSmoothField h := ⟨hx'.1.sub hx.1, hx'.2.sub hx.2⟩
  have hi : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x →
      Integrable (fun y => ‖x.2 y‖ ^ 4) (frameVolume e) := fun hx =>
    integrable_frameVolume he (hx.2.continuous.norm.pow 4)
  have h4 : ∀ x : MonopoleFloer.Field Y, IsSmoothField x → ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume e ≤
      |C| * (1 + fieldNorm e 0 (gradient he u (fun _ => 0) x) ^ 2) := fun x hx =>
    ((integral_norm_pow_four_le he hdir hx).trans (hC x hx)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg zero_le_one (sq_nonneg _)))
  have h4' := h4 x' hx'
  specialize h4 x hx
  have h1 := abs_fieldInner_le he (isSmoothField_gradient he hdir hx) hh
  have h2 := abs_fieldInner_le he (isSmoothField_gradient he hdir hx') hh
  have h3 := abs_fieldInner_quadraticPart_le he u hu0 hh
  have h5 : ∫ y, ‖h.2 y‖ ^ 4 ∂frameVolume e ≤
      8 * ∫ y, ‖x'.2 y‖ ^ 4 ∂frameVolume e + 8 * ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi hx').const_mul 8) ((hi hx).const_mul 8)]
    refine integral_mono (hi hh) (((hi hx').const_mul 8).add ((hi hx).const_mul 8)) fun y => ?_
    have h7 := norm_sub_le (x'.2 y) (x.2 y)
    have h8 : ‖h.2 y‖ ^ 4 ≤ (‖x'.2 y‖ + ‖x.2 y‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h7 4
    have h9 := add_pow_le (norm_nonneg (x'.2 y)) (norm_nonneg (x.2 y)) 4
    norm_num at h9
    linarith
  have h8 := chernSimonsDirac_sub_eq he u hu hu0 hx hh
  rw [show x + h = x' from add_sub_cancel x x'] at h8
  rw [h8]
  have hN : 0 ≤ fieldNorm e 0 h := Real.sqrt_nonneg _
  have hG : 0 ≤ fieldNorm e 0 (gradient he u (fun _ => 0) x) := Real.sqrt_nonneg _
  have hG' : 0 ≤ fieldNorm e 0 (gradient he u (fun _ => 0) x') := Real.sqrt_nonneg _
  generalize fieldNorm e 0 h = N at *
  generalize fieldNorm e 0 (gradient he u (fun _ => 0) x) = G at *
  generalize fieldNorm e 0 (gradient he u (fun _ => 0) x') = G' at *
  have h6 : ∫ y, ‖h.2 y‖ ^ 4 ∂frameVolume e ≤ 16 * |C| * (1 + G + G') ^ 2 := by
    have h9 : 16 * |C| * (1 + G + G') ^ 2 = 8 * (|C| * (1 + G' ^ 2)) + 8 * (|C| * (1 + G ^ 2)) +
        |C| * (8 * G ^ 2 + 8 * G' ^ 2 + 32 * G + 32 * G' + 32 * (G * G')) := by ring
    have h10 : 0 ≤ |C| * (8 * G ^ 2 + 8 * G' ^ 2 + 32 * G + 32 * G' + 32 * (G * G')) := by
      positivity
    linarith
  replace h6 := (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_mul (by positivity) _)
  rw [Real.sqrt_sq (by positivity)] at h6
  replace h3 := h3.trans (mul_le_mul_of_nonneg_left h6 hN)
  rw [abs_le] at h1 h2 h3 ⊢
  have h12 : 0 ≤ N * (√(16 * |C|) * (1 + G + G')) := by positivity
  have h13 : (1 + √(16 * |C|)) * (1 + G + G') * N =
      N + G * N + G' * N + N * (√(16 * |C|) * (1 + G + G')) := by ring
  rw [h13]
  constructor <;> linarith [mul_nonneg hG hN, mul_nonneg hG' hN]

end FurtherProofs.MonopoleKnot
