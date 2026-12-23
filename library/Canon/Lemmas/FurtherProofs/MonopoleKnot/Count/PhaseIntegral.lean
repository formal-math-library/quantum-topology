/-
Integrals of the products of a square integrable function with a bounded function.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.BoundedFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Extension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Holder

/-!
# Integrals with bounded functions

Let `φ` be a smooth function of a real variable with bounded derivatives.  On a finite measure space
the integral of `φ (v) ψ` is of class `C²` as a function of `v` in `L⁴` and `ψ` in `L²`.

## Main results

* `FurtherProofs.MonopoleKnot.hasFDerivAt_of_forall_hasDerivAt`: maps with derivatives along lines
  which depend continuously on the point.
* `FurtherProofs.MonopoleKnot.IsBoundedSmooth.contDiff_integral_mul`: the integral.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A map has a derivative if it has weak derivatives along lines which depend continuously on the
point in the norm. -/
theorem hasFDerivAt_of_forall_hasDerivAt {X W K Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup K] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {p : K → W →L[ℝ] Z}
    (hp : ∀ w, ∀ C ≥ 0, (∀ k, ‖p k w‖ ≤ C * ‖k‖) → ‖w‖ ≤ C) {F : X → W} {F' : X → X →L[ℝ] W}
    (hF' : Continuous F')
    (h : ∀ x a k, HasDerivAt (fun s : ℝ => p k (F (x + s • a))) (p k (F' x a)) 0) (x : X)
    {M : ℝ} (hM : ∀ k, ‖p k‖ ≤ M * ‖k‖) : HasFDerivAt F (F' x) x := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have hM0 : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hF' x (ε / max M 1) (by positivity)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine hp _ _ (by positivity) fun k => ?_
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => p k (F (x + s • (y - x))) - s • p k (F' x (y - x)))
    (C := ε * ‖y - x‖ * ‖k‖)
    (fun s _ => ((hasDerivAt_add_smul (φ := fun z => p k (F z)) (φ' := fun z => p k (F' z (y - x)))
      (fun z => h z (y - x) k) s).sub ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt)
    fun s hs => ?_
  · simpa [sub_right_comm] using h2
  · have h3 : dist (x + s • (y - x)) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hs.2.le).trans_lt hy
    have h4 := (h1 _ h3).le
    rw [dist_eq_norm] at h4
    rw [one_smul, ← map_sub, ← sub_apply]
    calc _ ≤ ‖p k‖ * (‖F' (x + s • (y - x)) - F' x‖ * ‖y - x‖) :=
          (p k).le_opNorm_of_le ((F' (x + s • (y - x)) - F' x).le_opNorm _)
      _ ≤ max M 1 * ‖k‖ * (ε / max M 1 * ‖y - x‖) := by
          gcongr
          exact (hM k).trans (by gcongr; exact le_max_left _ _)
      _ = _ := by field_simp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : ℝ → ℝ}

namespace IsBoundedSmooth

/-- The derivative of an integral with a bounded function along a line. -/
theorem hasDerivAt_integral_mul (hφ : IsBoundedSmooth φ) {v h A B : α → ℝ}
    (hv : AEStronglyMeasurable v μ) (hh : AEStronglyMeasurable h μ) (hA : Integrable A μ)
    (hB : Integrable B μ) (hhA : Integrable (fun y => h y * A y) μ)
    (hhB : Integrable (fun y => h y * B y) μ) :
    HasDerivAt (fun s : ℝ => ∫ y, φ (v y + s * h y) * (A y + s * B y) ∂μ)
      (∫ y, (_root_.deriv φ (v y) * (h y * A y) + φ (v y) * B y) ∂μ) 0 := by
  obtain ⟨C, hC⟩ := hφ.exists_abs_le
  obtain ⟨C', hC'⟩ := hφ.deriv.exists_abs_le
  have hm {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ) :
      AEStronglyMeasurable (fun y => φ (v y + s * h y)) μ :=
    hφ.comp_aestronglyMeasurable (hv.add (hh.const_mul s))
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (s := Metric.ball 0 1) (F := fun s y => φ (v y + s * h y) * (A y + s * B y))
    (F' := fun s y => _root_.deriv φ (v y + s * h y) * (h y * A y + s * (h y * B y)) +
      φ (v y + s * h y) * B y)
    (bound := fun y => C' * (‖h y * A y‖ + ‖h y * B y‖) + C * ‖B y‖)
    (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun s => (hm hφ.contDiff.continuous s).mul (hA.1.add (hB.1.const_mul _))) ?_ ?_ ?_
    (((hhA.norm.add hhB.norm).const_mul _).add (hB.norm.const_mul _)) ?_).2
  · simpa using h1
  · exact (hA.bdd_mul (c := C) (hm hφ.contDiff.continuous 0)
      (ae_of_all _ fun y => hC _)).congr (ae_of_all _ fun y => by simp)
  · exact ((hm hφ.deriv.contDiff.continuous 0).mul (hhA.1.add (hhB.1.const_mul _))).add
      ((hm hφ.contDiff.continuous 0).mul hB.1)
  · refine ae_of_all _ fun y s hs => (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul (hC' _) ((norm_add_le _ _).trans (add_le_add_right ?_ _)) (norm_nonneg _)
        C'.2
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hs).le
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · refine ae_of_all _ fun y s _ => ?_
    have h2 := (((hφ.contDiff.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id s).mul_const (h y)).const_add (v y))).mul
        (((hasDerivAt_id s).mul_const (B y)).const_add (A y))
    refine h2.congr_deriv ?_
    simp only [id_eq, Function.comp_apply]
    ring

/-- The exponents of the product. -/
private instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num

private instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (hφ : IsBoundedSmooth φ)

include hφ in
private theorem memLp_mul (x : Lp ℝ 2 μ × Lp ℝ 4 μ) : MemLp (fun y => φ (x.2 y) * x.1 y) 2 μ := by
  obtain ⟨C, hC⟩ := hφ.exists_abs_le
  exact (Lp.memLp x.1).of_le_mul ((hφ.contDiff.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable x.2)).mul (Lp.aestronglyMeasurable x.1)) (c := C)
      (ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

/-- The product `φ (v) ψ`. -/
private def mul₂ (x : Lp ℝ 2 μ × Lp ℝ 4 μ) : Lp ℝ 2 μ := (hφ.memLp_mul x).toLp

variable [IsFiniteMeasure μ]

include hφ in
private theorem memLp_comp (v : Lp ℝ 4 μ) : MemLp (fun y => φ (v y)) 4 μ := by
  obtain ⟨C, hC⟩ := hφ.exists_abs_le
  exact .of_bound (hφ.contDiff.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)) C
    (ae_of_all _ fun _ => hC _)

/-- The function `φ (v)`. -/
private def comp₄ (v : Lp ℝ 4 μ) : Lp ℝ 4 μ := (hφ.memLp_comp v).toLp

private theorem continuous_comp₄ : Continuous (hφ.comp₄ (μ := μ)) := by
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzWith
  refine (LipschitzWith.of_dist_le_mul (K := C) fun v w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (hφ.comp₄ v) (hφ.comp₄ w), Lp.coeFn_sub v w,
    (hφ.memLp_comp v).coeFn_toLp, (hφ.memLp_comp w).coeFn_toLp] with y h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, comp₄, comp₄, h3, h4, ← dist_eq_norm, ← dist_eq_norm]
  exact hC.dist_le_mul _ _

private theorem continuous_mul₂ : Continuous (hφ.mul₂ (μ := μ)) := by
  obtain ⟨C, hC⟩ := hφ.exists_abs_le
  refine continuous_prod_of_dense_continuous_lipschitzWith _ C
    (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 2) (by simp)) ?_ fun v =>
      LipschitzWith.of_dist_le_mul fun ψ χ => ?_
  · rintro _ ⟨ψ, rfl⟩
    have h1 := (Lp.simpleFunc.toSimpleFunc ψ).memLp_of_isFiniteMeasure 4 μ
    have h2 (v : Lp ℝ 4 μ) : hφ.mul₂ (ψ, v) =
        (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (hφ.comp₄ v) h1.toLp := by
      refine Lp.ext ?_
      filter_upwards [(hφ.memLp_mul ((ψ : Lp ℝ 2 μ), v)).coeFn_toLp, (hφ.memLp_comp v).coeFn_toLp,
        h1.coeFn_toLp, (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hφ.comp₄ v) h1.toLp,
        Lp.simpleFunc.toSimpleFunc_eq_toFun ψ] with y h3 h4 h5 h6 h7
      rw [ContinuousLinearMap.holderL_apply_apply, h6, mul₂, h3, h5, h7, comp₄, h4]
      rfl
    simp only [h2]
    exact (((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2).continuous.comp
      hφ.continuous_comp₄).clm_apply continuous_const
  · rw [dist_eq_norm, dist_eq_norm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (hφ.mul₂ (ψ, v)) (hφ.mul₂ (χ, v)), Lp.coeFn_sub ψ χ,
      (hφ.memLp_mul (ψ, v)).coeFn_toLp, (hφ.memLp_mul (χ, v)).coeFn_toLp] with y h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, mul₂, mul₂, h3, h4, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

end IsBoundedSmooth

section Form

variable {L L' Z X : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L']
  [NormedSpace ℝ L'] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

private theorem continuous_bilinearComp (u : X →L[ℝ] L) (v : X →L[ℝ] L') :
    Continuous fun q : L →L[ℝ] L' →L[ℝ] Z => q.bilinearComp u v := by
  unfold ContinuousLinearMap.bilinearComp
  exact (ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp
    (((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp
      (continuous_id.clm_comp continuous_const)).clm_comp continuous_const)

variable (m : L →L[ℝ] L →L[ℝ] L') (b : L' →L[ℝ] L' →L[ℝ] Z)

/-- The second derivative of the integral, for given products. -/
private def form (p : L' × L) : L' × L →L[ℝ] L' × L →L[ℝ] Z :=
  (ContinuousLinearMap.compL ℝ _ _ Z (b.flip p.1) ∘L m).bilinearComp (.snd ℝ _ _) (.snd ℝ _ _) +
    (b ∘L m.flip p.2).bilinearComp (.snd ℝ _ _) (.fst ℝ _ _) +
    (b ∘L m.flip p.2).flip.bilinearComp (.fst ℝ _ _) (.snd ℝ _ _)

private theorem form_apply (p : L' × L) (x y : L' × L) : form m b p x y =
    b (m x.2 y.2) p.1 + b (m x.2 p.2) y.1 + b (m y.2 p.2) x.1 := rfl

private theorem continuous_form : Continuous (form m b) := by
  have h1 : Continuous fun p : L' × L => b ∘L m.flip p.2 :=
    continuous_const.clm_comp (m.flip.continuous.comp continuous_snd)
  refine (((continuous_bilinearComp _ _).comp ?_).add ((continuous_bilinearComp _ _).comp h1)).add
    ((continuous_bilinearComp _ _).comp ((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp h1))
  exact ((ContinuousLinearMap.compL ℝ L L' Z).continuous.comp
    (b.flip.continuous.comp continuous_fst)).clm_comp continuous_const

end Form

namespace IsBoundedSmooth

variable (hφ : IsBoundedSmooth φ)

private theorem integrable_mul_mul (h k : Lp ℝ 4 μ) (ψ : Lp ℝ 2 μ) :
    Integrable (fun y => h y * (k y * ψ y)) μ := by
  have h1 : MemLp (fun y => h y * k y) 2 μ := (Lp.memLp k).mul (Lp.memLp h)
  exact (h1.integrable_mul (Lp.memLp ψ)).congr (ae_of_all _ fun y => mul_assoc _ _ _)

include hφ in
private theorem integrable_comp_mul (v : Lp ℝ 4 μ) {A : α → ℝ} (hA : Integrable A μ) :
    Integrable (fun y => φ (v y) * A y) μ := by
  obtain ⟨C, hC⟩ := hφ.exists_abs_le
  exact hA.bdd_mul (c := C) (hφ.contDiff.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable v)) (ae_of_all _ fun y => hC _)

variable [IsFiniteMeasure μ]

private theorem integrable_mul (h : Lp ℝ 4 μ) (ψ : Lp ℝ 2 μ) :
    Integrable (fun y => h y * ψ y) μ :=
  ((Lp.memLp h).mono_exponent (p := 2) (by norm_num)).integrable_mul (Lp.memLp ψ)

/-- The derivative of the integral. -/
private def deriv₁ (x : Lp ℝ 2 μ × Lp ℝ 4 μ) : Lp ℝ 2 μ × Lp ℝ 4 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2 (hφ.deriv.mul₂ x) ∘L
      ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2).flip (Lp.const 4 μ 1) ∘L .snd ℝ _ _ +
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
      ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2 (hφ.comp₄ x.2) (Lp.const 4 μ 1)) ∘L .fst ℝ _ _

private theorem deriv₁_apply (x a : Lp ℝ 2 μ × Lp ℝ 4 μ) : hφ.deriv₁ x a =
    ∫ y, (_root_.deriv φ (x.2 y) * (a.2 y * x.1 y) + φ (x.2 y) * a.1 y) ∂μ := by
  let m := (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2
  let b := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2
  have h1 : hφ.deriv₁ x a = b (hφ.deriv.mul₂ x) (m a.2 (Lp.const 4 μ 1)) +
    b (m (hφ.comp₄ x.2) (Lp.const 4 μ 1)) a.1 := rfl
  rw [h1, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral,
    ← integral_add ((Lp.memLp _).integrable_mul (Lp.memLp _))
      ((Lp.memLp _).integrable_mul (Lp.memLp _))]
  refine integral_congr_ae ?_
  filter_upwards [(hφ.deriv.memLp_mul x).coeFn_toLp,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) a.2 (Lp.const 4 μ 1),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hφ.comp₄ x.2) (Lp.const 4 μ 1),
    (hφ.memLp_comp x.2).coeFn_toLp, Lp.coeFn_const (μ := μ) (p := 4) (1 : ℝ)] with y h2 h3 h4 h5 h6
  simp only [m, ContinuousLinearMap.holderL_apply_apply, h3, h4, h6,
    ContinuousLinearMap.mul_apply', Function.const_apply, mul_one]
  rw [mul₂, comp₄, h2, h5]
  ring

/-- The second derivative of the integral. -/
private def deriv₂ (x : Lp ℝ 2 μ × Lp ℝ 4 μ) :
    Lp ℝ 2 μ × Lp ℝ 4 μ →L[ℝ] Lp ℝ 2 μ × Lp ℝ 4 μ →L[ℝ] ℝ :=
  form ((ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2)
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2) (hφ.deriv.deriv.mul₂ x, hφ.deriv.comp₄ x.2)

private theorem deriv₂_apply (x a k : Lp ℝ 2 μ × Lp ℝ 4 μ) : hφ.deriv₂ x a k =
    ∫ y, (_root_.deriv (_root_.deriv φ) (x.2 y) * (a.2 y * (k.2 y * x.1 y)) +
      _root_.deriv φ (x.2 y) * (a.2 y * k.1 y + k.2 y * a.1 y)) ∂μ := by
  rw [deriv₂, form_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral,
    ← integral_add ((Lp.memLp _).integrable_mul (Lp.memLp _))
      ((Lp.memLp _).integrable_mul (Lp.memLp _)),
    ← integral_add (((Lp.memLp _).integrable_mul (Lp.memLp _)).add
      ((Lp.memLp _).integrable_mul (Lp.memLp _))) ((Lp.memLp _).integrable_mul (Lp.memLp _))]
  refine integral_congr_ae ?_
  filter_upwards [(hφ.deriv.deriv.memLp_mul x).coeFn_toLp, (hφ.deriv.memLp_comp x.2).coeFn_toLp,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) a.2 k.2,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) a.2 (hφ.deriv.comp₄ x.2),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) k.2 (hφ.deriv.comp₄ x.2)] with
    y h1 h2 h3 h4 h5
  simp only [ContinuousLinearMap.holderL_apply_apply, h3, h4, h5, ContinuousLinearMap.mul_apply']
  rw [mul₂, comp₄, h1, h2]
  ring

private theorem continuous_deriv₂ : Continuous (hφ.deriv₂ (μ := μ)) :=
  (continuous_form _ _).comp
    (hφ.deriv.deriv.continuous_mul₂.prodMk (hφ.deriv.continuous_comp₄.comp continuous_snd))

include hφ in
/-- **The integral of the product with a bounded function** is of class `C²`. -/
theorem contDiff_integral_mul : ContDiff ℝ 2 fun x : Lp ℝ 2 μ × Lp ℝ 4 μ =>
    ∫ y, φ (x.2 y) * x.1 y ∂μ := by
  have h1 (x a : Lp ℝ 2 μ × Lp ℝ 4 μ) (s : ℝ) : (∀ᵐ y ∂μ, (x + s • a).1 y = x.1 y + s * a.1 y) ∧
      ∀ᵐ y ∂μ, (x + s • a).2 y = x.2 y + s * a.2 y := by
    constructor
    · filter_upwards [Lp.coeFn_add x.1 (s • a.1), Lp.coeFn_smul s a.1] with y h1 h2
      rw [Prod.fst_add, Prod.smul_fst, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    · filter_upwards [Lp.coeFn_add x.2 (s • a.2), Lp.coeFn_smul s a.2] with y h1 h2
      rw [Prod.snd_add, Prod.smul_snd, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have h2 (x : Lp ℝ 2 μ × Lp ℝ 4 μ) : HasFDerivAt hφ.deriv₁ (hφ.deriv₂ x) x := by
    refine hasFDerivAt_of_forall_hasDerivAt (p := fun k : Lp ℝ 2 μ × Lp ℝ 4 μ =>
      ContinuousLinearMap.apply ℝ ℝ k) (fun w C hC h => w.opNorm_le_bound hC h)
        hφ.continuous_deriv₂ (fun x a k => ?_) x (M := 1) fun k => ?_
    · have h3 := (hφ.deriv.hasDerivAt_integral_mul (μ := μ) (v := x.2) (h := a.2)
        (A := fun y => k.2 y * x.1 y) (B := fun y => k.2 y * a.1 y) (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) (integrable_mul k.2 x.1) (integrable_mul k.2 a.1)
        (integrable_mul_mul a.2 k.2 x.1) (integrable_mul_mul a.2 k.2 a.1)).add
          (hφ.hasDerivAt_integral_mul (μ := μ) (v := x.2) (h := a.2) (A := k.1) (B := fun _ => 0)
            (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
            ((Lp.memLp k.1).integrable (by norm_num)) (integrable_zero _ _ _)
            (integrable_mul a.2 k.1) (by simp))
      rw [ContinuousLinearMap.apply_apply, deriv₂_apply]
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp only [mul_zero, add_zero]
        refine (integral_add ((hφ.deriv.deriv.integrable_comp_mul x.2 (integrable_mul_mul a.2 k.2
          x.1)).add (hφ.deriv.integrable_comp_mul x.2 (integrable_mul k.2 a.1)))
            (hφ.deriv.integrable_comp_mul x.2 (integrable_mul a.2 k.1))).symm.trans
              (integral_congr_ae (ae_of_all _ fun y => ?_))
        simp only [Pi.add_apply]
        ring
      · refine (hφ.deriv₁_apply _ _).trans ((integral_add (hφ.deriv.integrable_comp_mul _
          (integrable_mul k.2 _)) (hφ.integrable_comp_mul _
            ((Lp.memLp k.1).integrable (by norm_num)))).trans (congrArg₂ (· + ·) ?_ ?_)) <;>
        refine integral_congr_ae ?_ <;>
        filter_upwards [(h1 x a s).1, (h1 x a s).2] with y h4 h5
        · rw [h4, h5]
          ring
        · rw [h5, mul_zero, add_zero]
    · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => by
        simpa [mul_comm] using f.le_opNorm k
  have h3 (x : Lp ℝ 2 μ × Lp ℝ 4 μ) : HasFDerivAt (fun x : Lp ℝ 2 μ × Lp ℝ 4 μ =>
      ∫ y, φ (x.2 y) * x.1 y ∂μ) (hφ.deriv₁ x) x := by
    refine hasFDerivAt_of_forall_hasDerivAt (p := fun k : ℝ => k • ContinuousLinearMap.id ℝ ℝ)
      (fun w C hC h => ?_) (continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt)
      (fun x a k => ?_) x (M := 1) fun k => ?_
    · simpa using h 1
    · have h3 := hφ.hasDerivAt_integral_mul (μ := μ) (v := x.2) (h := a.2)
        (A := x.1) (B := a.1) (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) ((Lp.memLp x.1).integrable (by norm_num))
        ((Lp.memLp a.1).integrable (by norm_num)) (integrable_mul a.2 x.1)
        (integrable_mul a.2 a.1)
      rw [← deriv₁_apply] at h3
      refine (h3.const_smul k).congr_of_eventuallyEq (.of_forall fun s => ?_)
      refine congrArg (fun r : ℝ => k • r) (integral_congr_ae ?_)
      filter_upwards [(h1 x a s).1, (h1 x a s).2] with y h4 h5
      rw [h4, h5]
    · simp [norm_smul]
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨hφ.deriv₁, contDiff_one_iff_hasFDerivAt.2
    ⟨hφ.deriv₂, hφ.continuous_deriv₂, h2⟩, h3⟩

end IsBoundedSmooth

end FurtherProofs.MonopoleKnot
