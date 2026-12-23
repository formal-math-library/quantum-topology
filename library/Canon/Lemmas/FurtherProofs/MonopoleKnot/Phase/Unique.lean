/-
A small gauge transformation between two points of the slice is trivial.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Semilinear

/-!
# Two points of the slice in one orbit

If a gauge transformation `1 + τ + i σ` of modulus one carries a point of the slice near an
irreducible solution to another one, then its logarithmic derivative `γ` solves the equation
`d*γ = - τ α - σ (w + ρ)`.  Tested with `σ` this shows that the transformation is trivial, however
far it is from one.

## Main result

* `FurtherProofs.MonopoleKnot.IsGapped.eq_zero_of_gauge`
-/

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProduct

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : H →L[ℝ] Lp ℝ 2 μ} {d : H →L[ℝ] Lp W 2 μ} {w α ρ : M → ℝ} {C : ℝ≥0}

private theorem integral_mul_le {f g : M → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := real_inner_le_norm (hg.toLp g) (hf.toLp f)
  rw [Lp.norm_toLp, Lp.norm_toLp, mul_comm, L2.inner_def] at h
  refine (integral_congr_ae ?_).trans_le h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  rfl

namespace IsGapped

/-- The inequality at one point. -/
private theorem le_mul_of_gauge {s t a r e c : ℝ} (h : (1 + t) ^ 2 + s ^ 2 = 1) (he : 0 ≤ e) :
    e + c * (s ^ 2 + t ^ 2) - ((1 + t) * e + (t * a + (c + r) * s) * s) ≤
      (s * s + t * t) * (e + |a| + |r| + |c * t|) := by
  have h0 : 0 ≤ s * s + t * t := add_nonneg (mul_self_nonneg s) (mul_self_nonneg t)
  have ht : t = -((s * s + t * t) / 2) := by linarith
  have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (1 + t)])
  have h1 : -(t * (a * s)) ≤ (s * s + t * t) * |a| := by
    rw [ht, neg_mul, neg_neg, ← ht]
    have h2 : a * s ≤ |a| := (le_abs_self _).trans
      ((abs_mul a s).trans_le (mul_le_of_le_one_right (abs_nonneg a) hs))
    nlinarith [mul_le_mul_of_nonneg_left h2 h0, mul_nonneg h0 (abs_nonneg a)]
  have h3 : -(r * (s * s)) ≤ (s * s + t * t) * |r| := by
    nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le r) (mul_self_nonneg s),
      mul_nonneg (mul_self_nonneg t) (abs_nonneg r)]
  have h4 : c * t * t ≤ (s * s + t * t) * |c * t| := by
    have h5 : |t| = (s * s + t * t) / 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
    rw [h5]
    nlinarith [mul_nonneg h0 (abs_nonneg (c * t))]
  have h6 : -(t * e) ≤ (s * s + t * t) * e := by nlinarith [mul_nonneg h0 he]
  calc e + c * (s ^ 2 + t ^ 2) - ((1 + t) * e + (t * a + (c + r) * s) * s)
      = -(t * e) + -(t * (a * s)) + -(r * (s * s)) + c * t * t := by ring
    _ ≤ (s * s + t * t) * e + (s * s + t * t) * |a| + (s * s + t * t) * |r| +
        (s * s + t * t) * |c * t| := add_le_add (add_le_add (add_le_add h6 h1) h3) h4
    _ = _ := by ring

/-- **A gauge transformation between two small points of a slice is trivial**: `1 + τ + i σ` has
modulus one and the logarithmic derivative `i γ`, and `α` and `ρ` are the products of the spinor of
the centre with the difference to the first point. -/
theorem eq_zero_of_gauge (h : IsGapped v d w C) {δ : ℝ≥0} (hδ : δ * (32 * (1 + C) ^ 5) ≤ 1)
    {σ τ : H} {γ : Lp W 2 μ} (hσ : ∀ᵐ x ∂μ, d σ x = (1 + v τ x) • γ x)
    (hτ : ∀ᵐ x ∂μ, d τ x = -(v σ x • γ x)) (hone : ∀ᵐ x ∂μ, (1 + v τ x) ^ 2 + v σ x ^ 2 = 1)
    (hγ : eLpNorm γ 4 μ ≤ δ) (hα : AEStronglyMeasurable α μ) (hα2 : eLpNorm α 2 μ ≤ δ)
    (hρ : AEStronglyMeasurable ρ μ) (hρ2 : eLpNorm ρ 2 μ ≤ δ)
    (hw : eLpNorm (fun x => w x * v τ x) 2 μ ≤ δ)
    (heq : ⟪γ, d σ⟫ = -∫ x, (v τ x * α x + (w x + ρ x) * v σ x) * v σ x ∂μ) :
    σ = 0 ∧ τ = 0 := by
  have := SeibergWitten.holderTriple_four
  have hC : (0 : ℝ) ≤ C := C.coe_nonneg
  have hmem (k : H) : MemLp (v k) 4 μ := ⟨Lp.aestronglyMeasurable _, (h.eLpNorm_le k).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
  have hγ4 : MemLp γ 4 μ := ⟨Lp.aestronglyMeasurable _, hγ.trans_lt ENNReal.coe_lt_top⟩
  have hα' : MemLp α 2 μ := ⟨hα, hα2.trans_lt ENNReal.coe_lt_top⟩
  have hρ' : MemLp ρ 2 μ := ⟨hρ, hρ2.trans_lt ENNReal.coe_lt_top⟩
  have hw' : MemLp (fun x => w x * v τ x) 2 μ :=
    ⟨h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _), hw.trans_lt ENNReal.coe_lt_top⟩
  -- the square of the distance from one and the small data
  have hq (k : H) : MemLp (fun x => v k x * v k x) 2 μ := (hmem k).mul' (hmem k)
  have hG0 : MemLp (fun x => ‖γ x‖ * ‖γ x‖) 2 μ := hγ4.norm.mul' hγ4.norm
  have hG := ((hG0.add hα'.norm).add hρ'.norm).add hw'.norm
  have hle := integral_mul_le ((hq σ).add (hq τ)) hG
  have hδ1 : δ ≤ 1 := (le_mul_of_one_le_right' (one_le_mul (by norm_num)
    (one_le_pow₀ le_self_add))).trans hδ
  have hq2 : (eLpNorm ((fun x => v σ x * v σ x) + fun x => v τ x * v τ x) 2 μ).toReal ≤
      C ^ 2 * (‖σ‖ ^ 2 + ‖τ‖ ^ 2) := by
    have h1 (k : H) : eLpNorm (fun x => v k x * v k x) 2 μ ≤ C * ‖k‖ₑ * (C * ‖k‖ₑ) :=
      (eLpNorm_smul_le_mul_eLpNorm (hmem k).1 (hmem k).1).trans
        (mul_le_mul' (h.eLpNorm_le k) (h.eLpNorm_le k))
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((eLpNorm_add_le (hq σ).1 (hq τ).1 (by norm_num)).trans (add_le_add (h1 σ) (h1 τ))).trans_eq
        ?_)
    have h2 : (C : ℝ) ^ 2 * (‖σ‖ ^ 2 + ‖τ‖ ^ 2) =
        (C * ‖σ‖₊ * (C * ‖σ‖₊) + C * ‖τ‖₊ * (C * ‖τ‖₊) : ℝ≥0) := by
      push_cast
      ring
    rw [h2, ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  have hG2 : (eLpNorm ((fun x => ‖γ x‖ * ‖γ x‖) + (fun x => ‖α x‖) + (fun x => ‖ρ x‖) +
      fun x => ‖w x * v τ x‖) 2 μ).toReal ≤ 4 * δ := by
    have h1 : eLpNorm (fun x => ‖γ x‖ * ‖γ x‖) 2 μ ≤ δ := by
      refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) hγ4.norm.1 hγ4.norm.1).trans ?_
      rw [eLpNorm_norm]
      refine (mul_le_mul' hγ hγ).trans ?_
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact mul_le_of_le_one_right' hδ1
    have h2 := (eLpNorm_add_le ((hG0.add hα'.norm).add hρ'.norm).1 hw'.norm.1 (by norm_num)).trans
      (add_le_add ((eLpNorm_add_le (hG0.add hα'.norm).1 hρ'.norm.1 (by norm_num)).trans
        (add_le_add ((eLpNorm_add_le hG0.1 hα'.norm.1 (by norm_num)).trans
          (add_le_add h1 ((eLpNorm_norm α).trans_le hα2))) ((eLpNorm_norm ρ).trans_le hρ2)))
        ((eLpNorm_norm _).trans_le hw))
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans_eq ?_)
    have h3 : 4 * (δ : ℝ) = (δ + δ + δ + δ : ℝ≥0) := by
      push_cast
      ring
    rw [h3, ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  -- the energy
  have hd (k : H) : ‖d k‖ ^ 2 = ∫ x, ⟪d k x, d k x⟫ ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hw2 (k : H) : ∫ x, w x * v k x ^ 2 ∂μ = ∫ x, w x * v k x * v k x ∂μ := by
    simp only [sq, mul_assoc]
  have hE : ‖σ‖ ^ 2 + ‖τ‖ ^ 2 ≤ C * ((C ^ 2 * (‖σ‖ ^ 2 + ‖τ‖ ^ 2)) * (4 * δ)) := by
    refine (add_le_add (h.sq_norm_le σ) (h.sq_norm_le τ)).trans ?_
    rw [← mul_add, hd, hd, hw2, hw2]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hle.trans (mul_le_mul hq2 hG2
      ENNReal.toReal_nonneg (by positivity)))) hC
    have i1 (k : H) := L2.integrable_inner (𝕜 := ℝ) (d k) (d k)
    have i2 (k : H) := h.integrable_mul_mul (v k) (v k)
    have i3 := L2.integrable_inner (𝕜 := ℝ) γ (d σ)
    have i4 : Integrable (fun x => (v τ x * α x + (w x + ρ x) * v σ x) * v σ x) μ := by
      have h1 := (MemLp.mul' (r := 2) (hmem τ) (hmem σ)).integrable_mul hα'
      have h2 := (hq σ).integrable_mul hρ'
      refine ((h1.add (i2 σ)).add h2).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    have j1 (k : H) : Integrable (fun x => ⟪d k x, d k x⟫ + w x * v k x * v k x) μ :=
      (i1 k).add (i2 k)
    have j2 : Integrable (fun x => (⟪d σ x, d σ x⟫ + w x * v σ x * v σ x) +
        (⟪d τ x, d τ x⟫ + w x * v τ x * v τ x)) μ := (j1 σ).add (j1 τ)
    have j3 : Integrable (fun x => ⟪γ x, d σ x⟫ +
        (v τ x * α x + (w x + ρ x) * v σ x) * v σ x) μ := i3.add i4
    have h1 : (∫ x, ⟪d σ x, d σ x⟫ ∂μ + ∫ x, w x * v σ x * v σ x ∂μ) +
        (∫ x, ⟪d τ x, d τ x⟫ ∂μ + ∫ x, w x * v τ x * v τ x ∂μ) =
        ∫ x, ((⟪d σ x, d σ x⟫ + w x * v σ x * v σ x) + (⟪d τ x, d τ x⟫ + w x * v τ x * v τ x)) -
          (⟪γ x, d σ x⟫ + (v τ x * α x + (w x + ρ x) * v σ x) * v σ x) ∂μ := by
      rw [integral_sub j2 j3, integral_add (j1 σ) (j1 τ), integral_add (i1 σ) (i2 σ),
        integral_add (i1 τ) (i2 τ), integral_add i3 i4, ← L2.inner_def γ, heq, neg_add_cancel,
        sub_zero]
    rw [h1]
    refine integral_mono_ae (j2.sub j3) (((hq σ).add (hq τ)).integrable_mul hG) ?_
    filter_upwards [hσ, hτ, hone] with x h2 h3 h4
    have h5 := le_mul_of_gauge (a := α x) (r := ρ x) (e := ‖γ x‖ * ‖γ x‖) (c := w x) h4
      (mul_self_nonneg _)
    refine le_trans (le_of_eq ?_) h5
    simp only [h2, h3, real_inner_smul_left, real_inner_smul_right, inner_neg_neg]
    rw [real_inner_self_eq_norm_mul_norm]
    linear_combination (‖γ x‖ * ‖γ x‖) * h4
  have h1 : ‖σ‖ ^ 2 + ‖τ‖ ^ 2 ≤ 0 := by
    have h2 : (C : ℝ) ^ 3 ≤ (1 + C) ^ 5 := (pow_le_pow_left₀ hC (by linarith) 3).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h3 : (δ : ℝ) * (32 * (1 + C) ^ 5) ≤ 1 := mod_cast hδ
    have h4 : 4 * (δ * (C : ℝ) ^ 3) ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 δ.coe_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right h4 (add_nonneg (sq_nonneg ‖σ‖) (sq_nonneg ‖τ‖))]
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ‖τ‖]) (sq_nonneg _))),
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ‖σ‖]) (sq_nonneg _)))⟩

end IsGapped

end FurtherProofs.MonopoleKnot
