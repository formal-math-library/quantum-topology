/-
Complex gauge transformations given by one function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexGauge

/-!
# Steps of complex gauge transformations

Let `f` be a function with small imaginary values and `c` the square root of `1 + σ ‖f‖²`.  For
`σ = 1` the complex quaternion `c + f √-1` has determinant one.  It moves the coefficient of the
Kähler form in the self-dual curvature by the Laplacian of `f`, up to terms of second order.  For
`σ = -1` the unit quaternion `c + f` is a gauge transformation, and it adds a form whose divergence
is the negative Laplacian of `f`, up to terms of second order.

## Main results

* `FurtherProofs.PropertyP.norm_complexShift_root_le`: the form which the hermitian
  transformation adds to the connection.
* `FurtherProofs.PropertyP.exists_selfDualForm_root_eq`: the hermitian transformation.
* `FurtherProofs.PropertyP.exists_selfDualForm_unit_eq`: the unitary transformation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {B : Fin 4 → M → ℍ[ℝ]} {x : M}

/-- The covariant derivative of a real function. -/
theorem covDeriv_smul_one {c : M → ℝ} (hc : MDifferentiableAt I 𝓘(ℝ) c x) (i : Fin 4) :
    covDeriv e B (fun y => c y • (1 : ℍ[ℝ])) i x = frameDeriv e i c x • 1 := by
  rw [covDeriv_fun_smul B hc mdifferentiableAt_const, covDeriv, frameDeriv_fun_const,
    Ring.lie_def, mul_one, one_mul, sub_self, add_zero, smul_zero, zero_add]

/-- The values of the square root of `1 + σ ‖f‖²`. -/
theorem sq_root_mem {c σ : ℝ} {v : ℍ[ℝ]} (h : c ^ 2 = 1 + σ * ‖v‖ ^ 2) (hσ : |σ| ≤ 1)
    (hv : ‖v‖ ≤ 1 / 2) : 3 / 4 ≤ c ^ 2 ∧ c ^ 2 ≤ 5 / 4 := by
  have h1 : ‖v‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg v]
  have h2 := abs_le.1 hσ
  rw [h]
  constructor <;> nlinarith [sq_nonneg ‖v‖]

section Root

variable [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ}
  (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
  {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) {σ : ℝ}
  (hcf : ∀ x, c x ^ 2 = 1 + σ * ‖f x‖ ^ 2)

include hB0 hf hc hcf

omit [IsManifold I ∞ M] in
/-- The derivative of the function `c`. -/
theorem mul_frameDeriv_root (i : Fin 4) (x : M) :
    c x * frameDeriv e i c x = σ * ⟪f x, covDeriv e B f i x⟫ := by
  have hcd := hc.mdifferentiableAt (x := x) (by simp)
  have hfd := hf.mdifferentiableAt (x := x) (by simp)
  have hff : ContMDiff I 𝓘(ℝ) ∞ fun y => ⟪f y, f y⟫ :=
    contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hf hf
  have h1 : (fun y => c y • c y) = fun y => 1 + σ • ⟪f y, f y⟫ := funext fun y => by
    rw [smul_eq_mul, ← sq, hcf, real_inner_self_eq_norm_sq, smul_eq_mul]
  have h2 := frameDeriv_fun_smul e i hcd hcd
  have h3 : MDifferentiableAt I 𝓘(ℝ) (fun y => σ • ⟪f y, f y⟫) x :=
    (hff.mdifferentiableAt (by simp)).const_smul σ
  rw [h1, frameDeriv_fun_add e i mdifferentiableAt_const h3, frameDeriv_fun_const,
    frameDeriv_fun_smul e i mdifferentiableAt_const (hff.mdifferentiableAt (by simp)),
    frameDeriv_fun_const, frameDeriv_fun_inner (hB0 i x) hfd hfd, real_inner_comm] at h2
  simp only [smul_eq_mul] at h2
  linarith

include hB in
/-- The Laplacian of the function `c`. -/
theorem mul_laplacian_root (x : M) :
    c x * ∑ i, (frameDeriv e i (frameDeriv e i c) x + frameDivergence he i x * frameDeriv e i c x) +
      ∑ i, frameDeriv e i c x ^ 2 = σ * (⟪f x, covLaplacian he B f x⟫ + ‖covForm e B f x‖ ^ 2) := by
  have h0 : ‖covForm e B f x‖ ^ 2 = ∑ i, ‖covDeriv e B f i x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have h1 := mul_frameDeriv_root (e := e) hB0 hf hc hcf
  have hcd := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hc
  have hfd := fun i => contMDiff_covDeriv he hB hf i
  have h2 : ∀ i, c x * frameDeriv e i (frameDeriv e i c) x + frameDeriv e i c x ^ 2 =
      σ * (‖covDeriv e B f i x‖ ^ 2 + ⟪f x, covDeriv e B (covDeriv e B f i) i x⟫) := fun i => by
    have h3 := frameDeriv_fun_smul e i (hc.mdifferentiableAt (x := x) (by simp))
      ((hcd i).mdifferentiableAt (by simp))
    have h4 : (fun y => c y • frameDeriv e i c y) = fun y => σ • ⟪f y, covDeriv e B f i y⟫ :=
      funext fun y => h1 i y
    have h5 : ContMDiff I 𝓘(ℝ) ∞ fun y => ⟪f y, covDeriv e B f i y⟫ :=
      contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hf (hfd i)
    rw [h4, frameDeriv_fun_smul e i mdifferentiableAt_const (h5.mdifferentiableAt (by simp)),
      frameDeriv_fun_const, frameDeriv_fun_inner (hB0 i x) (hf.mdifferentiableAt (by simp))
        ((hfd i).mdifferentiableAt (by simp)), real_inner_self_eq_norm_sq] at h3
    simp only [smul_eq_mul, zero_mul, add_zero] at h3
    rw [sq (frameDeriv e i c x)]
    exact h3.symm
  rw [covLaplacian_apply, h0, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_add_right, real_inner_smul_right]
  linear_combination h2 i + frameDivergence he i x * h1 i x

variable (hσ : |σ| ≤ 1) (hfx : ‖f x‖ ≤ 1 / 2)
include hσ hfx

omit [IsManifold I ∞ M] in
/-- The squares of the derivatives of the function `c`. -/
theorem sum_sq_frameDeriv_root_le :
    3 * ∑ i, frameDeriv e i c x ^ 2 ≤ 4 * (‖f x‖ ^ 2 * ‖covForm e B f x‖ ^ 2) := by
  have h1 := (sq_root_mem (hcf x) hσ hfx).1
  have h2 : ∀ i, c x ^ 2 * frameDeriv e i c x ^ 2 ≤ ‖f x‖ ^ 2 * ‖covDeriv e B f i x‖ ^ 2 :=
    fun i => by
      rw [← mul_pow, mul_frameDeriv_root hB0 hf hc hcf, mul_pow, ← mul_pow ‖f x‖]
      have h3 : σ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one σ).2 hσ
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (f x) (covDeriv e B f i x))
        2
      rw [sq_abs] at h4
      nlinarith [sq_nonneg ⟪f x, covDeriv e B f i x⟫]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  have h4 : ‖covForm e B f x‖ ^ 2 = ∑ i, ‖covDeriv e B f i x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← h4] at h3
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (frameDeriv e i c x)]

omit [IsManifold I ∞ M] in
/-- The derivatives of the function `c` are small. -/
theorem norm_covForm_root_le :
    ‖covForm e B (fun y => c y • (1 : ℍ[ℝ])) x‖ ≤ 2 * (‖f x‖ * ‖covForm e B f x‖) := by
  have h1 : ‖covForm e B (fun y => c y • (1 : ℍ[ℝ])) x‖ ^ 2 = ∑ i, frameDeriv e i c x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : covForm e B (fun y => c y • (1 : ℍ[ℝ])) x i = frameDeriv e i c x • 1 :=
      covDeriv_smul_one (hc.mdifferentiableAt (by simp)) i
    rw [h2, norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1]
  nlinarith [sum_sq_frameDeriv_root_le (e := e) hB0 hf hc hcf hσ hfx,
    mul_nonneg (sq_nonneg ‖f x‖) (sq_nonneg ‖covForm e B f x‖)]

include hB in
/-- The Laplacian of the function `c` is small. -/
theorem norm_covLaplacian_root_le (hc0 : 0 ≤ c x) :
    ‖covLaplacian he B (fun y => c y • (1 : ℍ[ℝ])) x‖ ≤
      2 * (‖f x‖ * ‖covLaplacian he B f x‖ + ‖covForm e B f x‖ ^ 2) := by
  have hcd := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hc
  set D := ∑ i, (frameDeriv e i (frameDeriv e i c) x +
    frameDivergence he i x * frameDeriv e i c x) with hD
  have h1 : covLaplacian he B (fun y => c y • (1 : ℍ[ℝ])) x = D • 1 := by
    have h2 : ∀ i, covDeriv e B (fun y => c y • (1 : ℍ[ℝ])) i = fun y => frameDeriv e i c y • 1 :=
      fun i => funext fun y => covDeriv_smul_one (hc.mdifferentiableAt (by simp)) i
    rw [covLaplacian_apply, hD, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, covDeriv_smul_one ((hcd i).mdifferentiableAt (by simp)), add_smul, mul_smul]
  have h2 := mul_laplacian_root (he := he) hB hB0 hf hc hcf x
  have h3 := sum_sq_frameDeriv_root_le (e := e) hB0 hf hc hcf hσ hfx
  have h4 := (sq_root_mem (hcf x) hσ hfx).1
  have h5 : 6 / 7 ≤ c x := by nlinarith
  rw [h1, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  rw [← hD] at h2
  have h6 : |c x * D| ≤ ‖f x‖ * ‖covLaplacian he B f x‖ + 4 / 3 * ‖covForm e B f x‖ ^ 2 := by
    have h7 := abs_le.1 (abs_real_inner_le_norm (f x) (covLaplacian he B f x))
    have h8 : |σ * (⟪f x, covLaplacian he B f x⟫ + ‖covForm e B f x‖ ^ 2)| ≤
        ‖f x‖ * ‖covLaplacian he B f x‖ + ‖covForm e B f x‖ ^ 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (abs_le.2 ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg ‖covForm e B f x‖]
    have h9 : ‖f x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (f x)]
    have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg ‖covForm e B f x‖)
    have h11 := abs_le.1 h8
    have h12 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (frameDeriv e i c x)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg hc0] at h6
  nlinarith [abs_nonneg D, mul_nonneg (norm_nonneg (f x)) (norm_nonneg (covLaplacian he B f x)),
    sq_nonneg ‖covForm e B f x‖]

end Root

/-- The inequality of Cauchy and Schwarz for forms. -/
theorem sum_norm_mul_norm_le (w a : FormSpace) : ∑ i, ‖w i‖ * ‖a i‖ ≤ ‖w‖ * ‖a‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖w i‖) fun i => ‖a i‖
  rwa [← PiLp.norm_eq_of_L2, ← PiLp.norm_eq_of_L2] at h

/-- The terms of lower order in the Laplacian of a complex gauge transformation. -/
theorem norm_sum_mul_le (w a : FormSpace) (v : ℍ[ℝ]) :
    ‖∑ i, (2 * (w i * a i) + w i * w i * v)‖ ≤ 2 * (‖w‖ * ‖a‖) + ‖w‖ ^ 2 * ‖v‖ := by
  have h1 := sum_norm_mul_norm_le w a
  refine (norm_sum_le_of_le _ fun i _ => norm_add_le_of_le (r₁ := 2 * (‖w i‖ * ‖a i‖))
    (r₂ := ‖w i‖ ^ 2 * ‖v‖) ?_ ?_).trans ?_
  · rw [two_mul, two_mul, ← norm_mul]
    exact norm_add_le _ _
  · rw [norm_mul, norm_mul, sq]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2]
    linarith

/-- The estimates of a step at a point. -/
theorem norm_step_le {c v : ℝ} {f φ L P R S γ : ℍ[ℝ]} (hf : f.re = 0) (hc : c ^ 2 = 1 + 1 * ‖f‖ ^ 2)
    (hc0 : 0 ≤ c) (hf2 : ‖f‖ ≤ 1 / 2) (hP : ‖P‖ ≤ 2 * (‖f‖ * ‖L‖ + v ^ 2)) (hR : ‖R‖ ≤ 26 * v ^ 2)
    (hS : ‖S‖ ≤ 16 * v ^ 2) (h : (c • 1 * φ - (L + γ * f + S)) * star f +
      (P + γ * c • 1 + R + f * φ) * star (c • 1 : ℍ[ℝ]) = 0) :
    ‖(c • 1 * φ - (L + γ * f + S)) * star (c • 1 : ℍ[ℝ]) -
        (P + γ * c • 1 + R + f * φ) * star f - (φ - L)‖ ≤
      64 * (‖f‖ * (‖f‖ * ‖φ‖ + ‖L‖) + v ^ 2) ∧ ‖γ‖ ≤ 64 * (‖f‖ * (‖φ‖ + ‖L‖) + v ^ 2) := by
  have hfs : star f = -f := Quaternion.star_eq_neg.2 hf
  have hff : f * f = (1 - c ^ 2) • (1 : ℍ[ℝ]) := by
    rw [hc, one_mul, sub_add_cancel_left, neg_smul, ← neg_eq_iff_eq_neg, ← mul_neg, ← hfs,
      Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← Quaternion.coe_mul_eq_smul, mul_one]
  have hcs : star (c • (1 : ℍ[ℝ])) = c • 1 := by simp
  simp only [hcs, hfs, mul_neg, sub_mul, add_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    mul_assoc, hff] at h ⊢
  have h10 : γ = c • (φ * f - f * φ - (P + R)) - (L + S) * f := by
    rw [add_mul]
    linear_combination (norm := module) h
  have hf0 := norm_nonneg f
  have hφ0 := mul_nonneg hf0 (norm_nonneg φ)
  have hL0 := mul_nonneg hf0 (norm_nonneg L)
  have hc1 : 1 ≤ c := by nlinarith
  have h6 : c ≤ 9 / 8 := by nlinarith
  have hc2 : c ^ 2 - 1 ≤ ‖f‖ * (1 / 2) := by nlinarith
  have hPR : ‖P + R‖ ≤ ‖f‖ * ‖L‖ * 2 + 28 * v ^ 2 := (norm_add_le _ _).trans (by linarith)
  constructor
  · calc _ = ‖(c ^ 2 - 1) • φ - (c - 1) • L - c • S + (P + R) * f + f * φ * f‖ := by
          congr 1
          simp only [add_mul, mul_assoc]
          module
      _ ≤ (c ^ 2 - 1) * ‖φ‖ + (c - 1) * ‖L‖ + c * ‖S‖ + ‖P + R‖ * ‖f‖ + ‖f‖ * ‖φ‖ * ‖f‖ := by
        refine norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le ?_ ?_) ?_)
          (norm_mul _ _).le) (by rw [norm_mul, norm_mul]) <;>
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith)]
      _ ≤ _ := by
        have h12 : (c - 1) * ‖L‖ ≤ ‖f‖ * (1 / 2) * ‖L‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg L)
        have h13 := mul_le_mul h6 hS (norm_nonneg _) (by norm_num)
        have h14 := mul_le_mul hPR hf2 hf0 (by positivity)
        have h15 := mul_nonneg hf0 hφ0
        rw [hc]
        nlinarith
  · rw [h10]
    calc _ ≤ c * (‖φ‖ * ‖f‖ + ‖f‖ * ‖φ‖ + ‖P + R‖) + (‖L‖ + ‖S‖) * ‖f‖ := by
          refine norm_sub_le_of_le ?_ (norm_mul_le_of_le (norm_add_le _ _) le_rfl)
          rw [norm_smul, Real.norm_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le (norm_sub_le_of_le (norm_mul _ _).le
            (norm_mul _ _).le) le_rfl) hc0
      _ ≤ _ := by
        have h11 := mul_le_mul h6 (add_le_add_right hPR (‖φ‖ * ‖f‖ + ‖f‖ * ‖φ‖))
          (by positivity) (by norm_num)
        have h12 := mul_le_mul hS hf2 hf0 (by positivity)
        nlinarith

section Hermitian

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {s : M → ℍ[ℝ]}
  (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
  (h0 : leftCommutator he s x = 0)
  (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
  {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hf0 : ∀ x, (f x).re = 0)
  {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hcf : ∀ x, c x ^ 2 = 1 + 1 * ‖f x‖ ^ 2)
  (hc0 : 0 ≤ c x) (hfx : ‖f x‖ ≤ 1 / 2)

include hs2 hB0 hf hc hcf hc0 hfx

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The form of the transformation is bounded by the derivatives of the function. -/
theorem norm_complexShift_root_le :
    ‖complexShift e s (fun y => c y • (1 : ℍ[ℝ])) f B x‖ ≤ 4 * ‖covForm e B f x‖ := by
  have h1 := norm_covForm_root_le (e := e) hB0 hf hc hcf (by simp) hfx
  have h2 := (sq_root_mem (hcf x) (by simp) hfx).2
  have h3 : c x ≤ 9 / 8 := by nlinarith
  have h4 : ‖covForm e B (fun y => c y • (1 : ℍ[ℝ])) x + formLeft (s x) (covForm e B f x)‖ ≤
      2 * ‖covForm e B f x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_formLeft, norm_eq_one_of_mul_self (hs2 x), one_mul]
    nlinarith [norm_nonneg (covForm e B f x)]
  rw [complexShift, norm_neg]
  refine (norm_complexRight_le (hs2 x) _ _ _).trans ?_
  rw [Quaternion.norm_star, Quaternion.norm_star, norm_smul, norm_one, mul_one,
    Real.norm_of_nonneg hc0]
  nlinarith [norm_nonneg (f x), norm_nonneg (covForm e B f x), norm_nonneg (covForm e B
    (fun y => c y • (1 : ℍ[ℝ])) x + formLeft (s x) (covForm e B f x))]

include hs h0 hB hf0

/-- **The curvature after a step**: it moves by the Laplacian of the function, up to terms of second
order. -/
theorem exists_selfDualForm_root_eq {φ : ℍ[ℝ]}
    (hφ : selfDualForm (selfDualCurvature he B) x = formLeft (s x) (functionForm φ))
    {w : M → FormSpace} (hw : w = complexShift e s (fun y => c y • (1 : ℍ[ℝ])) f B) :
    ∃ φ', selfDualForm (selfDualCurvature he (B + components w)) x =
        formLeft (s x) (functionForm φ') ∧
      ‖φ' - (φ - covLaplacian he B f x)‖ ≤
        64 * (‖f x‖ * (‖f x‖ * ‖φ‖ + ‖covLaplacian he B f x‖) + ‖covForm e B f x‖ ^ 2) ∧
      ‖covDivergence he B (components w) x‖ ≤
        64 * (‖f x‖ * (‖φ‖ + ‖covLaplacian he B f x‖) + ‖covForm e B f x‖ ^ 2) := by
  have hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => c y • (1 : ℍ[ℝ]) := hc.smul contMDiff_const
  have hws : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w := hw ▸ contMDiff_complexShift hB he hs hp hf
  have hw4 : ‖w x‖ ≤ 4 * ‖covForm e B f x‖ :=
    hw ▸ norm_complexShift_root_le hs2 hB0 hf hc hcf hc0 hfx
  have hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((B + components w) i) := fun i => (hB i).add
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hws)
  have hg : IsComplexGauge e s (B + components w) B (fun y => c y • (1 : ℍ[ℝ])) f := by
    rw [hw]
    refine isComplexGauge_add hs2 hp hf (fun y => ?_) fun y => ?_
    · rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs, hcf, one_mul]
    · rw [Quaternion.inner_def, smul_mul_assoc, one_mul, Quaternion.re_smul, Quaternion.re_star,
        hf0, smul_zero]
  obtain ⟨h1, h2⟩ := hg.selfDualForm_eq hA hB hs hs2 h0 hφ
  have h3 := norm_covForm_root_le (e := e) hB0 hf hc hcf (by simp) hfx
  have h4 := norm_covLaplacian_root_le (he := he) hB hB0 hf hc hcf (by simp) hfx hc0
  have h5 := (sq_root_mem (hcf x) (by simp) hfx).2
  have h6 : c x ≤ 9 / 8 := by nlinarith
  rw [homLaplacian_add hB hp hws, homLaplacian_add hB hf hws] at h1 h2
  set P := covLaplacian he B (fun y => c y • (1 : ℍ[ℝ])) x
  set L := covLaplacian he B f x
  set γ := covDivergence he B (components w) x
  set R := ∑ i, (2 * (w x i * covDeriv e B (fun y => c y • (1 : ℍ[ℝ])) i x) +
    w x i * w x i * c x • 1)
  set S := ∑ i, (2 * (w x i * covDeriv e B f i x) + w x i * w x i * f x)
  set v := ‖covForm e B f x‖
  have hv0 : 0 ≤ v := norm_nonneg _
  have h7 : ‖w x‖ ^ 2 ≤ 16 * v ^ 2 := by nlinarith [norm_nonneg (w x)]
  have h8 : ‖w x‖ * v ≤ 4 * v ^ 2 := by nlinarith
  have h9 : ‖covForm e B (fun y => c y • (1 : ℍ[ℝ])) x‖ ≤ v := h3.trans (by nlinarith)
  have hS : ‖S‖ ≤ 16 * v ^ 2 := (norm_sum_mul_le (w x) (covForm e B f x) (f x)).trans (by
    nlinarith [mul_le_mul h7 hfx (norm_nonneg _) (by positivity)])
  have hR : ‖R‖ ≤ 26 * v ^ 2 :=
    (norm_sum_mul_le (w x) (covForm e B (fun y => c y • (1 : ℍ[ℝ])) x) (c x • 1)).trans (by
      rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hc0]
      nlinarith [mul_le_mul_of_nonneg_left h9 (norm_nonneg (w x)),
        mul_le_mul h7 h6 hc0 (by positivity)])
  obtain ⟨h10, h11⟩ := norm_step_le (hf0 x) (hcf x) hc0 hfx h4 hR hS h2
  exact ⟨_, h1, h10, h11⟩

end Hermitian

/-- Unit quaternions with a small imaginary part. -/
theorem norm_smul_one_add {c : ℝ} {f : ℍ[ℝ]} (hf : f.re = 0) (hc : c ^ 2 = 1 + -1 * ‖f‖ ^ 2) :
    ‖c • (1 : ℍ[ℝ]) + f‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  have h1 : ⟪c • (1 : ℍ[ℝ]), f⟫ = 0 := by
    rw [Quaternion.inner_def, smul_mul_assoc, one_mul, Quaternion.re_smul, Quaternion.re_star, hf,
      smul_zero]
  rw [norm_add_sq_real, h1, norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs, hc]
  ring

/-- Unit quaternions with a small imaginary part are close to the identity. -/
theorem norm_smul_one_add_sub_le {c : ℝ} {f : ℍ[ℝ]} (hc : c ^ 2 = 1 + -1 * ‖f‖ ^ 2) (hc0 : 0 ≤ c)
    (hf : ‖f‖ ≤ 1 / 2) : ‖c • (1 : ℍ[ℝ]) + f - 1‖ ≤ 2 * ‖f‖ := by
  have h1 : c • (1 : ℍ[ℝ]) + f - 1 = f - (1 - c) • 1 := by
    rw [sub_smul, one_smul]
    abel
  rw [h1, two_mul]
  refine norm_sub_le_of_le le_rfl ?_
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by nlinarith [norm_nonneg f])]
  nlinarith [norm_nonneg f]

section Unitary

/-- The Laplacian of a sum. -/
theorem covLaplacian_add [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ}
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) {f g : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (x : M) :
    covLaplacian he B (f + g) x = covLaplacian he B f x + covLaplacian he B g x := by
  have h1 : ∀ i, covDeriv e B (f + g) i = fun y => covDeriv e B f i y + covDeriv e B g i y :=
    fun i => funext fun y => covDeriv_fun_add B (hf.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) i
  rw [covLaplacian_apply, covLaplacian_apply, covLaplacian_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, covDeriv_fun_add B ((contMDiff_covDeriv he hB hf i).mdifferentiableAt (by simp))
    ((contMDiff_covDeriv he hB hg i).mdifferentiableAt (by simp)), smul_add]
  abel

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {s : M → ℍ[ℝ]}
  (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
  (h0 : leftCommutator he s x = 0)
  (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
  {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hf0 : ∀ x, (f x).re = 0)
  {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hcf : ∀ x, c x ^ 2 = 1 + -1 * ‖f x‖ ^ 2)
  (hc0 : 0 ≤ c x) (hfx : ‖f x‖ ≤ 1 / 2)

include hs hs2 h0 hB hB0 hf hf0 hc hcf hc0 hfx

/-- **The curvature and the divergence after a unitary step.** -/
theorem exists_selfDualForm_unit_eq {φ : ℍ[ℝ]}
    (hφ : selfDualForm (selfDualCurvature he B) x = formLeft (s x) (functionForm φ))
    {w : M → FormSpace} (hw : w = complexShift e s ((fun y => c y • (1 : ℍ[ℝ])) + f) 0 B) :
    ∃ φ', selfDualForm (selfDualCurvature he (B + components w)) x =
        formLeft (s x) (functionForm φ') ∧ ‖φ'‖ = ‖φ‖ ∧ ‖w x‖ ≤ 2 * ‖covForm e B f x‖ ∧
      ‖covDivergence he B (components w) x + covLaplacian he B f x‖ ≤
        64 * (‖f x‖ * ‖covLaplacian he B f x‖ + ‖covForm e B f x‖ ^ 2) := by
  have hp1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => c y • (1 : ℍ[ℝ]) := hc.smul contMDiff_const
  set p := (fun y => c y • (1 : ℍ[ℝ])) + f with hpdef
  have hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p := hp1.add hf
  have hz : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : M → ℍ[ℝ]) := contMDiff_const
  have hws : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w := hw ▸ contMDiff_complexShift hB he hs hp hz
  have hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((B + components w) i) := fun i => (hB i).add
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hws)
  have hpn : ∀ y, ‖p y‖ = 1 := fun y => norm_smul_one_add (hf0 y) (hcf y)
  have hg : IsComplexGauge e s (B + components w) B p 0 := by
    rw [hw]
    refine isComplexGauge_add hs2 hp hz (fun y => ?_) fun y => ?_
    · rw [hpn, one_pow, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero]
    · rw [Pi.zero_apply, inner_zero_right]
  obtain ⟨h1, h2⟩ := hg.selfDualForm_eq hA hB hs hs2 h0 hφ
  have h3 := norm_covForm_root_le (e := e) hB0 hf hc hcf (by simp) hfx
  have h4 := norm_covLaplacian_root_le (he := he) hB hB0 hf hc hcf (by simp) hfx hc0
  rw [homLaplacian_add hB hp hws, covLaplacian_add hB hp1 hf] at h2
  have hz0 : ∀ i, homDeriv e (B + components w) B 0 i = 0 := fun i => funext fun y => by
    rw [homDeriv_apply, Pi.zero_apply, mul_zero, zero_mul, sub_zero, add_zero]
    exact frameDeriv_fun_const e i (0 : ℍ[ℝ]) y
  have hz1 : homLaplacian he (B + components w) B 0 x = 0 := by
    simp [homLaplacian, hz0]
  have hz2 : covForm e B 0 = 0 := funext fun y => by
    ext i : 1
    rw [covForm_apply, Pi.zero_apply, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero]
    exact frameDeriv_fun_const e i (0 : ℍ[ℝ]) y
  have h5 : ‖covForm e B p x‖ ≤ 2 * ‖covForm e B f x‖ := by
    rw [hpdef, covForm_add B hp1 hf]
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg (covForm e B f x)]
  have h6 : ‖w x‖ ≤ 2 * ‖covForm e B f x‖ := by
    refine le_trans ?_ h5
    rw [hw, complexShift, norm_neg, hz2]
    refine (norm_complexRight_le (hs2 x) _ _ _).trans_eq ?_
    simp only [Pi.zero_apply, star_zero, norm_zero, map_zero, add_zero, Quaternion.norm_star, hpn,
      one_mul]
  simp only [Pi.zero_apply, hz1, star_zero, mul_zero, zero_mul, sub_zero, add_zero] at h1 h2
  refine ⟨_, h1, by rw [norm_mul, norm_mul, Quaternion.norm_star, hpn, one_mul, mul_one], h6, ?_⟩
  set P := covLaplacian he B (fun y => c y • (1 : ℍ[ℝ])) x
  set L := covLaplacian he B f x
  set γ := covDivergence he B (components w) x
  set S := ∑ i, (2 * (w x i * covDeriv e B p i x) + w x i * w x i * p x)
  set v := ‖covForm e B f x‖
  have hv0 : 0 ≤ v := norm_nonneg _
  have hS : ‖S‖ ≤ 12 * v ^ 2 := (norm_sum_mul_le (w x) (covForm e B p x) (p x)).trans (by
    rw [hpn, mul_one]
    nlinarith [mul_le_mul h6 h5 (norm_nonneg _) (by positivity), norm_nonneg (w x)])
  have hpp : p x * star (p x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hpn, one_mul,
      Quaternion.coe_one]
  have h7 : γ + L = L * (1 - star (p x)) - (P + S) * star (p x) := by
    simp only [add_mul, mul_assoc, hpp, mul_one] at h2
    simp only [add_mul, mul_sub, mul_one]
    linear_combination (norm := module) h2
  have hf0' := norm_nonneg (f x)
  have h8 : ‖1 - star (p x)‖ ≤ 2 * ‖f x‖ := by
    rw [← Quaternion.norm_star, star_sub, star_one, star_star, norm_sub_rev]
    exact norm_smul_one_add_sub_le (hcf x) hc0 hfx
  rw [h7]
  calc _ ≤ ‖L‖ * (2 * ‖f x‖) + (2 * (‖f x‖ * ‖L‖ + v ^ 2) + 12 * v ^ 2) * 1 :=
        norm_sub_le_of_le (norm_mul_le_of_le le_rfl h8) (norm_mul_le_of_le
          (norm_add_le_of_le h4 hS) (by rw [Quaternion.norm_star, hpn]))
    _ ≤ _ := by nlinarith [mul_nonneg hf0' (norm_nonneg L)]

end Unitary

end FurtherProofs.PropertyP
