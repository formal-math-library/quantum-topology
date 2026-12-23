/-
The Laplacian of real functions on a framed manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian

/-!
# The Laplacian of real functions

The square of the norm of a function with values in the quaternions and its smoothed norm satisfy
the identity of Bochner and the inequality of Kato, for the Laplacian of any connection.

## Main definition

* `FurtherProofs.PropertyP.laplacian he u`: the Laplacian of a real function.

## Main results

* `FurtherProofs.PropertyP.integral_mul_laplacian_comm`: the formula of Green.
* `FurtherProofs.PropertyP.laplacian_norm_sq`: the identity of Bochner.
* `FurtherProofs.PropertyP.neg_norm_le_laplacian`: the inequality of Kato.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The Laplacian of a real function for the metric of the frame. -/
def laplacian (he : IsLocalFrameOn I E ∞ e univ) (u : M → ℝ) (x : M) : ℝ :=
  ∑ i, (frameDeriv e i (frameDeriv e i u) x + frameDivergence he i x * frameDeriv e i u x)

omit [IsManifold I ∞ M] [Fintype ι] in
/-- The derivative of a function of a function. -/
private theorem frameDeriv_comp_real {G : ℝ → ℝ} {g : M → ℝ} {x : M} {d : ℝ} (i : ι)
    (hG : HasDerivAt G d (g x)) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    frameDeriv e i (fun z => G (g z)) x = d * frameDeriv e i g x := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.2 hG.hasFDerivAt).comp x hg.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h).trans ?_
  show (frameDeriv e i g x : ℝ) • d = _
  exact mul_comm _ _

/-- The Laplacian of a function of a function. -/
theorem laplacian_comp {G : ℝ → ℝ} {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hG : ∀ z, ContDiffAt ℝ ∞ G (g z)) (x : M) : laplacian he (fun z => G (g z)) x =
      deriv (deriv G) (g x) * ∑ i, frameDeriv e i g x ^ 2 + deriv G (g x) * laplacian he g x := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG' : ∀ z, ContDiffAt ℝ ∞ (deriv G) (g z) := fun z => by
    have h : deriv G = fun y => fderiv ℝ G y 1 := rfl
    rw [h]
    exact ((hG z).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have h1 : ∀ i, frameDeriv e i (fun z => G (g z)) = fun z => deriv G (g z) * frameDeriv e i g z :=
    fun i => funext fun z => frameDeriv_comp_real i ((hG z).differentiableAt hd).hasDerivAt
      (hg.mdifferentiableAt hd)
  have hs : ContMDiff I 𝓘(ℝ) ∞ fun z => deriv G (g z) := fun z =>
    (hG' z).contMDiffAt.comp z (hg z)
  rw [laplacian, laplacian, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, frameDeriv_fun_mul e i (hs.mdifferentiableAt hd)
    ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg).mdifferentiableAt hd),
    frameDeriv_comp_real i ((hG' x).differentiableAt hd).hasDerivAt (hg.mdifferentiableAt hd)]
  ring

/-- **The identity of Bochner** for the square of the norm of a function. -/
theorem laplacian_norm_sq {A : ι → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (x : M) :
    laplacian he (fun y => ‖f y‖ ^ 2) x =
      2 * ∑ i, ‖covDeriv e A f i x‖ ^ 2 + 2 * ⟪f x, covLaplacian he A f x⟫ := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hp := fun i => (contMDiff_covDeriv he hA hf i).mdifferentiableAt (x := x) hd
  have h1 : ∀ i, frameDeriv e i (fun y => ‖f y‖ ^ 2) = fun y => 2 * ⟪f y, covDeriv e A f i y⟫ :=
    fun i => funext fun y => by
      simp only [← real_inner_self_eq_norm_sq]
      rw [frameDeriv_fun_inner (hA0 i y) (hf.mdifferentiableAt hd) (hf.mdifferentiableAt hd),
        real_inner_comm (f y)]
      ring
  have h2 : ∀ i, frameDeriv e i (fun y => 2 * ⟪f y, covDeriv e A f i y⟫) x =
      2 * (‖covDeriv e A f i x‖ ^ 2 + ⟪f x, covDeriv e A (covDeriv e A f i) i x⟫) := fun i => by
    refine (frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (((contMDiff_bilin (innerSL ℝ) hf (contMDiff_covDeriv he hA hf i)).mdifferentiableAt
        (x := x) hd))).trans ?_
    have h3 := frameDeriv_fun_inner (e := e) (hA0 i x) (hf.mdifferentiableAt hd) (hp i)
    rw [real_inner_self_eq_norm_sq] at h3
    exact congrArg (2 * ·) h3
  simp only [laplacian, h1, h2, covLaplacian_apply, inner_sum, inner_add_right, inner_smul_right,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [IsManifold I ∞ M] in
/-- The smoothed norm of a smooth function is smooth. -/
theorem contMDiff_sqrt_norm_sq {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {δ : ℝ}
    (hδ : 0 < δ) : ContMDiff I 𝓘(ℝ) ∞ fun y => √(‖f y‖ ^ 2 + δ ^ 2) := fun y =>
  (Real.contDiffAt_sqrt (by positivity : ‖f y‖ ^ 2 + δ ^ 2 ≠ 0)).contMDiffAt.comp y
    ((((contDiff_norm_sq ℝ).comp_contMDiff hf).add contMDiff_const) y)

/-- **The inequality of Kato**: the smoothed norm of a function is nearly subharmonic where its
Laplacian for the connection is small. -/
theorem neg_norm_le_laplacian {A : ι → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {δ : ℝ}
    (hδ : 0 < δ) (x : M) :
    -‖covLaplacian he A f x‖ ≤ laplacian he (fun y => √(‖f y‖ ^ 2 + δ ^ 2)) x := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ : M → ℝ := fun y => √(‖f y‖ ^ 2 + δ ^ 2) with hφ
  have hpos : ∀ y, 0 < ‖f y‖ ^ 2 + δ ^ 2 := fun y => by positivity
  have hφ0 : ∀ y, 0 < φ y := fun y => Real.sqrt_pos.2 (hpos y)
  have hsq : ∀ y, φ y ^ 2 = ‖f y‖ ^ 2 + δ ^ 2 := fun y => Real.sq_sqrt (hpos y).le
  have hle : ‖f x‖ ≤ φ x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hf2 : ContMDiff I 𝓘(ℝ) ∞ fun y => ‖f y‖ ^ 2 := (contDiff_norm_sq ℝ).comp_contMDiff hf
  have hφs : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_sqrt_norm_sq hf hδ
  have h1 : laplacian he (fun y => φ y ^ 2) x = 2 * ∑ i, ‖covDeriv e A f i x‖ ^ 2 +
      2 * ⟪f x, covLaplacian he A f x⟫ := by
    rw [← laplacian_norm_sq hA hA0 hf]
    simp only [hsq]
    refine (laplacian_comp (G := fun t => t + δ ^ 2) hf2 (fun z => by fun_prop) x).trans ?_
    simp
  have h2 := laplacian_comp (he := he) (G := fun t => t ^ 2) hφs (fun z => by fun_prop) x
  have h3 : ∀ i, frameDeriv e i φ x ^ 2 ≤ ‖covDeriv e A f i x‖ ^ 2 := fun i => by
    have h4 : frameDeriv e i (fun y => φ y ^ 2) x = 2 * φ x * frameDeriv e i φ x :=
      frameDeriv_comp_real i (by simpa using hasDerivAt_pow 2 (φ x)) (hφs.mdifferentiableAt hd)
    have h5 : frameDeriv e i (fun y => φ y ^ 2) x = 2 * ⟪f x, covDeriv e A f i x⟫ := by
      simp only [hsq]
      rw [frameDeriv_fun_add e i (hf2.mdifferentiableAt hd) (contMDiff_const.mdifferentiableAt hd),
        frameDeriv_fun_const, add_zero]
      simp only [← real_inner_self_eq_norm_sq]
      rw [frameDeriv_fun_inner (hA0 i x) (hf.mdifferentiableAt hd) (hf.mdifferentiableAt hd),
        real_inner_comm (f x)]
      ring
    have h6 : |φ x * frameDeriv e i φ x| ≤ φ x * ‖covDeriv e A f i x‖ := by
      rw [show φ x * frameDeriv e i φ x = ⟪f x, covDeriv e A f i x⟫ by linarith]
      exact (abs_real_inner_le_norm _ _).trans (by gcongr)
    rw [abs_mul, abs_of_pos (hφ0 x)] at h6
    exact sq_le_sq.2 ((le_of_mul_le_mul_left h6 (hφ0 x)).trans (le_abs_self _))
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  have h8 : -(φ x * ‖covLaplacian he A f x‖) ≤ ⟪f x, covLaplacian he A f x⟫ :=
    (neg_le_neg (by gcongr)).trans ((neg_le_neg (abs_real_inner_le_norm _ _)).trans (neg_abs_le _))
  have h9 : deriv (deriv fun t : ℝ => t ^ 2) (φ x) = 2 ∧ deriv (fun t : ℝ => t ^ 2) (φ x) =
      2 * φ x := by
    have h10 : (deriv fun t : ℝ => t ^ 2) = fun t => 2 * t := by ext t; simp
    rw [h10]
    simp
  rw [h1, h9.1, h9.2] at h2
  refine le_of_mul_le_mul_left (a := φ x) ?_ (hφ0 x)
  linarith

/-- Functions which agree near a point have the same derivatives there. -/
theorem laplacian_congr {u v : M → ℝ} {x : M} (h : u =ᶠ[𝓝 x] v) :
    laplacian he u x = laplacian he v x := by
  have h1 : ∀ i, frameDeriv e i u =ᶠ[𝓝 x] frameDeriv e i v := fun i =>
    (eventually_eventuallyEq_nhds.2 h).mono fun z hz => DFunLike.congr_fun hz.mfderiv_eq (e i z)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h1 i).self_of_nhds]
  exact congrArg (· + _) (DFunLike.congr_fun (h1 i).mfderiv_eq (e i x))

/-- The Laplacian of a function vanishes off its support. -/
theorem laplacian_eq_zero_of_notMem_tsupport {v : M → ℝ} {x : M} (hx : x ∉ tsupport v) :
    laplacian he v x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : tsupport (frameDeriv e i v) ⊆ tsupport v := closure_minimal (fun y hy =>
    by_contra fun h => hy (frameDeriv_eq_zero_of_notMem_tsupport e i h)) (isClosed_tsupport v)
  rw [frameDeriv_eq_zero_of_notMem_tsupport e i hx, mul_zero, add_zero,
    frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hx (h h')]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]

theorem continuous_laplacian {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    Continuous (laplacian he u) :=
  continuous_finsetSum _ fun i _ => by
    have hei := contMDiff_totalSpace_of_isLocalFrameOn he i
    exact (contMDiff_frameDeriv hei (contMDiff_frameDeriv hei hu)).continuous.add
      ((continuous_frameDivergence he i).mul (contMDiff_frameDeriv hei hu).continuous)

/-- **The formula of Green.** -/
theorem integral_mul_laplacian_comm [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [SigmaCompactSpace M] {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hvc : HasCompactSupport v) :
    ∫ x, v x * laplacian he u x ∂frameVolume e = ∫ x, u x * laplacian he v x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hei := fun i => contMDiff_totalSpace_of_isLocalFrameOn he i
  have hu' := fun i => contMDiff_frameDeriv (hei i) hu
  have hv' := fun i => contMDiff_frameDeriv (hei i) hv
  have i1 : Integrable (fun x => v x * laplacian he u x) (frameVolume e) :=
    (hv.continuous.mul (continuous_laplacian hu)).integrable_of_hasCompactSupport hvc.mul_right
  have i2 : Integrable (fun x => u x * laplacian he v x) (frameVolume e) :=
    (hu.continuous.mul (continuous_laplacian hv)).integrable_of_hasCompactSupport
      (hvc.mono' fun x hx => by_contra fun h => hx (by
        simp [laplacian_eq_zero_of_notMem_tsupport h]))
  set w : ι → M → ℝ := fun i x => v x * frameDeriv e i u x - u x * frameDeriv e i v x
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (w i) := fun i => (hv.mul (hu' i)).sub (hu.mul (hv' i))
  have h2 : ∀ i, HasCompactSupport (w i) := fun i => hvc.mono' fun x hx => by_contra fun h => hx (by
    simp [w, image_eq_zero_of_notMem_tsupport h, frameDeriv_eq_zero_of_notMem_tsupport e i h])
  have h3 : ∀ x, v x * laplacian he u x - u x * laplacian he v x =
      ∑ i, (frameDeriv e i (w i) x + frameDivergence he i x • w i x) := fun x => by
    rw [laplacian, laplacian, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 := frameDeriv_fun_add e i (g := fun y => u y * frameDeriv e i v y)
      ((h1 i).mdifferentiableAt (x := x) hd) ((hu.mul (hv' i)).mdifferentiableAt hd)
    have h5 := frameDeriv_fun_mul e i (hv.mdifferentiableAt (x := x) hd)
      ((hu' i).mdifferentiableAt hd)
    have h6 := frameDeriv_fun_mul e i (hu.mdifferentiableAt (x := x) hd)
      ((hv' i).mdifferentiableAt hd)
    simp only [w, sub_add_cancel] at h4
    simp only [w, smul_eq_mul]
    linear_combination h4 - h5 + h6
  have h4 : ∀ i, Integrable (fun x => frameDeriv e i (w i) x + frameDivergence he i x • w i x)
      (frameVolume e) := fun i => ((contMDiff_frameDeriv (hei i) (h1 i)).continuous.add
    ((continuous_frameDivergence he i).smul (h1 i).continuous)).integrable_of_hasCompactSupport
      ((h2 i).mono' fun x hx => by_contra fun h => hx (by
        simp [image_eq_zero_of_notMem_tsupport h, frameDeriv_eq_zero_of_notMem_tsupport e i h]))
  rw [← sub_eq_zero, ← integral_sub i1 i2, integral_congr_ae (ae_of_all _ h3),
    integral_finsetSum _ fun i _ => h4 i]
  exact Finset.sum_eq_zero fun i _ =>
    integral_frameDeriv_add_frameDivergence_smul he i ((h1 i).of_le (by simp)) (h2 i)

end FurtherProofs.PropertyP
