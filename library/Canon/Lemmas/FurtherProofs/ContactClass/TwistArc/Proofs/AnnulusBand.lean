/-
The band about the core of an embedded annulus.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# The band about the core of an embedded annulus

An embedding of the annulus of radii `1 / 2` and `3` in a surface gives a band about the image of
the circle of radius `3 / 2`.

## Main definitions and results

* `FurtherProofs.ContactClass.annulusPoint`: the band in the plane.
* `FurtherProofs.ContactClass.isAnnularBand_annulus`: the band in the surface.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The radius of the circle at the height `s`. -/
def annulusRadius (s : ℝ) : ℝ := 3 / 2 + s / √(3 + s ^ 2)

/-- The radius grows with the height. -/
theorem hasDerivAt_annulusRadius (s : ℝ) :
    HasDerivAt annulusRadius (3 / ((3 + s ^ 2) * √(3 + s ^ 2))) s := by
  have h0 : 0 < 3 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => √(3 + s ^ 2)) (s / √(3 + s ^ 2)) s := by
    have h2 : HasDerivAt (fun s : ℝ => 3 + s ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add 3
    refine (h2.sqrt h0.ne').congr_deriv ?_
    field_simp
  refine (((hasDerivAt_id s).div h1 (Real.sqrt_pos.2 h0).ne').const_add (3 / 2)).congr_deriv ?_
  have h3 := Real.sq_sqrt h0.le
  have h4 := Real.sqrt_pos.2 h0
  simp only [id]
  field_simp
  rw [h3]
  ring

/-- The radius lies between `1 / 2` and `5 / 2`. -/
theorem annulusRadius_mem (s : ℝ) : 1 / 2 < annulusRadius s ∧ annulusRadius s < 5 / 2 := by
  have h0 : |s / √(3 + s ^ 2)| < 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  rw [abs_lt] at h0
  constructor <;> unfold annulusRadius <;> linarith [h0.1, h0.2]

/-- The radius is a strictly increasing function of the height. -/
theorem strictMono_annulusRadius : StrictMono annulusRadius :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_annulusRadius s).deriv]
    positivity

/-- The point at the angle of `q.1` turns and the height `q.2` in the annulus. -/
def annulusPoint (q : ℝ × ℝ) : ℂ :=
  (annulusRadius q.2 : ℂ) * Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I)

/-- The length of a point of the annulus is its radius. -/
theorem norm_annulusPoint (q : ℝ × ℝ) : ‖annulusPoint q‖ = annulusRadius q.2 := by
  rw [annulusPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [annulusRadius_mem q.2])]

/-- The band stays in the annulus of radii `1 / 2` and `3`. -/
theorem annulusPoint_mem (q : ℝ × ℝ) : 1 / 2 < ‖annulusPoint q‖ ∧ ‖annulusPoint q‖ < 3 := by
  have := annulusRadius_mem q.2
  rw [norm_annulusPoint]
  constructor <;> linarith

/-- The points of the annulus depend smoothly on turn and height. -/
theorem contDiff_annulusPoint : ContDiff ℝ ∞ annulusPoint := by
  have h : ContDiff ℝ ∞ annulusRadius :=
    contDiff_const.add (contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      fun s => by simp only [id]; positivity) fun s => (Real.sqrt_pos.2 (by positivity)).ne')
  exact (Complex.ofRealCLM.contDiff.comp (h.comp contDiff_snd)).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp

/-- The angle of a point of the annulus has period one turn. -/
theorem annulusPoint_add_one (t s : ℝ) : annulusPoint (t + 1, s) = annulusPoint (t, s) := by
  simp only [annulusPoint]
  rw [show ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
    (2 * Real.pi * t : ℝ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_periodic]

/-- Points of the annulus with one image have one height and turns that differ by an integer. -/
theorem eq_of_annulusPoint_eq {p q : ℝ × ℝ} (h : annulusPoint p = annulusPoint q) :
    p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  have h2 : p.2 = q.2 := strictMono_annulusRadius.injective (by
    rw [← norm_annulusPoint, h, norm_annulusPoint])
  refine ⟨h2, ?_⟩
  simp only [annulusPoint] at h
  rw [h2] at h
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2
    (by linarith [annulusRadius_mem q.2] : annulusRadius q.2 ≠ 0)) h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨-m, ?_⟩
  have h4 : ((2 * Real.pi * p.1 : ℝ) : ℂ) = ((2 * Real.pi * q.1 + m * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hm.trans ?_)
    push_cast
    ring
  have h5 := Complex.ofReal_injective h4
  push_cast
  nlinarith [Real.pi_pos]

/-- The differential of the points of the annulus is injective. -/
theorem injective_fderiv_annulusPoint (q : ℝ × ℝ) : Injective (fderiv ℝ annulusPoint q) := by
  have hd := (contDiff_annulusPoint.differentiable (by simp) q).hasFDerivAt
  set E := Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I) with hE
  have h1 : fderiv ℝ annulusPoint q (1, 0) =
      annulusRadius q.2 * (E * (2 * Real.pi * Complex.I)) := by
    have h2 : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))
        (E * (2 * Real.pi * Complex.I)) q.1 := by
      have h4 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ)) ((2 * Real.pi : ℝ) : ℂ)
          q.1 := by
        simpa using ((hasDerivAt_id q.1).const_mul (2 * Real.pi)).ofReal_comp
      refine (h4.mul_const Complex.I).cexp.congr_deriv ?_
      rw [hE, Complex.ofReal_mul 2 Real.pi, Complex.ofReal_ofNat]
    have h5 : HasDerivAt (annulusPoint ∘ fun t : ℝ => (t, q.2))
        (annulusRadius q.2 * (E * (2 * Real.pi * Complex.I))) q.1 :=
      h3.const_mul (annulusRadius q.2 : ℂ)
    exact (hd.comp_hasDerivAt q.1 h2).unique h5
  have h2 : fderiv ℝ annulusPoint q (0, 1) =
      (3 / ((3 + q.2 ^ 2) * √(3 + q.2 ^ 2)) : ℝ) * E := by
    have h3 : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h5 : HasDerivAt (annulusPoint ∘ fun s : ℝ => (q.1, s))
        ((3 / ((3 + q.2 ^ 2) * √(3 + q.2 ^ 2)) : ℝ) * E) q.2 :=
      (hasDerivAt_annulusRadius q.2).ofReal_comp.mul_const E
    exact (hd.comp_hasDerivAt q.2 h3).unique h5
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h3 : fderiv ℝ annulusPoint q p =
      p.1 • fderiv ℝ annulusPoint q (1, 0) + p.2 • fderiv ℝ annulusPoint q (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h3, h1, h2] at hp
  have h4 : E * ((p.2 * (3 / ((3 + q.2 ^ 2) * √(3 + q.2 ^ 2))) : ℝ) +
      (p.1 * annulusRadius q.2 * (2 * Real.pi) : ℝ) * Complex.I) = 0 := by
    rw [← hp]
    simp only [Complex.real_smul]
    push_cast
    ring
  have h5 := (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  have h6 := congrArg Complex.re h5
  have h7 := congrArg Complex.im h5
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at h6 h7
  have h8 : 0 < 3 / ((3 + q.2 ^ 2) * √(3 + q.2 ^ 2)) := by positivity
  have h9 : annulusRadius q.2 * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (by linarith [annulusRadius_mem q.2] : 0 < annulusRadius q.2).ne'
      Real.two_pi_pos.ne'
  rw [mul_assoc] at h7
  exact Prod.ext ((mul_eq_zero.1 h7).resolve_right h9) ((mul_eq_zero.1 h6).resolve_right h8.ne')

/-- The core of the annulus is the circle of radius `3 / 2`. -/
theorem range_annulusPoint_zero :
    range (fun t : ℝ => annulusPoint (t, 0)) = Metric.sphere 0 (3 / 2) := by
  have h0 : annulusRadius 0 = 3 / 2 := by simp [annulusRadius]
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun z hz => ⟨z.arg / (2 * Real.pi), ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_annulusPoint, h0]
  · rw [mem_sphere_zero_iff_norm] at hz
    simp only [annulusPoint]
    rw [h0, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hz, Complex.norm_mul_exp_arg_mul_I]

/-- Beside the circle of radius `3 / 2` the polar coordinates of a capping disc are those of the
annulus. -/
theorem capPolar_turnPolar {σ : ℝ} (hσ : σ ^ 2 = 1) {q : ℝ × ℝ} (hq : 0 < q.2) :
    capPolar σ (Canon.turnPolar q) = annulusPoint (q.1, σ * q.2) := by
  have h1 : (⟨Canon.turnPolar q 0, Canon.turnPolar q 1⟩ : ℂ) =
      (q.2 : ℂ) * Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I) := by
    rw [Canon.turnPolar]
    refine Complex.ext ?_ ?_ <;> simp
  rw [capPolar, h1, Canon.norm_turnPolar, abs_of_pos hq, Complex.ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hq.ne'), annulusPoint, annulusRadius, mul_pow, hσ,
    one_mul, mul_div_assoc]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- **The band about the core of an annulus.** -/
theorem isAnnularBand_annulus {a : ℂ → X}
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ a {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3})
    (hi : InjOn a {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3})
    (hd : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 → Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) a z)) :
    Canon.IsAnnularBand (𝓡 2) fun q => a (annulusPoint q) := by
  have hmem := annulusPoint_mem
  have hopen : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hat : ∀ q, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ a (annulusPoint q) := fun q =>
    ha.contMDiffAt (hopen.mem_nhds (hmem q))
  refine ⟨fun q => (hat q).comp q contDiff_annulusPoint.contMDiff.contMDiffAt,
    fun t s => congrArg a (annulusPoint_add_one t s),
    fun p q h => eq_of_annulusPoint_eq (hi (hmem p) (hmem q) h), fun q => ?_⟩
  have h1 := mfderiv_comp q ((hat q).mdifferentiableAt (by simp))
    (contDiff_annulusPoint.contMDiff.mdifferentiableAt (x := q) (by simp))
  have h2 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => a (annulusPoint q)) q) := by
    rw [show (fun q => a (annulusPoint q)) = a ∘ annulusPoint from rfl, h1, mfderiv_eq_fderiv]
    exact (hd _ (hmem q).1 (hmem q).2).comp (injective_fderiv_annulusPoint q)
  refine ⟨h2, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => a (annulusPoint q)) q).toLinearMap)) (by simp)).1 h2

end FurtherProofs.ContactClass
