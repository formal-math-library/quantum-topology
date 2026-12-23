/-
The model deformation of a cusp of a hyperbolic 3-manifold.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The model deformation of a cusp

A cusp of a complete hyperbolic 3-manifold is the quotient of a horoball about the point at
infinity by a group of horizontal translations `(z, t) ↦ (z + c, t)`. For a complex number `w` the
map `Hyperbolic.cuspDev w` of the upper half-space is a local homeomorphism that intertwines the
translation by `c` with the complex affine map `Z ↦ exp (w c) Z + (exp (w c) - 1) / w`, whose
matrix is `Hyperbolic.cuspHolMatrix w c`. For `w = 0` it is the identity; for `w ≠ 0` it wraps the
upper half-space around the geodesic from `-1 / w` to the point at infinity, which it misses.

* `Hyperbolic.expSlope`: the entire function `(exp x - 1) / x`.
* `Hyperbolic.cuspDev`, `Hyperbolic.mul_cuspDev_z_add_one`, `Hyperbolic.cuspDev_t`: the map and
  its coordinates.
* `Hyperbolic.isLocalHomeomorph_cuspDev`, `Hyperbolic.continuous_uncurry_cuspDev`.
* `Hyperbolic.cuspHolMatrix`, `Hyperbolic.cuspDev_shift`: the affine maps and the equivariance.
* `Hyperbolic.cuspHol`: the resulting homomorphism on a group of horizontal translations.
-/

open Complex ComplexConjugate Matrix Topology

noncomputable section

namespace Hyperbolic

/-! ### The function `(exp x - 1) / x` -/

/-- The entire function `x ↦ (exp x - 1) / x`, with value `1` at `0`. -/
def expSlope (x : ℂ) : ℂ :=
  dslope Complex.exp 0 x

/-- The value of `expSlope` at `0`. -/
theorem expSlope_zero : expSlope 0 = 1 := by
  rw [expSlope, dslope_same, Complex.deriv_exp, Complex.exp_zero]

/-- The defining relation `x * expSlope x = exp x - 1`. -/
theorem mul_expSlope (x : ℂ) : x * expSlope x = Complex.exp x - 1 := by
  have h := sub_smul_dslope Complex.exp 0 x
  rwa [sub_zero, smul_eq_mul, Complex.exp_zero] at h

/-- The function `expSlope` is complex differentiable. -/
theorem differentiable_expSlope : Differentiable ℂ expSlope := by
  have h : DifferentiableOn ℂ (dslope Complex.exp 0) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact differentiableOn_univ.1 h

/-- The function `expSlope` is continuous. -/
theorem continuous_expSlope : Continuous expSlope :=
  differentiable_expSlope.continuous

/-- The function `expSlope` is analytic. -/
theorem analyticAt_expSlope (x : ℂ) : AnalyticAt ℂ expSlope x :=
  differentiable_expSlope.analyticAt x

/-! ### The developing map -/

/-- The developing map of the model deformation of a cusp with parameter `w`: with
`r = √(1 + |w|² t²)`, the point `(z, t)` is sent to the point `(Z, T)` with
`w Z + 1 = exp (w z) / r` and `T = |exp (w z)| t / r`. The formula for `Z` is written without
division by `w`, so that `w = 0` gives the identity. -/
def cuspDev (w : ℂ) (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk
    (p.z * expSlope (w * p.z) / (√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) -
      conj w * (p.t : ℂ) ^ 2 /
        ((√(1 + ‖w‖ ^ 2 * p.t ^ 2) * (1 + √(1 + ‖w‖ ^ 2 * p.t ^ 2)) : ℝ) : ℂ))
    (‖Complex.exp (w * p.z)‖ * p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2))
    (div_pos (mul_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) p.t_pos)
      (Real.sqrt_pos.2 (by positivity)))

/-- The complex coordinate of `cuspDev w p`. -/
theorem cuspDev_z (w : ℂ) (p : UpperHalfSpace) :
    (cuspDev w p).z = p.z * expSlope (w * p.z) / (√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) -
      conj w * (p.t : ℂ) ^ 2 /
        ((√(1 + ‖w‖ ^ 2 * p.t ^ 2) * (1 + √(1 + ‖w‖ ^ 2 * p.t ^ 2)) : ℝ) : ℂ) :=
  rfl

/-- The height of `cuspDev w p`. -/
theorem cuspDev_t (w : ℂ) (p : UpperHalfSpace) :
    (cuspDev w p).t = ‖Complex.exp (w * p.z)‖ * p.t / √(1 + ‖w‖ ^ 2 * p.t ^ 2) :=
  rfl

/-- For `w = 0` the developing map is the identity. -/
theorem cuspDev_zero (p : UpperHalfSpace) : cuspDev 0 p = p := by
  refine UpperHalfSpace.ext ?_ ?_
  · simp [cuspDev_z, expSlope_zero]
  · simp [cuspDev_t]

/-- The complex coordinate `Z` of `cuspDev w p` satisfies `w Z + 1 = exp (w z) / r`. -/
theorem mul_cuspDev_z_add_one (w : ℂ) (p : UpperHalfSpace) :
    w * (cuspDev w p).z + 1 = Complex.exp (w * p.z) / (√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) := by
  rw [cuspDev_z]
  set r : ℝ := √(1 + ‖w‖ ^ 2 * p.t ^ 2) with hr
  have hr1 : 1 ≤ r := by
    rw [hr, Real.one_le_sqrt]
    nlinarith [sq_nonneg (‖w‖ * p.t)]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hr2 : (1 + (r : ℂ)) ≠ 0 := by
    have : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have hsq : (r : ℂ) ^ 2 = 1 + (w * conj w) * (p.t : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : r ^ 2 = 1 + ‖w‖ ^ 2 * p.t ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
  have hE := mul_expSlope (w * p.z)
  push_cast
  field_simp
  linear_combination (1 + (r : ℂ)) * hE + hsq

/-- The developed image misses the vertical line over `-1 / w`: the model deformation is
incomplete for `w ≠ 0`. -/
theorem cuspDev_z_ne {w : ℂ} (hw : w ≠ 0) (p : UpperHalfSpace) : (cuspDev w p).z ≠ -1 / w := by
  intro h
  have h1 := mul_cuspDev_z_add_one w p
  rw [h, mul_div_cancel₀ _ hw, neg_add_cancel] at h1
  have h2 : (√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  exact Complex.exp_ne_zero _ ((div_eq_zero_iff.1 h1.symm).resolve_right
    (Complex.ofReal_ne_zero.2 h2))

/-- The map `(w, p) ↦ cuspDev w p` is continuous. -/
theorem continuous_uncurry_cuspDev :
    Continuous fun q : ℂ × UpperHalfSpace => cuspDev q.1 q.2 := by
  have hz : Continuous fun q : ℂ × UpperHalfSpace => q.2.z :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  have ht : Continuous fun q : ℂ × UpperHalfSpace => q.2.t :=
    (continuous_snd.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  have hw : Continuous fun q : ℂ × UpperHalfSpace => q.1 := continuous_fst
  have hr : Continuous fun q : ℂ × UpperHalfSpace => √(1 + ‖q.1‖ ^ 2 * q.2.t ^ 2) :=
    (continuous_const.add ((hw.norm.pow 2).mul (ht.pow 2))).sqrt
  have hr0 : ∀ q : ℂ × UpperHalfSpace, 0 < √(1 + ‖q.1‖ ^ 2 * q.2.t ^ 2) := fun q =>
    Real.sqrt_pos.2 (by positivity)
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · show Continuous fun q : ℂ × UpperHalfSpace => (cuspDev q.1 q.2).z
    simp only [cuspDev_z]
    refine Continuous.sub (Continuous.div ?_ (Complex.continuous_ofReal.comp hr) fun q =>
      Complex.ofReal_ne_zero.2 (hr0 q).ne') (Continuous.div ?_ ?_ fun q =>
      Complex.ofReal_ne_zero.2 (mul_pos (hr0 q) (by linarith [hr0 q])).ne')
    · exact hz.mul (continuous_expSlope.comp (hw.mul hz))
    · exact (Complex.continuous_conj.comp hw).mul ((Complex.continuous_ofReal.comp ht).pow 2)
    · exact Complex.continuous_ofReal.comp (hr.mul (continuous_const.add hr))
  · show Continuous fun q : ℂ × UpperHalfSpace => (cuspDev q.1 q.2).t
    simp only [cuspDev_t]
    exact Continuous.div ((Complex.continuous_exp.comp (hw.mul hz)).norm.mul ht) hr fun q =>
      (hr0 q).ne'

/-- The map `cuspDev w` is continuous. -/
theorem continuous_cuspDev (w : ℂ) : Continuous (cuspDev w) :=
  continuous_uncurry_cuspDev.comp (Continuous.prodMk continuous_const continuous_id)

/-! ### The developing map is a local homeomorphism -/

/-- The complex exponential is a local homeomorphism. -/
theorem isLocalHomeomorph_cexp : IsLocalHomeomorph Complex.exp :=
  (IsOpen.isOpenEmbedding_subtypeVal isClosed_singleton.1).isLocalHomeomorph.comp
    Complex.isCoveringMap_exp.isLocalHomeomorph

/-- The map `(η, σ) ↦ (exp η, σ)` of `ℂ × ℝ` is a local homeomorphism. -/
theorem isLocalHomeomorph_prodMap_cexp :
    IsLocalHomeomorph fun q : ℂ × ℝ => (Complex.exp q.1, q.2) := by
  intro q
  obtain ⟨e, he, hfe⟩ := isLocalHomeomorph_cexp q.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, Set.mem_univ _⟩, ?_⟩
  funext x
  rw [hfe]
  rfl

/-- The linear homeomorphism `(z, t) ↦ (w z, |w| t)` of `ℂ × ℝ`, for `w ≠ 0`. -/
def cuspLinear (w : ℂ) (hw : w ≠ 0) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (w * q.1, ‖w‖ * q.2)
  invFun q := (q.1 / w, q.2 / ‖w‖)
  left_inv q :=
    Prod.ext (mul_div_cancel_left₀ _ hw) (mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hw))
  right_inv q := Prod.ext (mul_div_cancel₀ _ hw) (mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear `(η, τ) ↦ (η - log (1 + τ²) / 2, τ)` of `ℂ × ℝ`. -/
def cuspShear : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (q.1 - (Real.log (1 + q.2 ^ 2) / 2 : ℝ), q.2)
  invFun q := (q.1 + (Real.log (1 + q.2 ^ 2) / 2 : ℝ), q.2)
  left_inv q := Prod.ext (by
    show q.1 - ((Real.log (1 + q.2 ^ 2) / 2 : ℝ) : ℂ) + ((Real.log (1 + q.2 ^ 2) / 2 : ℝ) : ℂ) = q.1
    exact sub_add_cancel _ _) rfl
  right_inv q := Prod.ext (by
    show q.1 + ((Real.log (1 + q.2 ^ 2) / 2 : ℝ) : ℂ) - ((Real.log (1 + q.2 ^ 2) / 2 : ℝ) : ℂ) = q.1
    exact add_sub_cancel_right _ _) rfl
  continuous_toFun :=
    (continuous_fst.sub (Complex.continuous_ofReal.comp ((Continuous.log (by fun_prop)
      fun q : ℂ × ℝ => by positivity).div_const 2))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.add (Complex.continuous_ofReal.comp ((Continuous.log (by fun_prop)
      fun q : ℂ × ℝ => by positivity).div_const 2))).prodMk continuous_snd

/-- The homeomorphism `(η, τ) ↦ (η, exp (re η) τ)` of `ℂ × ℝ`. -/
def cuspScale : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (q.1, Real.exp q.1.re * q.2)
  invFun q := (q.1, Real.exp (-q.1.re) * q.2)
  left_inv q := Prod.ext rfl (by
    show Real.exp (-q.1.re) * (Real.exp q.1.re * q.2) = q.2
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  right_inv q := Prod.ext rfl (by
    show Real.exp q.1.re * (Real.exp (-q.1.re) * q.2) = q.2
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine homeomorphism `(ζ, s) ↦ ((ζ - 1) / w, s / |w|)` of `ℂ × ℝ`, for `w ≠ 0`. -/
def cuspAffine (w : ℂ) (hw : w ≠ 0) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := ((q.1 - 1) / w, q.2 / ‖w‖)
  invFun q := (w * q.1 + 1, ‖w‖ * q.2)
  left_inv q := Prod.ext (by
    show w * ((q.1 - 1) / w) + 1 = q.1
    rw [mul_div_cancel₀ _ hw, sub_add_cancel]) (mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw))
  right_inv q := Prod.ext (by
    show (w * q.1 + 1 - 1) / w = q.1
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hw])
    (mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hw))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- In the coordinates `(z, t)` the map `cuspDev w`, for `w ≠ 0`, is the composite of the
homeomorphisms `cuspLinear w`, `cuspShear`, `cuspScale`, the local homeomorphism
`(η, σ) ↦ (exp η, σ)` and the homeomorphism `cuspAffine w`. -/
theorem coords_cuspDev {w : ℂ} (hw : w ≠ 0) (p : UpperHalfSpace) :
    UpperHalfSpace.coords (cuspDev w p) =
      cuspAffine w hw ((fun q : ℂ × ℝ => (Complex.exp q.1, q.2))
        (cuspScale (cuspShear (cuspLinear w hw (UpperHalfSpace.coords p))))) := by
  have hr : 0 < √(1 + ‖w‖ ^ 2 * p.t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hlog : Real.exp (Real.log (1 + (‖w‖ * p.t) ^ 2) / 2) = √(1 + ‖w‖ ^ 2 * p.t ^ 2) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (Real.exp_pos _).le, ← Real.exp_add,
      add_halves, Real.exp_log (by positivity)]
    ring
  refine Prod.ext ?_ ?_
  · show (cuspDev w p).z =
      (Complex.exp (w * p.z - (Real.log (1 + (‖w‖ * p.t) ^ 2) / 2 : ℝ)) - 1) / w
    rw [Complex.exp_sub, ← Complex.ofReal_exp, eq_div_iff hw, mul_comm, hlog,
      ← mul_cuspDev_z_add_one]
    ring
  · show (cuspDev w p).t =
      Real.exp (w * p.z - (Real.log (1 + (‖w‖ * p.t) ^ 2) / 2 : ℝ)).re * (‖w‖ * p.t) / ‖w‖
    rw [cuspDev_t, Complex.sub_re, Complex.ofReal_re, Real.exp_sub, hlog, Complex.norm_exp]
    field_simp

/-- The map `cuspDev w` is a local homeomorphism. -/
theorem isLocalHomeomorph_cuspDev (w : ℂ) : IsLocalHomeomorph (cuspDev w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h : cuspDev 0 = id := funext cuspDev_zero
    rw [h]
    exact (Homeomorph.refl UpperHalfSpace).isLocalHomeomorph
  · have h1 : IsLocalHomeomorph (UpperHalfSpace.coords ∘ cuspDev w) := by
      have h2 : UpperHalfSpace.coords ∘ cuspDev w =
          (cuspAffine w hw ∘ (fun q : ℂ × ℝ => (Complex.exp q.1, q.2)) ∘ cuspScale ∘ cuspShear ∘
            cuspLinear w hw) ∘ UpperHalfSpace.coords :=
        funext fun p => coords_cuspDev hw p
      rw [h2]
      exact (((cuspAffine w hw).isLocalHomeomorph.comp (isLocalHomeomorph_prodMap_cexp.comp
        (cuspScale.isLocalHomeomorph.comp (cuspShear.isLocalHomeomorph.comp
          (cuspLinear w hw).isLocalHomeomorph))))).comp
        UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
    exact h1.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph (continuous_cuspDev w)

/-! ### The holonomy -/

/-- The matrix of the complex affine map `Z ↦ exp (w c) Z + (exp (w c) - 1) / w`, which is the
holonomy of the translation by `c` in the model deformation with parameter `w`. For `w = 0` it is
the translation by `c`. -/
def cuspHolMatrix (w c : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  affineMatrix (w * c) (c * expSlope (w * c))

/-- For `w = 0` the holonomy of the translation by `c` is the translation by `c`. -/
theorem cuspHolMatrix_zero_left (c : ℂ) : cuspHolMatrix 0 c = affineMatrix 0 c := by
  rw [cuspHolMatrix, zero_mul, expSlope_zero, mul_one]

/-- The holonomy of the translation by `0` is the identity. -/
theorem cuspHolMatrix_zero_right (w : ℂ) : cuspHolMatrix w 0 = 1 := by
  rw [cuspHolMatrix, mul_zero, zero_mul, affineMatrix_zero_zero]

/-- The holonomy is multiplicative. -/
theorem cuspHolMatrix_add (w c c' : ℂ) :
    cuspHolMatrix w (c + c') = cuspHolMatrix w c * cuspHolMatrix w c' := by
  rw [cuspHolMatrix, cuspHolMatrix, cuspHolMatrix, affineMatrix_mul, mul_add]
  congr 1
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_mul, add_zero, expSlope_zero, mul_one, Complex.exp_zero, one_mul]
    ring
  · apply mul_left_cancel₀ hw
    have h1 := mul_expSlope (w * c + w * c')
    have h2 := mul_expSlope (w * c)
    have h3 := mul_expSlope (w * c')
    rw [Complex.exp_add] at h1
    linear_combination h1 - Complex.exp (w * c) * h3 - h2

/-- The developing map intertwines the translation by `c` with its holonomy. -/
theorem cuspDev_shift (w c : ℂ) (p : UpperHalfSpace) :
    cuspDev w (UpperHalfSpace.mk (p.z + c) p.t p.t_pos) = cuspHolMatrix w c • cuspDev w p := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [cuspHolMatrix, affineMatrix_smul_z]
    rcases eq_or_ne w 0 with rfl | hw
    · simp only [cuspDev_zero, UpperHalfSpace.mk_z, zero_mul, Complex.exp_zero, one_mul,
        expSlope_zero, mul_one]
    · apply mul_left_cancel₀ hw
      have h1 := mul_cuspDev_z_add_one w (UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
      have h2 := mul_cuspDev_z_add_one w p
      have h3 := mul_expSlope (w * c)
      rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, mul_add, Complex.exp_add] at h1
      linear_combination h1 - Complex.exp (w * c) * h2 - h3
  · rw [cuspHolMatrix, affineMatrix_smul_t, cuspDev_t, cuspDev_t, UpperHalfSpace.mk_z,
      UpperHalfSpace.mk_t, mul_add, Complex.exp_add, norm_mul, Complex.norm_exp (w * c)]
    ring

/-- The entries of the holonomy matrices are analytic functions of the parameter `w`. -/
theorem analyticAt_cuspHolMatrix (c w₀ : ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun w => cuspHolMatrix w c i j) w₀ := by
  have hE : AnalyticAt ℂ (fun w : ℂ => expSlope (w * c)) w₀ :=
    (analyticAt_expSlope (w₀ * c)).comp (f := fun w : ℂ => w * c) (by fun_prop)
  fin_cases i <;> fin_cases j
  · show AnalyticAt ℂ (fun w : ℂ => Complex.exp (w * c / 2)) w₀
    fun_prop
  · show AnalyticAt ℂ (fun w : ℂ => c * expSlope (w * c) * Complex.exp (-(w * c / 2))) w₀
    exact (analyticAt_const.mul hE).mul (by fun_prop)
  · exact analyticAt_const
  · show AnalyticAt ℂ (fun w : ℂ => Complex.exp (-(w * c / 2))) w₀
    fun_prop

/-- For `w ≠ 0` the holonomy of the translation by `c` fixes `-1 / w`: in the coordinate
centred there it is the linear map `Z ↦ exp (w c) Z`. -/
theorem cuspHolMatrix_mul_affineMatrix {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    cuspHolMatrix w c * affineMatrix 0 (-1 / w) =
      affineMatrix 0 (-1 / w) * affineMatrix (w * c) 0 := by
  rw [cuspHolMatrix, affineMatrix_mul, affineMatrix_mul, add_zero, zero_add, Complex.exp_zero,
    one_mul, zero_add]
  congr 1
  have h := mul_expSlope (w * c)
  field_simp
  linear_combination h

/-- The translation vector of an isometry of the upper half-space: the complex coordinate of the
image of the point `(0, 1)`. -/
def shiftOf (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) : ℂ :=
  (γ (UpperHalfSpace.mk 0 1 one_pos)).z

/-- The translation vector of the horizontal translation by `c` is `c`. -/
theorem shiftOf_eq {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {c : ℂ}
    (h : ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos) : shiftOf γ = c := by
  rw [shiftOf, h, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, zero_add]

/-- The holonomy of the model deformation with parameter `w` on a group `Γ` of horizontal
translations: the translation by `c` is sent to the Möbius transformation of
`cuspHolMatrix w c`. -/
def cuspHol {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (w : ℂ) : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  toFun γ := moebius (cuspHolMatrix w (shiftOf γ))
  map_one' := by
    have h : shiftOf ((1 : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 0 := rfl
    rw [h, cuspHolMatrix_zero_right, map_one]
  map_mul' γ γ' := by
    obtain ⟨c, hc⟩ := hΓ γ γ.2
    obtain ⟨c', hc'⟩ := hΓ γ' γ'.2
    have h : shiftOf ((γ * γ' : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = c + c' := by
      refine shiftOf_eq fun p => ?_
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hc', hc]
      exact UpperHalfSpace.ext (by simp only [UpperHalfSpace.mk_z]; ring) rfl
    rw [h, shiftOf_eq hc, shiftOf_eq hc', cuspHolMatrix_add, map_mul]

/-- The holonomy of the translation by `c`. -/
theorem cuspHol_apply {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (w : ℂ) (γ : Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    cuspHol hΓ w γ = moebius (cuspHolMatrix w c) := by
  show moebius (cuspHolMatrix w (shiftOf γ)) = _
  rw [shiftOf_eq hc]

/-- The developing map intertwines the elements of `Γ` with their holonomies. -/
theorem cuspDev_apply {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    (w : ℂ) (γ : Γ) (p : UpperHalfSpace) :
    cuspDev w ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = cuspHol hΓ w γ (cuspDev w p) := by
  obtain ⟨c, hc⟩ := hΓ γ γ.2
  rw [hc, cuspHol_apply hΓ w γ hc, cuspDev_shift]
  rfl

/-- For `w = 0` the holonomy is the inclusion of `Γ`. -/
theorem cuspHol_zero {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    cuspHol hΓ 0 = Γ.subtype := by
  refine MonoidHom.ext fun γ => IsometryEquiv.ext fun p => ?_
  obtain ⟨c, hc⟩ := hΓ γ γ.2
  rw [cuspHol_apply hΓ 0 γ hc, cuspHolMatrix_zero_left, Subgroup.coe_subtype, hc]
  refine UpperHalfSpace.ext ?_ ?_
  · show (affineMatrix 0 c • p).z = _
    rw [affineMatrix_smul_z, Complex.exp_zero, one_mul, UpperHalfSpace.mk_z]
  · show (affineMatrix 0 c • p).t = _
    rw [affineMatrix_smul_t, Complex.zero_re, Real.exp_zero, one_mul, UpperHalfSpace.mk_t]

/-! ### Displacements -/

/-- The affine map `z ↦ exp u * z + c` moves every point of the upper half-space by at least
`|re u|`. -/
theorem abs_re_le_dist_affineMatrix_smul (u c : ℂ) (p : UpperHalfSpace) :
    |u.re| ≤ dist p (affineMatrix u c • p) := by
  have h := UpperHalfSpace.abs_log_t_sub_log_t_le (affineMatrix u c • p) p
  rw [affineMatrix_smul_t, Real.log_mul (Real.exp_pos _).ne' p.t_pos.ne', Real.log_exp,
    add_sub_cancel_right, dist_comm] at h
  exact h

/-- A horizontal translation moves points of large height by arbitrarily small distances. -/
theorem exists_dist_mk_add_lt (z c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (hT : 0 < T),
      dist (UpperHalfSpace.mk z T hT) (UpperHalfSpace.mk (z + c) T hT) < ε := by
  have hδ : 0 < Real.cosh ε - 1 := by linarith [Real.one_lt_cosh.2 hε.ne']
  set δ := Real.cosh ε - 1 with hδdef
  have hT2 : 0 < Complex.normSq c / (2 * δ) + 1 := by
    have := Complex.normSq_nonneg c
    positivity
  refine ⟨√(Complex.normSq c / (2 * δ) + 1), Real.sqrt_pos.2 hT2, ?_⟩
  have h1 : Real.cosh (dist (UpperHalfSpace.mk z √(Complex.normSq c / (2 * δ) + 1)
      (Real.sqrt_pos.2 hT2)) (UpperHalfSpace.mk (z + c) √(Complex.normSq c / (2 * δ) + 1)
      (Real.sqrt_pos.2 hT2))) < Real.cosh ε := by
    rw [UpperHalfSpace.cosh_dist]
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, sub_self, sub_add_cancel_left,
      Complex.normSq_neg]
    rw [mul_assoc, Real.mul_self_sqrt hT2.le]
    have h2 : Complex.normSq c / (2 * (Complex.normSq c / (2 * δ) + 1)) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have : δ * (2 * (Complex.normSq c / (2 * δ) + 1)) = Complex.normSq c + 2 * δ := by
        field_simp
      rw [this]
      linarith
    have h3 : (Complex.normSq c + (0 : ℝ) ^ 2) / (2 * (Complex.normSq c / (2 * δ) + 1)) =
        Complex.normSq c / (2 * (Complex.normSq c / (2 * δ) + 1)) := by
      rw [zero_pow two_ne_zero, add_zero]
    rw [h3]
    linarith
  have h4 := Real.cosh_lt_cosh.1 h1
  rwa [abs_of_nonneg dist_nonneg, abs_of_pos hε] at h4

/-- A Möbius transformation that moves every point by at least `δ > 0` preserves no horoball:
it does not map the image `g • {(z, t) | 1 < t}` of the horoball of height one onto itself. -/
theorem image_smul_image_ne_of_forall_le_dist {A : SpecialLinearGroup (Fin 2) ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hA : ∀ p : UpperHalfSpace, δ ≤ dist p (A • p))
    (g : SpecialLinearGroup (Fin 2) ℂ) :
    (fun p : UpperHalfSpace => A • p) '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t}) ≠
      (fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t} := by
  intro hE
  set h : SpecialLinearGroup (Fin 2) ℂ := g⁻¹ * A * g with hh
  have hsub : ∀ p : UpperHalfSpace, 1 < p.t → 1 < (h • p).t := by
    intro p hp
    have h1 : A • g • p ∈ (fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t} := by
      rw [← hE]
      exact ⟨g • p, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hq, hq'⟩ := h1
    have h2 : h • p = q := by
      rw [hh, mul_smul, mul_smul, ← hq', inv_smul_smul]
    rw [h2]
    exact hq
  have hsup : ∀ q : UpperHalfSpace, 1 < q.t → ∃ p : UpperHalfSpace, 1 < p.t ∧ h • p = q := by
    intro q hq
    have h1 : g • q ∈ (fun p : UpperHalfSpace => A • p) ''
        ((fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t}) := by
      rw [hE]
      exact ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hp'⟩ := h1
    refine ⟨p, hp, ?_⟩
    have hp'' : A • g • p = g • q := hp'
    rw [hh, mul_smul, mul_smul, hp'', inv_smul_smul]
  have hc : h 1 0 = 0 := by
    by_contra hc
    have hpos : 0 < Complex.normSq (h 1 0) := Complex.normSq_pos.2 hc
    have hpos' : 0 < 1 / Complex.normSq (h 1 0) := one_div_pos.2 hpos
    obtain ⟨p, hp, hp'⟩ := hsup (UpperHalfSpace.mk 0 (1 / Complex.normSq (h 1 0) + 1)
      (by positivity)) (by rw [UpperHalfSpace.mk_t]; linarith)
    have h1 := smul_t_lt_of_lower_left_ne_zero h hc p hp
    rw [hp', UpperHalfSpace.mk_t] at h1
    linarith
  have hnn := Complex.normSq_nonneg (h 0 0)
  have ha : Complex.normSq (h 0 0) = 1 := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨p, hp, hp'⟩ := hsup (UpperHalfSpace.mk 0 ((1 + Complex.normSq (h 0 0)) / 2)
        (by positivity)) (by rw [UpperHalfSpace.mk_t]; linarith)
      have h1 := congrArg UpperHalfSpace.t hp'
      rw [smul_t_of_lower_left_eq_zero h hc, UpperHalfSpace.mk_t] at h1
      nlinarith
    · by_contra hlt
      push Not at hlt
      have h1 := hsub (UpperHalfSpace.mk 0 (2 / (1 + Complex.normSq (h 0 0))) (by positivity))
        (by rw [UpperHalfSpace.mk_t, lt_div_iff₀ (by positivity)]; linarith)
      rw [smul_t_of_lower_left_eq_zero h hc, UpperHalfSpace.mk_t, mul_div_assoc',
        lt_div_iff₀ (by positivity)] at h1
      linarith
  obtain ⟨T, hT, hlt⟩ := exists_dist_mk_add_lt 0 (h 0 0 * h 0 1) hδ
  have h1 : h • UpperHalfSpace.mk 0 T hT = UpperHalfSpace.mk (0 + h 0 0 * h 0 1) T hT := by
    refine UpperHalfSpace.ext ?_ ?_
    · rw [smul_z_of_lower_left_eq_zero h hc, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, mul_zero]
    · rw [smul_t_of_lower_left_eq_zero h hc, ha, one_mul, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t]
  have h2 := hA (g • UpperHalfSpace.mk 0 T hT)
  have h3 : A • g • UpperHalfSpace.mk 0 T hT = g • (h • UpperHalfSpace.mk 0 T hT) := by
    rw [hh, mul_smul, mul_smul, smul_inv_smul]
  rw [h3, dist_smul, h1] at h2
  linarith

end Hyperbolic
