/-
The closed Milnor fibres of `Z₁ ^ p - Z₂ ^ q` are smooth surfaces whose edge is the torus knot.
-/
import Canon.Knot.Seifert
import Canon.Knot.Torus
import Canon.Lemmas.Knot.MilnorFibration
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The closed Milnor fibres of `Z₁ ^ p - Z₂ ^ q` as smooth surfaces

The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with the complex coordinates `z₁`, `z₂` of
`Knot.OpenBook`; put `Z₁ = √2 z₁`, `Z₂ = √2 z₂` and `f = Z₁ ^ p - Z₂ ^ q` (`Knot.Milnor.poly p q`)
for natural numbers `p`, `q`.  The closed Milnor fibre over a point `θ` of the circle
(`Knot.Milnor.closedFibre p q θ`) is the set where `f` is a non-negative multiple of `θ`.  Along
the zero set only `p` has to be positive.

* `Knot.Milnor.exists_tangent_curve`: tangent vectors of the three-sphere as velocities of curves
  `t ↦ (A t z₁, B t z₂)`;
* `Knot.Milnor.norm_sq_of_mem_zeroSet`: on the zero set of `f` one has `|Z₁| = |Z₂| = 1`;
* `Knot.Milnor.carrier_torusKnot`: for coprime `p`, `q` the image of the torus knot
  `Knot.torusKnot p q` is the zero set of `f`;
* `Knot.Milnor.isSurfaceAt_closedFibre`, `Knot.Milnor.isSurfaceWithEdgeAt_closedFibre`: near its
  points off the zero set a closed Milnor fibre is a smooth surface (for positive `p`, `q`), and
  near the points of the zero set it is a smooth surface with boundary curve the zero set.  Both
  are regular level sets: of `Im (θ⁻¹ f)` off the zero set, where the weighted rotation
  `(e^{iqt} z₁, e^{ipt} z₂)` moves this function at non-zero speed, and of `Im (θ⁻¹ f)` cut by
  `Re (θ⁻¹ f) ≥ 0` along the zero set, where the two differentials are independent;
* `Knot.IsSurfaceWithEdgeAt.mem_closure_diff`: the edge of a surface with edge lies in the closure
  of the rest of the surface; `Knot.Milnor.isClosed_closedFibre`,
  `Knot.Milnor.closure_closedFibre_diff_zeroSet`: the closed fibre is the closure of the open one.
-/

open scoped Manifold ContDiff Topology
open Knot.OpenBook

noncomputable section

namespace Knot.Milnor

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-! ### Tangent vectors of the three-sphere as velocities of curves -/

/-- The differential of a function along the velocity of a curve is the derivative of the
function along the curve. -/
theorem mfderiv_apply_mfderiv_curve {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {γ : ℝ → M} {g : M → ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g (γ 0)) :
    mfderiv (𝓡 3) 𝓘(ℝ) g (γ 0) (mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ)) = deriv (g ∘ γ) 0 := by
  have h := mfderiv_comp (0 : ℝ) hg hγ
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv, h]
  rfl

/-- The point with complex coordinates `(a, b)` depends smoothly on a real parameter when `a` and
`b` do. -/
theorem contDiff_pt {A B : ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun t => pt (A t) (B t) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hA
  · exact Complex.imCLM.contDiff.comp hA
  · exact Complex.reCLM.contDiff.comp hB
  · exact Complex.imCLM.contDiff.comp hB

/-- A tangent vector of the three-sphere at `x` along which every function `G (z₁, z₂)` of the
complex coordinates has the derivative of `t ↦ G (A t z₁, B t z₂)` at `0`: the velocity of the
curve `t ↦ (A t z₁, B t z₂)`. -/
theorem exists_tangent_curve (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {A B : ℝ → ℂ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 1) (hB0 : B 0 = 1)
    (h : ∀ t, ‖A t * z₁ x‖ ^ 2 + ‖B t * z₂ x‖ ^ 2 = 1) :
    ∃ v : TangentSpace (𝓡 3) x, ∀ G : ℂ → ℂ → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ)
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G (z₁ y) (z₂ y)) x →
      mfderiv (𝓡 3) 𝓘(ℝ)
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G (z₁ y) (z₂ y)) x v =
        deriv (fun t => G (A t * z₁ x) (B t * z₂ x)) 0 := by
  have hΓ : ContDiff ℝ ∞ fun t => pt (A t * z₁ x) (B t * z₂ x) :=
    contDiff_pt (hA.mul contDiff_const) (hB.mul contDiff_const)
  have hγ := Manifold.contMDiff_sphere_of_contDiff (m := 3) hΓ fun t => pt_mem_sphere (h t)
  set γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun t => ⟨pt (A t * z₁ x) (B t * z₂ x), pt_mem_sphere (h t)⟩ with hγdef
  have h0 : γ 0 = x := by
    apply Subtype.ext
    simp [hγdef, hA0, hB0]
  have hγ' : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 := (hγ 0).mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡 3) x,
      ∀ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x → mfderiv (𝓡 3) 𝓘(ℝ) g x v = deriv (g ∘ γ) 0 := by
    rw [← h0]
    exact ⟨mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ), fun g hg => mfderiv_apply_mfderiv_curve hγ' hg⟩
  refine ⟨v, fun G hG => ?_⟩
  rw [hv _ hG]
  congr 1
  funext t
  simp [hγdef]

/-- The first complex coordinate is a smooth function on `ℝ⁴`. -/
theorem contDiff_z₁ : ContDiff ℝ ∞ z₁ := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ((x 0 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ((x 1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)
  exact h0.add (h1.mul contDiff_const)

/-- The second complex coordinate is a smooth function on `ℝ⁴`. -/
theorem contDiff_z₂ : ContDiff ℝ ∞ z₂ := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ((x 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ((x 3 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)
  exact h0.add (h1.mul contDiff_const)

/-- The rotation `t ↦ e^{ikt}` is smooth. -/
theorem contDiff_exp_mul_I (k : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

/-- The derivative of the rotation `t ↦ e^{ikt}` at `0` is `ik`. -/
theorem hasDerivAt_exp_mul_I (k : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) (k * Complex.I) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ((k * t : ℝ) : ℂ) * Complex.I) (k * Complex.I) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := h1.cexp
  simpa using h2

/-- The function `t ↦ cos (α t) + sin (α t)` has derivative `α` at `0`. -/
theorem hasDerivAt_cos_add_sin (α : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (α * t) + Real.sin (α * t)) α 0 := by
  have h1 : HasDerivAt (fun t : ℝ => α * t) α 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
  have h2 := h1.cos.add h1.sin
  exact h2.congr_deriv (by simp)

/-- The function `t ↦ cos (α t) - sin (α t)` has derivative `-α` at `0`. -/
theorem hasDerivAt_cos_sub_sin (α : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (α * t) - Real.sin (α * t)) (-α) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => α * t) α 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
  have h2 := h1.cos.sub h1.sin
  exact h2.congr_deriv (by simp)

/-- The inverse of a point of the circle times the point is `1`, as complex numbers. -/
theorem coe_inv_mul_coe (θ : Circle) : ((θ⁻¹ : Circle) : ℂ) * (θ : ℂ) = 1 := by
  rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- The complex number `√2` times the complex number `1/√2` is one. -/
theorem sqrt_two_mul_inv : (((√2 : ℝ) : ℂ)) * (((√2)⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne', Complex.ofReal_one]

/-! ### The polynomial along curves -/

/-- The function `θ ((√2 u) ^ p - (√2 w) ^ q)` of two complex variables: at the complex
coordinates of a point of the sphere, and for the inverse of a point `θ` of the circle, it is
real and non-negative on the closed Milnor fibre over `θ` and zero on the zero set. -/
def lev (p q : ℕ) (θ u w : ℂ) : ℂ := θ * ((√2 * u) ^ p - (√2 * w) ^ q)

/-- At the complex coordinates of a point, `lev p q θ` is `θ` times the polynomial
`Z₁ ^ p - Z₂ ^ q`. -/
theorem lev_eq (p q : ℕ) (θ : ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    lev p q θ (z₁ x) (z₂ x) = θ * poly p q x := rfl

/-- The function `lev p q θ` of the two complex coordinates is smooth on `ℝ⁴`. -/
theorem contDiff_lev (p q : ℕ) (θ : ℂ) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => lev p q θ (z₁ y) (z₂ y) := by
  have h1 := contDiff_z₁
  have h2 := contDiff_z₂
  unfold lev
  fun_prop

/-- The imaginary part of `lev p q θ` is a smooth function on the three-sphere. -/
theorem contMDiff_lev_im (p q : ℕ) (θ : ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
    fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (lev p q θ (z₁ y) (z₂ y)).im :=
  (Complex.imCLM.contDiff.comp (contDiff_lev p q θ)).contMDiff.comp contMDiff_coe_sphere

/-- The real part of `lev p q θ` is a smooth function on the three-sphere. -/
theorem contMDiff_lev_re (p q : ℕ) (θ : ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
    fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (lev p q θ (z₁ y) (z₂ y)).re :=
  (Complex.reCLM.contDiff.comp (contDiff_lev p q θ)).contMDiff.comp contMDiff_coe_sphere

/-- The derivative at `0` of `t ↦ (c A(t)) ^ p` for a curve `A` of complex numbers through
`1`. -/
theorem hasDerivAt_mul_pow (p : ℕ) {A : ℝ → ℂ} {A' : ℂ} (hA : HasDerivAt A A' 0)
    (hA0 : A 0 = 1) (c : ℂ) : HasDerivAt (fun t => (c * A t) ^ p) (p * A' * c ^ p) 0 := by
  have h1 := (hA.const_mul c).fun_pow p
  refine h1.congr_deriv ?_
  rw [hA0, mul_one]
  rcases p with _ | p
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- The derivative at `0` of `t ↦ θ ((√2 A(t) u) ^ p - (√2 B(t) w) ^ q)` for curves `A`, `B` of
complex numbers through `1`. -/
theorem hasDerivAt_lev (p q : ℕ) {A B : ℝ → ℂ} {A' B' : ℂ} (hA : HasDerivAt A A' 0)
    (hB : HasDerivAt B B' 0) (hA0 : A 0 = 1) (hB0 : B 0 = 1) (θ u w : ℂ) :
    HasDerivAt (fun t => lev p q θ (A t * u) (B t * w))
      (θ * (p * A' * (√2 * u) ^ p - q * B' * (√2 * w) ^ q)) 0 := by
  have h1 := hasDerivAt_mul_pow p hA hA0 (√2 * u)
  have h2 := hasDerivAt_mul_pow q hB hB0 (√2 * w)
  have h3 := (h1.sub h2).const_mul θ
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [lev, Pi.sub_apply]
  ring

/-- The derivative at `0` of the imaginary part of `lev p q θ` along the curves `A`, `B`. -/
theorem deriv_lev_im (p q : ℕ) {A B : ℝ → ℂ} {A' B' : ℂ} (hA : HasDerivAt A A' 0)
    (hB : HasDerivAt B B' 0) (hA0 : A 0 = 1) (hB0 : B 0 = 1) (θ u w : ℂ) :
    deriv (fun t => (lev p q θ (A t * u) (B t * w)).im) 0 =
      (θ * (p * A' * (√2 * u) ^ p - q * B' * (√2 * w) ^ q)).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_lev p q hA hB hA0 hB0 θ u w)).deriv

/-- The derivative at `0` of the real part of `lev p q θ` along the curves `A`, `B`. -/
theorem deriv_lev_re (p q : ℕ) {A B : ℝ → ℂ} {A' B' : ℂ} (hA : HasDerivAt A A' 0)
    (hB : HasDerivAt B B' 0) (hA0 : A 0 = 1) (hB0 : B 0 = 1) (θ u w : ℂ) :
    deriv (fun t => (lev p q θ (A t * u) (B t * w)).re) 0 =
      (θ * (p * A' * (√2 * u) ^ p - q * B' * (√2 * w) ^ q)).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_lev p q hA hB hA0 hB0 θ u w)).deriv

/-- A point of the sphere lies on the closed Milnor fibre over `θ` exactly when `lev p q θ⁻¹` is
real and non-negative at its complex coordinates. -/
theorem mem_closedFibre_iff (p q : ℕ) (θ : Circle)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ closedFibre p q θ ↔ (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).im = 0 ∧
      0 ≤ (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 : lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x) = (c : ℂ) := by
      rw [lev_eq, h, mul_left_comm, coe_inv_mul_coe, mul_one]
    rw [h1]
    exact ⟨Complex.ofReal_im c, by rwa [Complex.ofReal_re]⟩
  · rintro ⟨him, hre⟩
    refine ⟨(lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re, hre, ?_⟩
    have h1 : ((lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re : ℂ) =
        lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x) :=
      Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    rw [h1, lev_eq, mul_right_comm, coe_inv_mul_coe, one_mul]

/-- A point of the sphere is a zero of `Z₁ ^ p - Z₂ ^ q` exactly when `lev p q θ` vanishes at its
complex coordinates, for any `θ` on the circle. -/
theorem mem_zeroSet_iff (p q : ℕ) (θ : Circle)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ zeroSet p q ↔ (lev p q (θ : ℂ) (z₁ x) (z₂ x)).im = 0 ∧
      (lev p q (θ : ℂ) (z₁ x) (z₂ x)).re = 0 := by
  have h1 : x ∈ zeroSet p q ↔ lev p q (θ : ℂ) (z₁ x) (z₂ x) = 0 := by
    change poly p q x = 0 ↔ (θ : ℂ) * poly p q x = 0
    rw [mul_eq_zero, or_iff_right (Circle.coe_ne_zero θ)]
  rw [h1, Complex.ext_iff, Complex.zero_re, Complex.zero_im, and_comm]

/-! ### The closed fibre off the zero set -/

/-- **The closed Milnor fibre is a smooth surface off the zero set.**  Near a point where
`Z₁ ^ p - Z₂ ^ q` is a positive multiple of `θ`, the closed Milnor fibre over `θ` is the level
set `Im (θ⁻¹ (Z₁ ^ p - Z₂ ^ q)) = 0`, and the weighted rotation `(e^{iqt} z₁, e^{ipt} z₂)` moves
this function with non-zero speed. -/
theorem isSurfaceAt_closedFibre {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (θ : Circle)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ closedFibre p q θ \ zeroSet p q) : IsSurfaceAt (closedFibre p q θ) x := by
  have hx1 := (mem_closedFibre_iff p q θ x).1 hx.1
  have hx2 : 0 < (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re := by
    refine lt_of_le_of_ne hx1.2 fun h0 => hx.2 ?_
    exact (mem_zeroSet_iff p q θ⁻¹ x).2 ⟨hx1.1, h0.symm⟩
  have hU : IsOpen {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 < (lev p q (θ⁻¹ : Circle) (z₁ y) (z₂ y)).re} :=
    isOpen_lt continuous_const (contMDiff_lev_re p q _).continuous
  refine isSurfaceAt_of_levelSet hU hx2
    (contMDiff_lev_im p q ((θ⁻¹ : Circle) : ℂ)).contMDiffOn ?_ ?_
  · obtain ⟨v, hv⟩ := exists_tangent_curve x (contDiff_exp_mul_I q) (contDiff_exp_mul_I p)
      (by simp) (by simp) (fun t => by
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
          one_mul, one_mul]
        exact sq_add_sq_of_mem_sphere x)
    intro h0
    have h1 := hv (fun u w => (lev p q (θ⁻¹ : Circle) u w).im)
      ((contMDiff_lev_im p q _ x).mdifferentiableAt (by simp))
    rw [h0, deriv_lev_im p q (hasDerivAt_exp_mul_I q) (hasDerivAt_exp_mul_I p) (by simp)
      (by simp)] at h1
    have h2 : ((θ⁻¹ : Circle) : ℂ) * (p * (((q : ℝ) : ℂ) * Complex.I) * (√2 * z₁ x) ^ p -
        q * (((p : ℝ) : ℂ) * Complex.I) * (√2 * z₂ x) ^ q) =
          ((p * q : ℝ) : ℂ) * Complex.I * lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x) := by
      rw [lev]
      push_cast
      ring
    rw [h2] at h1
    have h3 : (((p * q : ℝ) : ℂ) * Complex.I * lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).im =
        (p * q : ℝ) * (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re := by
      simp
    rw [h3] at h1
    have h4 : (0 : ℝ) = (p * q : ℝ) * (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re := h1
    have h5 : (0 : ℝ) < (p * q : ℝ) * (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re :=
      mul_pos (mul_pos (Nat.cast_pos.2 hp) (Nat.cast_pos.2 hq)) hx2
    exact h5.ne h4
  · ext y
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨((mem_closedFibre_iff p q θ y).1 hy).1, hyU⟩
    · rintro ⟨hy, hyU⟩
      exact ⟨(mem_closedFibre_iff p q θ y).2 ⟨hy, le_of_lt hyU⟩, hyU⟩

/-! ### The zero set -/

/-- Non-negative real numbers `a`, `b` with `a ^ p = b ^ q` for positive exponents and
`a² + b² = 2` are both equal to `1`. -/
theorem eq_one_of_pow_eq_pow {p : ℕ} (hp : 0 < p) (q : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a ^ p = b ^ q) (h2 : a ^ 2 + b ^ 2 = 2) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exfalso
    have h3 : b ^ q < 1 := h ▸ pow_lt_one₀ ha h1 hp.ne'
    have h4 : b < 1 := by
      by_contra hcon
      exact absurd h3 (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))
    nlinarith
  · exact h1
  · exfalso
    have h3 : 1 < b ^ q := h ▸ one_lt_pow₀ h1 hp.ne'
    have h4 : 1 < b := by
      by_contra hcon
      exact absurd h3 (not_lt.2 (pow_le_one₀ hb (not_lt.1 hcon)))
    nlinarith

/-- At a zero of `Z₁ ^ p - Z₂ ^ q` on the sphere, for a positive exponent `p`, both scaled
coordinates have modulus one: the squared moduli of `z₁` and `z₂` are `1/2`. -/
theorem norm_sq_of_mem_zeroSet {p q : ℕ} (hp : 0 < p)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ zeroSet p q) :
    ‖z₁ x‖ ^ 2 = 1 / 2 ∧ ‖z₂ x‖ ^ 2 = 1 / 2 := by
  have h1 : (√2 * z₁ x) ^ p = (√2 * z₂ x) ^ q := sub_eq_zero.1 hx
  have h2 : (√2 * ‖z₁ x‖) ^ p = (√2 * ‖z₂ x‖) ^ q := by
    have := congrArg norm h1
    rwa [norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg 2)] at this
  have h3 := sq_add_sq_of_mem_sphere x
  have h4 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : 0 ≤ √2 * ‖z₁ x‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
  have hb : 0 ≤ √2 * ‖z₂ x‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
  have h5 : (√2 * ‖z₁ x‖) ^ 2 + (√2 * ‖z₂ x‖) ^ 2 = 2 := by
    rw [mul_pow, mul_pow, h4]
    linarith
  have h6 : √2 * ‖z₁ x‖ = 1 := eq_one_of_pow_eq_pow hp q ha hb h2 h5
  have h7 : ‖z₁ x‖ ^ 2 = 1 / 2 := by
    have := congrArg (· ^ 2) h6
    simp only [mul_pow, h4, one_pow] at this
    linarith
  exact ⟨h7, by linarith⟩

/-- At a zero of `Z₁ ^ p - Z₂ ^ q` on the sphere, for a positive exponent `p`, the scaled
coordinates `Z₁ = √2 z₁` and `Z₂ = √2 z₂` have modulus one. -/
theorem norm_of_mem_zeroSet {p q : ℕ} (hp : 0 < p)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ zeroSet p q) :
    ‖(√2 : ℂ) * z₁ x‖ = 1 ∧ ‖(√2 : ℂ) * z₂ x‖ = 1 := by
  obtain ⟨hn1, hn2⟩ := norm_sq_of_mem_zeroSet hp hx
  have h4 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ u : ℂ, ‖u‖ ^ 2 = 1 / 2 → ‖(√2 : ℂ) * u‖ = 1 := by
    intro u hu
    have h5 : ‖(√2 : ℂ) * u‖ ^ 2 = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, h4, hu]
      norm_num
    nlinarith [norm_nonneg ((√2 : ℂ) * u)]
  exact ⟨key _ hn1, key _ hn2⟩

/-- **The torus knot is the zero set of `Z₁ ^ p - Z₂ ^ q`.**  For coprime natural numbers `p`
and `q` with `p` positive, the image of the torus knot `T(p, q)` in the three-sphere is the set of
the points where `Z₁ ^ p = Z₂ ^ q`, in the complex coordinates scaled by `√2`. -/
theorem carrier_torusKnot {p q : ℕ} (hp : 0 < p) (h : Int.gcd p q = 1) :
    (Knot.torusKnot p q h).carrier = zeroSet p q := by
  ext x
  rw [mem_carrier_torusKnot_iff_exists]
  have e1 : (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) = z₁ x :=
    Complex.ext (z₁_re _).symm (z₁_im _).symm
  have e2 : (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = z₂ x :=
    Complex.ext (z₂_re _).symm (z₂_im _).symm
  rw [e1, e2]
  have e5 : ∀ u : ℂ, (√2 : ℂ) * u * (((√2)⁻¹ : ℝ) : ℂ) = u := fun u => by
    rw [mul_right_comm, sqrt_two_mul_inv, one_mul]
  constructor
  · rintro ⟨θ, h1, h2⟩
    change (√2 * z₁ x) ^ p - (√2 * z₂ x) ^ q = 0
    rw [h1, h2, mul_left_comm, mul_left_comm (((√2 : ℝ) : ℂ)), sqrt_two_mul_inv, mul_one, mul_one,
      zpow_natCast, zpow_natCast, ← Circle.coe_pow, ← Circle.coe_pow, ← pow_mul, ← pow_mul,
      mul_comm q p, sub_self]
  · intro hx
    have hx1 : (√2 * z₁ x) ^ p = (√2 * z₂ x) ^ q := sub_eq_zero.1 hx
    obtain ⟨hN1, hN2⟩ := norm_of_mem_zeroSet hp hx
    -- the scaled coordinates as points of the circle
    set U₁ : Circle := ⟨(√2 : ℂ) * z₁ x, mem_sphere_zero_iff_norm.2 hN1⟩ with hU₁
    set U₂ : Circle := ⟨(√2 : ℂ) * z₂ x, mem_sphere_zero_iff_norm.2 hN2⟩ with hU₂
    have hU : U₁ ^ p = U₂ ^ q := Circle.ext (by
      rw [Circle.coe_pow, Circle.coe_pow]
      exact hx1)
    -- a Bézout relation for the exponents
    have hbez : (p : ℤ) * Int.gcdA p q + (q : ℤ) * Int.gcdB p q = 1 := by
      have := Int.gcd_eq_gcd_ab (p : ℤ) (q : ℤ)
      rw [h] at this
      exact_mod_cast this.symm
    set a := Int.gcdA p q
    set b := Int.gcdB p q
    have hUz : U₁ ^ (p : ℤ) = U₂ ^ (q : ℤ) := by
      rw [zpow_natCast, zpow_natCast, hU]
    refine ⟨U₂ ^ a * U₁ ^ b, ?_, ?_⟩
    · have h1 : (U₂ ^ a * U₁ ^ b) ^ (q : ℤ) = U₁ := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a (q : ℤ), zpow_mul, ← hUz, ← zpow_mul,
          ← zpow_add, mul_comm b (q : ℤ), hbez, zpow_one]
      rw [h1, hU₁]
      exact (e5 _).symm
    · have h1 : (U₂ ^ a * U₁ ^ b) ^ (p : ℤ) = U₂ := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b (p : ℤ), zpow_mul U₁, hUz, ← zpow_mul,
          ← zpow_add, mul_comm a (p : ℤ), hbez, zpow_one]
      rw [h1, hU₂]
      exact (e5 _).symm

/-! ### The closed fibre along the zero set -/

/-- **Tangent vectors at a point of the zero set.**  At a zero `x` of `Z₁ ^ p - Z₂ ^ q` on the
sphere, with `p` positive, for all real `α`, `β` there is a tangent vector along which
`lev p q θ`, a function of the complex coordinates, has the derivative
`θ Z₁ ^ p ((p + q) α + p i β)`: the velocity of the curve
`t ↦ ((cos αt + sin αt) e^{iβt} z₁, (cos αt - sin αt) z₂)`. -/
theorem exists_tangent_of_mem_zeroSet {p q : ℕ} (hp : 0 < p) (θ : ℂ)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ zeroSet p q) (α β : ℝ) :
    ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ) (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (lev p q θ (z₁ y) (z₂ y)).im) x v =
        (θ * (√2 * z₁ x) ^ p * ((p + q) * α + p * β * Complex.I)).im ∧
      mfderiv (𝓡 3) 𝓘(ℝ) (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (lev p q θ (z₁ y) (z₂ y)).re) x v =
        (θ * (√2 * z₁ x) ^ p * ((p + q) * α + p * β * Complex.I)).re := by
  have hx1 : (√2 * z₁ x) ^ p = (√2 * z₂ x) ^ q := sub_eq_zero.1 hx
  obtain ⟨hn1, hn2⟩ := norm_sq_of_mem_zeroSet hp hx
  have hc1 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (α * t) + Real.sin (α * t) := by fun_prop
  have hc2 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (α * t) - Real.sin (α * t) := by fun_prop
  have hcA : ContDiff ℝ ∞ fun t : ℝ => ((Real.cos (α * t) + Real.sin (α * t) : ℝ) : ℂ) *
      Complex.exp (((β * t : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp hc1).mul (contDiff_exp_mul_I β)
  have hcB : ContDiff ℝ ∞ fun t : ℝ => ((Real.cos (α * t) - Real.sin (α * t) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hc2
  have hdA : HasDerivAt (fun t : ℝ => ((Real.cos (α * t) + Real.sin (α * t) : ℝ) : ℂ) *
      Complex.exp (((β * t : ℝ) : ℂ) * Complex.I)) (α + β * Complex.I) 0 := by
    have h := (hasDerivAt_cos_add_sin α).ofReal_comp.mul (hasDerivAt_exp_mul_I β)
    exact h.congr_deriv (by simp)
  have hdB : HasDerivAt (fun t : ℝ => ((Real.cos (α * t) - Real.sin (α * t) : ℝ) : ℂ))
      (-α) 0 := by
    have h := (hasDerivAt_cos_sub_sin α).ofReal_comp
    exact h.congr_deriv (by simp)
  obtain ⟨v, hv⟩ := exists_tangent_curve x hcA hcB (by simp) (by simp) (fun t => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, mul_pow,
      hn1, hn2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (α * t)])
  have hval : θ * (p * ((α : ℂ) + β * Complex.I) * (√2 * z₁ x) ^ p -
      q * (-(α : ℂ)) * (√2 * z₂ x) ^ q) =
        θ * (√2 * z₁ x) ^ p * ((p + q) * α + p * β * Complex.I) := by
    rw [← hx1]
    ring
  refine ⟨v, ?_, ?_⟩
  · rw [hv (fun u w => (lev p q θ u w).im) ((contMDiff_lev_im p q θ x).mdifferentiableAt (by simp)),
      deriv_lev_im p q hdA hdB (by simp) (by simp), hval]
  · rw [hv (fun u w => (lev p q θ u w).re) ((contMDiff_lev_re p q θ x).mdifferentiableAt (by simp)),
      deriv_lev_re p q hdA hdB (by simp) (by simp), hval]

/-- **The closed Milnor fibre is a smooth surface with edge the zero set.**  Near a zero of
`Z₁ ^ p - Z₂ ^ q`, with `p` positive, the closed Milnor fibre over `θ` is given by
`Im (θ⁻¹ (Z₁ ^ p - Z₂ ^ q)) = 0`, `Re (θ⁻¹ (Z₁ ^ p - Z₂ ^ q)) ≥ 0`, the zero set by the vanishing
of both, and the differentials of the two functions are independent. -/
theorem isSurfaceWithEdgeAt_closedFibre {p q : ℕ} (hp : 0 < p) (θ : Circle)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ zeroSet p q) :
    IsSurfaceWithEdgeAt (closedFibre p q θ) (zeroSet p q) x := by
  obtain ⟨hN1, -⟩ := norm_of_mem_zeroSet hp hx
  set κ : ℂ := ((θ⁻¹ : Circle) : ℂ) * (√2 * z₁ x) ^ p with hκ
  have hκ1 : κ.re * κ.re + κ.im * κ.im = 1 := by
    have h1 : ‖κ‖ = 1 := by
      rw [hκ, norm_mul, Circle.norm_coe, one_mul, norm_pow, hN1, one_pow]
    have h2 := Complex.normSq_eq_norm_sq κ
    rw [h1, Complex.normSq_apply] at h2
    linarith
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hpq0 : (p : ℝ) + q ≠ 0 := by positivity
  have hcoef : ∀ a b : ℝ, ((p : ℂ) + q) * ((a / ((p : ℝ) + q) : ℝ) : ℂ) +
      p * ((b / (p : ℝ) : ℝ) : ℂ) * Complex.I = a + b * Complex.I := by
    intro a b
    have h1 : ((p : ℂ) + q) * ((a / ((p : ℝ) + q) : ℝ) : ℂ) = a := by
      rw [← Complex.ofReal_natCast p, ← Complex.ofReal_natCast q, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, mul_div_cancel₀ _ hpq0]
    have h2 : (p : ℂ) * ((b / (p : ℝ) : ℝ) : ℂ) = b := by
      rw [← Complex.ofReal_natCast p, ← Complex.ofReal_mul, mul_div_cancel₀ _ hp0]
    rw [h1, h2]
  obtain ⟨v, hv, -⟩ := exists_tangent_of_mem_zeroSet hp ((θ⁻¹ : Circle) : ℂ) hx
    (κ.im / ((p : ℝ) + q)) (κ.re / p)
  obtain ⟨w, hw, hw'⟩ := exists_tangent_of_mem_zeroSet hp ((θ⁻¹ : Circle) : ℂ) hx
    (κ.re / ((p : ℝ) + q)) (-κ.im / p)
  rw [← hκ, hcoef] at hv hw hw'
  have e1 : (κ * ((κ.im : ℂ) + (κ.re : ℂ) * Complex.I)).im = 1 := by
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  have e2 : (κ * ((κ.re : ℂ) + ((-κ.im : ℝ) : ℂ) * Complex.I)).im = 0 := by
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have e3 : (κ * ((κ.re : ℂ) + ((-κ.im : ℝ) : ℂ) * Complex.I)).re = 1 := by
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  rw [e1] at hv
  rw [e2] at hw
  rw [e3] at hw'
  refine isSurfaceWithEdgeAt_of_levelSet isOpen_univ (Set.mem_univ x)
    (contMDiff_lev_im p q ((θ⁻¹ : Circle) : ℂ)).contMDiffOn
    (contMDiff_lev_re p q ((θ⁻¹ : Circle) : ℂ)).contMDiffOn (v := v) (w := w)
    (by rw [hv]; exact (one_ne_zero : (1 : ℝ) ≠ 0)) hw
    (by rw [hw']; exact (one_ne_zero : (1 : ℝ) ≠ 0)) ?_ ?_
  · ext y
    simp only [Set.inter_univ, Set.mem_ofPred_eq]
    exact mem_closedFibre_iff p q θ y
  · ext y
    simp only [Set.inter_univ, Set.mem_ofPred_eq]
    exact mem_zeroSet_iff p q θ⁻¹ y

/-! ### The closure of the open fibre -/

/-- **The edge of a surface lies in the closure of its interior.**  If near the point `p` of `C`
the set `F` is a smooth surface with boundary curve `C`, then `p` is a limit of points of `F`
off `C`: in a chart flattening `F` onto a half-plane, move away from the edge. -/
theorem _root_.Knot.IsSurfaceWithEdgeAt.mem_closure_diff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F C : Set M} {p : M}
    (h : IsSurfaceWithEdgeAt F C p) (hp : p ∈ C) : p ∈ closure (F \ C) := by
  obtain ⟨φ, -, hpφ, hF, hC⟩ := h
  have hy : φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC ▸ Set.mem_image_of_mem φ ⟨hpφ, hp⟩
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε => φ p + ε • EuclideanSpace.single 1 1 with hc
  have hc0 : c 0 = φ p := by simp [hc]
  have hcont : Continuous c := by fun_prop
  have htend : Filter.Tendsto (fun ε => φ.symm (c ε)) (𝓝[>] 0) (𝓝 p) := by
    have h1 : ContinuousAt (fun ε => φ.symm (c ε)) 0 := by
      refine ContinuousAt.comp ?_ hcont.continuousAt
      rw [hc0]
      exact φ.continuousAt_symm hy.1
    have h2 : φ.symm (c 0) = p := by
      rw [hc0]
      exact φ.left_inv hpφ
    have h3 := h1.tendsto
    rw [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ε ∈ φ.target := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), c ε ∈ φ.target :=
      hcont.continuousAt.eventually_mem (φ.open_target.mem_nhds (by rw [hc0]; exact hy.1))
    exact h1.filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  have h0 : (c ε) 0 = 0 := by simp [hc, hy.2.1]
  have h1 : (c ε) 1 = ε := by simp [hc, hy.2.2]
  have hmem : c ε ∈ φ '' (φ.source ∩ F) := by
    rw [hF]
    exact ⟨hε, h0, by rw [h1]; exact hpos'.le⟩
  obtain ⟨q, ⟨hq, hqF⟩, hqc⟩ := hmem
  have hq' : φ.symm (c ε) = q := by
    rw [← hqc]
    exact φ.left_inv hq
  change φ.symm (c ε) ∈ F \ C
  rw [hq']
  refine ⟨hqF, fun hqC => ?_⟩
  have h2 : φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC ▸ Set.mem_image_of_mem φ ⟨hq, hqC⟩
  rw [hqc] at h2
  have h3 : (c ε) 1 = 0 := h2.2.2
  rw [h1] at h3
  exact hpos'.ne' h3

/-- The closed Milnor fibre is a closed subset of the three-sphere. -/
theorem isClosed_closedFibre (p q : ℕ) (θ : Circle) : IsClosed (closedFibre p q θ) := by
  have h : closedFibre p q θ =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).im = 0} ∩
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ (lev p q (θ⁻¹ : Circle) (z₁ x) (z₂ x)).re} :=
    Set.ext fun x => mem_closedFibre_iff p q θ x
  rw [h]
  exact (isClosed_eq (contMDiff_lev_im p q _).continuous continuous_const).inter
    (isClosed_le continuous_const (contMDiff_lev_re p q _).continuous)

/-- The closure of the open Milnor fibre over `θ`, the closed fibre with the zero set of
`Z₁ ^ p - Z₂ ^ q` removed, is the closed Milnor fibre, for a positive exponent `p`. -/
theorem closure_closedFibre_diff_zeroSet {p : ℕ} (hp : 0 < p) (q : ℕ) (θ : Circle) :
    closure (closedFibre p q θ \ zeroSet p q) = closedFibre p q θ := by
  refine Set.Subset.antisymm (closure_minimal Set.sdiff_subset (isClosed_closedFibre p q θ)) ?_
  intro x hx
  by_cases hx0 : x ∈ zeroSet p q
  · exact (isSurfaceWithEdgeAt_closedFibre hp θ hx0).mem_closure_diff hx0
  · exact subset_closure ⟨hx, hx0⟩

end Knot.Milnor
