/-
Left-invariant forms on the 3-sphere of unit quaternions: the extended Hessian and the curvature
of the multiples of the Maurer-Cartan form, polynomials in the sigmoid function, and the path of
connections of the standard instanton.
-/
import Canon.InstantonFloer.Perturbation
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Algebra.Polynomial

/-!
# Left-invariant forms on the 3-sphere

On the 3-sphere of unit quaternions with the round metric, whose Gram matrix in the
left-invariant frame is the identity, the left-invariant connections are the multiples `c θ` of
the Maurer-Cartan form `θ = x⁻¹ dx`, with components `c u_a`.  The curvature of `c θ` is
`2 c (c - 1) u_a` on `(e_{a+1}, e_{a+2})`, and the extended Hessian of `c θ` multiplies the pair
`(0, r θ)` by `4c - 2`.  So the flow equation `* ∂A/∂t + F_A = 0` for a path `A(t) = φ(t) θ` is
the logistic equation `φ' = 2 φ (1 - φ)`, which `φ(t) = 1 / (1 + exp(-2t))` solves: this path is
the standard instanton.

## Main definitions and results

* `SingularInstanton.thetaPair r`: the pair `(0, r θ)`.
* `SingularInstanton.extendedHessian_one_thetaPair`, `SingularInstanton.curvatureForm_smul_imUnit`:
  the extended Hessian and the curvature of `c θ`.
* `SingularInstanton.variation_zero`: the zero function of connections has variation zero.
* `SingularInstanton.extendedHessian_congr_sphere`: the extended Hessian on the sphere only sees the
  values of a pair on the sphere.
* `SingularInstanton.sigmoidStep`, `SingularInstanton.hasDerivAt_eval_sigmoid`: derivatives of
  polynomials in `φ`, and their exponential bounds.
* `SingularInstanton.standardInstanton`: the path `φ(t) θ`, with
  `SingularInstanton.deriv_standardInstanton_add_curvatureForm`, the flow equation.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric Polynomial

noncomputable section

namespace SingularInstanton

/-! ### The pairs `(0, r θ)` -/

/-- The pair `(0, r θ)` of the zero function and the multiple `r θ` of the Maurer-Cartan form
`θ = x⁻¹ dx`, whose components in the left-invariant frame are the constants `r u_a`. -/
def thetaPair (r : ℝ) : Pair := (0, fun a _ => r • imUnit a)

/-- The pairs `(0, r θ)` add. -/
theorem thetaPair_add (r r' : ℝ) : thetaPair r + thetaPair r' = thetaPair (r + r') := by
  refine Prod.ext ?_ ?_
  · funext x
    simp [thetaPair]
  · funext a x
    simp [thetaPair, add_smul]

/-- The time derivative of the function of the path `(0, g(t) θ)` is zero. -/
theorem deriv_thetaPair_fst (g : ℝ → ℝ) (t : ℝ) (x : ℍ[ℝ]) :
    deriv (fun s => (thetaPair (g s)).1 x) t = 0 := by
  simp [thetaPair]

/-- The time derivative of the 1-form of the path `(0, g(t) θ)` has the components
`g'(t) u_a`. -/
theorem deriv_thetaPair_snd {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) (a : Fin 3)
    (x : ℍ[ℝ]) : deriv (fun s => (thetaPair (g s)).2 a x) t = g' • imUnit a :=
  (h.smul_const (imUnit a)).deriv

/-- For the round metric, whose Gram matrix in the left-invariant frame is the identity, the
Hodge star of a 1-form has the components of the 1-form. -/
theorem starOne_one (b : Form) : starOne 1 b = b := by
  funext a x
  simp [starOne, Matrix.one_apply]

/-- For the round metric, the Hodge star of a 2-form has the components of the 2-form. -/
theorem starTwo_one (β : Form) : starTwo 1 β = β := by
  funext a x
  simp [starTwo, Matrix.one_apply]

/-- The extended Hessian of the left-invariant connection `c θ` for the round metric carries
`(0, r θ)` to `(0, (4c - 2) r θ)`. -/
theorem extendedHessian_one_thetaPair (c r : ℝ) :
    extendedHessian 1 (fun a _ => c • imUnit a) (thetaPair r) = thetaPair ((4 * c - 2) * r) := by
  refine Prod.ext ?_ ?_
  · funext x
    simp only [extendedHessian, thetaPair, starOne_one, covDiv, Ring.lie_def, frameDeriv_const,
      Pi.one_apply, Matrix.det_one, Real.sqrt_one, inv_one, one_smul, zero_add, Pi.zero_apply]
    simp [smul_comm r c]
  · funext a x
    simp only [extendedHessian, thetaPair, starTwo_one, covCurl, covDeriv, Ring.lie_def,
      frameDeriv_const, Pi.zero_apply, mul_zero, zero_mul, sub_zero, zero_sub, add_zero]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      imUnit_mul_succ, imUnit_mul_pred,
      show frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 from frameDeriv_const a (0 : ℍ[ℝ]) x]
    module

/-- The extended Hessian of the zero connection for the round metric on `(0, r θ)`. -/
theorem extendedHessian_one_zero_thetaPair (r : ℝ) :
    extendedHessian 1 0 (thetaPair r) = thetaPair (-2 * r) := by
  have h := extendedHessian_one_thetaPair 0 r
  have h0 : (fun (a : Fin 3) (_ : ℍ[ℝ]) => (0 : ℝ) • imUnit a) = (0 : Form) := by
    funext a x
    simp
  rw [h0] at h
  rw [h]
  norm_num

/-- The iterates of the extended Hessian of the zero connection for the round metric multiply
`(0, r θ)` by the powers of `-2`. -/
theorem iterate_extendedHessian_one_zero_thetaPair (l : ℕ) (r : ℝ) :
    (extendedHessian 1 0)^[l] (thetaPair r) = thetaPair ((-2) ^ l * r) := by
  induction l generalizing r with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply, extendedHessian_one_zero_thetaPair, ih]
    congr 1
    ring

/-- The pointwise norm of `(0, r θ)` for the round metric is `√3 |r|`. -/
theorem pairNorm_one_thetaPair (r : ℝ) (x : ℍ[ℝ]) :
    pairNorm 1 (thetaPair r) x = Real.sqrt 3 * |r| := by
  have h : ∀ a : Fin 3, ⟪r • imUnit a, r • imUnit a⟫ = r ^ 2 := fun a => by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [pairNorm, thetaPair, Pi.one_apply, inv_one, Matrix.one_apply, Pi.zero_apply, norm_zero]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, h]
  rw [show (0 : ℝ) ^ 2 + ∑ _a : Fin 3, r ^ 2 = 3 * r ^ 2 by simp]
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

/-- The pair `(0, r θ)` is a smooth orbifold pair for the round metric and the zero connection,
on every subset of the sphere. -/
theorem isOrbifoldSmooth_thetaPair (V : Set ℍ[ℝ]) (r : ℝ) :
    IsOrbifoldSmooth V 1 0 (thetaPair r) := by
  refine ⟨contDiffOn_const, fun a => contDiffOn_const, fun x _ => ⟨rfl, fun a => ?_⟩,
    fun l => ⟨Real.sqrt 3 * |(-2) ^ l * r|, fun x _ => ?_⟩⟩
  · show (r • imUnit a).re = 0
    rw [Quaternion.re_smul, re_imUnit, smul_zero]
  · rw [iterate_extendedHessian_one_zero_thetaPair, pairNorm_one_thetaPair]

/-- The curvature of the left-invariant connection `c θ`: its component on `(e_{a+1}, e_{a+2})`
is `2 c (c - 1) u_a`. -/
theorem curvatureForm_smul_imUnit (c : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b _ => c • imUnit b) a x = (2 * c * (c - 1)) • imUnit a := by
  have hl := lie_imUnit a
  rw [Ring.lie_def] at hl
  rw [curvatureForm, frameDeriv_const, frameDeriv_const, Ring.lie_def, smul_mul_smul_comm,
    smul_mul_smul_comm, ← smul_sub, hl]
  module

/-! ### The zero pair and the zero perturbation -/

/-- The zero connection is flat. -/
theorem curvatureForm_zero (a : Fin 3) (x : ℍ[ℝ]) : curvatureForm 0 a x = 0 := by
  have h := curvatureForm_smul_imUnit 0 a x
  have h0 : (fun (b : Fin 3) (_ : ℍ[ℝ]) => (0 : ℝ) • imUnit b) = (0 : Form) := by
    funext b y
    simp
  rw [h0] at h
  rw [h]
  simp

/-- The Hodge star of the zero 1-form is zero. -/
theorem starOne_zero (G : Gram) : starOne G 0 = 0 := by
  funext a x
  simp [starOne]

/-- The Hodge star of the zero 2-form is zero. -/
theorem starTwo_zero (G : Gram) : starTwo G 0 = 0 := by
  funext a x
  simp [starTwo]

/-- The extended Hessian of any connection vanishes on the zero pair. -/
theorem extendedHessian_zero (G : Gram) (A : Form) : extendedHessian G A 0 = 0 := by
  have h0 : ∀ (a : Fin 3) (x : ℍ[ℝ]), frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := fun a x =>
    frameDeriv_const a (0 : ℍ[ℝ]) x
  refine Prod.ext ?_ ?_
  · funext x
    simp [extendedHessian, starOne_zero, covDiv, h0, Ring.lie_def]
  · funext a x
    have hc : covCurl A 0 = 0 := by
      funext b y
      simp [covCurl, h0, Ring.lie_def]
    simp [extendedHessian, covDeriv, h0, Ring.lie_def, hc, starTwo_zero]

/-- The zero pair has pointwise norm zero. -/
theorem pairNorm_zero (G : Gram) (x : ℍ[ℝ]) : pairNorm G 0 x = 0 := by
  simp [pairNorm]

/-- The zero function of connections has variation zero on every open subset `V = U ∩ S³` of
the sphere. -/
theorem variation_zero {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (B : Form) :
    variation V (fun _ => 0) B = 0 := by
  have h0 : IsVariation V (fun _ => 0) B 0 := by
    refine ⟨fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl, fun b _ _ _ => ?_⟩
    have h : (sphereIntegral fun x => ∑ a, ⟪(0 : Form) a x, b a x⟫) = 0 := by
      simp [sphereIntegral]
    rw [h]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hex : ∃ ν, IsVariation V (fun _ => 0) B ν := ⟨0, h0⟩
  rw [variation, dif_pos hex]
  have h := Classical.choose_spec hex
  exact form_eq_of_forall_sphere_integral_eq hU hV h.1 h0.1 h.2.1 h0.2.1 h.2.2.1 h0.2.2.1
    fun b hb1 hb2 hb3 => (h.2.2.2 b hb1 hb2 hb3).unique (h0.2.2.2 b hb1 hb2 hb3)

/-- The zero function of connections has variation zero on the whole sphere. -/
theorem variation_zero_sphere (B : Form) : variation (sphere 0 1) (fun _ => 0) B = 0 :=
  variation_zero isOpen_univ (Set.univ_inter _).symm B

/-- Without perturbation, over the whole sphere, the extended Hessian of the perturbed functional
is the extended Hessian of the connection. -/
theorem perturbedHessian_zero_sphere (G : Gram) (B : Form) (u : Pair) :
    perturbedHessian (sphere 0 1) G (fun _ => 0) B u = extendedHessian G B u := by
  have h : (fun (a : Fin 3) (x : ℍ[ℝ]) =>
      deriv (fun s : ℝ => variation (sphere 0 1) (fun _ => 0) (B + s • u.2) a x) 0) =
        (0 : Form) := by
    funext a x
    simp [variation_zero_sphere]
  rw [perturbedHessian, h, starTwo_zero]
  exact add_zero _

/-! ### Values on the sphere -/

/-- The derivative along the frame at a point of the sphere only depends on the values of the
function on the sphere. -/
theorem frameDeriv_congr_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 3)
    {f g : ℍ[ℝ] → F} (h : ∀ y : ℍ[ℝ], ‖y‖ = 1 → f y = g y) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a f x = frameDeriv a g x := by
  have h1 : (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) =
      fun s : ℝ => g (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) :=
    funext fun s => h _ ((norm_frameCurve a x s).trans hx)
  rw [frameDeriv, h1, frameDeriv]

/-- The extension that is constant along rays of a function that is smooth on an open subset
`U ∩ S³` of the sphere is smooth near every point of that subset. -/
theorem SmoothOn.contDiffAt_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) {x : ℍ[ℝ]} (hx : x ∈ V) :
    ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) x := by
  subst hV
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx.2
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx1
  have hfix : ‖x‖⁻¹ • x = x := by rw [hx1, inv_one, one_smul]
  have hN := contDiffAt_inv_norm_smul hx0
  have hW : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ U ∩ sphere 0 1} ∈ nhds x := by
    filter_upwards [hN.continuousAt.preimage_mem_nhds (hU.mem_nhds (hfix.symm ▸ hx.1)),
      isOpen_ne.mem_nhds hx0] with y hy hy0
    exact ⟨hy, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0)⟩
  exact (hf x (mem_of_mem_nhds hW)).contDiffAt hW

/-- The derivative along the frame, at a point of the sphere, of the extension of a function
that is constant along rays is that of the function. -/
theorem frameDeriv_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 3)
    (f : ℍ[ℝ] → F) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) x = frameDeriv a f x :=
  frameDeriv_congr_sphere a (fun y hy => by rw [hy, inv_one, one_smul]) hx

/-- The values on the sphere of the extended Hessian of a pair only depend on the values of the
pair on the sphere. -/
theorem extendedHessian_congr_sphere (G : Gram) (A : Form) {u u' : Pair}
    (h : ∀ y : ℍ[ℝ], ‖y‖ = 1 → u.1 y = u'.1 y ∧ ∀ a, u.2 a y = u'.2 a y) (x : ℍ[ℝ])
    (hx : ‖x‖ = 1) :
    (extendedHessian G A u).1 x = (extendedHessian G A u').1 x ∧
      ∀ a, (extendedHessian G A u).2 a x = (extendedHessian G A u').2 a x := by
  have hs : ∀ (a : Fin 3) (y : ℍ[ℝ]), ‖y‖ = 1 → starOne G u.2 a y = starOne G u'.2 a y :=
    fun a y hy => by simp only [starOne, (h y hy).2]
  have hd : ∀ a b : Fin 3, frameDeriv a (u.2 b) x = frameDeriv a (u'.2 b) x := fun a b =>
    frameDeriv_congr_sphere a (fun y hy => (h y hy).2 b) hx
  refine ⟨?_, fun a => ?_⟩
  · simp only [extendedHessian, covDiv]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frameDeriv_congr_sphere a (hs a) hx, hs a x hx]
  · simp only [extendedHessian, starTwo, covCurl, covDeriv, hd, (h x hx).2, (h x hx).1,
      frameDeriv_congr_sphere a (fun y hy => (h y hy).1) hx]

/-- The values on the sphere of the iterates of the extended Hessian on a pair only depend on
the values of the pair on the sphere. -/
theorem iterate_extendedHessian_congr_sphere (G : Gram) (A : Form) (l : ℕ) {u u' : Pair}
    (h : ∀ y : ℍ[ℝ], ‖y‖ = 1 → u.1 y = u'.1 y ∧ ∀ a, u.2 a y = u'.2 a y) (x : ℍ[ℝ])
    (hx : ‖x‖ = 1) :
    ((extendedHessian G A)^[l] u).1 x = ((extendedHessian G A)^[l] u').1 x ∧
      ∀ a, ((extendedHessian G A)^[l] u).2 a x = ((extendedHessian G A)^[l] u').2 a x := by
  induction l generalizing u u' x with
  | zero => exact h x hx
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (extendedHessian_congr_sphere G A h) x hx

/-! ### Convergence for the round metric -/

/-- For the round metric, the components of the 1-form of a pair are bounded by the pointwise
norm of the pair. -/
theorem norm_snd_le_pairNorm_one (u : Pair) (a : Fin 3) (x : ℍ[ℝ]) :
    ‖u.2 a x‖ ≤ pairNorm 1 u x := by
  have h : pairNorm 1 u x = Real.sqrt (‖u.1 x‖ ^ 2 + ∑ b, ‖u.2 b x‖ ^ 2) := by
    simp only [pairNorm, Pi.one_apply, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, real_inner_self_eq_norm_sq]
  rw [h]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖u.2 a x‖ ^ 2 ≤ ∑ b, ‖u.2 b x‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖u.2 b x‖ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  nlinarith [sq_nonneg ‖u.1 x‖]

/-- If the pairs `(0, b(t))` are bounded at the point `x`, in the pointwise norm of the round
metric, by a multiple of `exp(-δ |t|)` for `t ≥ 0`, then the components of `b(t)` at `x` tend to
zero for `t → +∞`. -/
theorem tendsto_atTop_of_pairNorm_le {b : ℝ → Form} {γ : ℝ → ℍ[ℝ] → ℍ[ℝ]} {δ C : ℝ} (hδ : 0 < δ)
    {x : ℍ[ℝ]} (h : ∀ t : ℝ, 0 ≤ t → pairNorm 1 (γ t, b t) x ≤ C * Real.exp (-δ * |t|))
    (a : Fin 3) : Filter.Tendsto (fun t => b t a x) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun t : ℝ => -δ * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have h3 := h t ht
  rw [abs_of_nonneg ht] at h3
  exact (norm_snd_le_pairNorm_one (γ t, b t) a x).trans h3

/-- If the pairs `(0, b(t))` are bounded at the point `x`, in the pointwise norm of the round
metric, by a multiple of `exp(-δ |t|)` for `t ≤ 0`, then the components of `b(t)` at `x` tend to
zero for `t → -∞`. -/
theorem tendsto_atBot_of_pairNorm_le {b : ℝ → Form} {γ : ℝ → ℍ[ℝ] → ℍ[ℝ]} {δ C : ℝ} (hδ : 0 < δ)
    {x : ℍ[ℝ]} (h : ∀ t : ℝ, t ≤ 0 → pairNorm 1 (γ t, b t) x ≤ C * Real.exp (-δ * |t|))
    (a : Fin 3) : Filter.Tendsto (fun t => b t a x) Filter.atBot (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => C * Real.exp (δ * t)) Filter.atBot (nhds 0) := by
    have h2 : Filter.Tendsto (fun t : ℝ => δ * t) Filter.atBot Filter.atBot :=
      Filter.tendsto_id.const_mul_atBot hδ
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
  have h3 := h t ht
  rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg] at h3
  exact (norm_snd_le_pairNorm_one (γ t, b t) a x).trans h3


/-! ### Polynomials in the sigmoid function -/

/-- The polynomial `2 X (1 - X) P'`: if `φ(t) = σ(2t)` for the sigmoid function `σ`, so that
`φ' = 2 φ (1 - φ)`, then the derivative of `P(φ(t))` is the value of this polynomial at
`φ(t)`. -/
def sigmoidStep (P : ℝ[X]) : ℝ[X] := C 2 * X * (1 - X) * derivative P

/-- For `φ(t) = σ(2t)`, the derivative of `P(φ(t))` is the value at `φ(t)` of the polynomial
`sigmoidStep P`. -/
theorem hasDerivAt_eval_sigmoid (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun s => P.eval (Real.sigmoid (2 * s)))
      ((sigmoidStep P).eval (Real.sigmoid (2 * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sigmoid (2 * s))
      (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) t := by
    have h := (Real.hasDerivAt_sigmoid (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    rw [mul_one] at h
    exact h
  have h2 := (P.hasDerivAt (Real.sigmoid (2 * t))).comp t h1
  have h3 : (sigmoidStep P).eval (Real.sigmoid (2 * t)) =
      P.derivative.eval (Real.sigmoid (2 * t)) *
        (Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) * 2) := by
    simp only [sigmoidStep, eval_mul, eval_C, eval_X, eval_sub, eval_one]
    ring
  rw [h3]
  exact h2

/-- The iterates of `sigmoidStep` on a polynomial divisible by `X` are divisible by `X`. -/
theorem X_dvd_iterate_sigmoidStep {P : ℝ[X]} (h : X ∣ P) (j : ℕ) : X ∣ sigmoidStep^[j] P := by
  cases j with
  | zero => exact h
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact Dvd.intro_left _ rfl |>.mul_right _ |>.mul_right _

/-- The iterates of `sigmoidStep` on a polynomial divisible by `1 - X` are divisible by
`1 - X`. -/
theorem one_sub_X_dvd_iterate_sigmoidStep {P : ℝ[X]} (h : (1 - X) ∣ P) (j : ℕ) :
    (1 - X) ∣ sigmoidStep^[j] P := by
  cases j with
  | zero => exact h
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact (Dvd.intro_left _ rfl).mul_right _

/-- The sigmoid function is bounded by the exponential function. -/
theorem sigmoid_le_exp (s : ℝ) : Real.sigmoid s ≤ Real.exp s := by
  rw [Real.sigmoid_def, inv_le_iff_one_le_mul₀ (by positivity), mul_add, ← Real.exp_add]
  simp [Real.exp_nonneg]

/-- A polynomial divisible by `X`, evaluated on the sigmoid function, is bounded by a multiple of
`exp s`. -/
theorem exists_abs_eval_sigmoid_le_of_X_dvd {Q : ℝ[X]} (h : X ∣ Q) :
    ∃ C, ∀ s, |Q.eval (Real.sigmoid s)| ≤ C * Real.exp s := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (R.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, fun s => ?_⟩
  rw [eval_mul, eval_X, abs_mul, abs_of_pos (Real.sigmoid_pos s), mul_comm]
  have h2 : |R.eval (Real.sigmoid s)| ≤ C :=
    hC _ ⟨(Real.sigmoid_pos s).le, Real.sigmoid_le_one s⟩
  exact mul_le_mul h2 (sigmoid_le_exp s) (Real.sigmoid_pos s).le hC0

/-- A polynomial divisible by `1 - X`, evaluated on the sigmoid function, is bounded by a
multiple of `exp (-s)`. -/
theorem exists_abs_eval_sigmoid_le_of_one_sub_X_dvd {Q : ℝ[X]} (h : (1 - X) ∣ Q) :
    ∃ C, ∀ s, |Q.eval (Real.sigmoid s)| ≤ C * Real.exp (-s) := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (R.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, fun s => ?_⟩
  have h1 : 1 - Real.sigmoid s = Real.sigmoid (-s) := (Real.sigmoid_neg s).symm
  rw [eval_mul, eval_sub, eval_one, eval_X, abs_mul, h1, abs_of_pos (Real.sigmoid_pos (-s)),
    mul_comm]
  have h2 : |R.eval (Real.sigmoid s)| ≤ C :=
    hC _ ⟨(Real.sigmoid_pos s).le, Real.sigmoid_le_one s⟩
  exact mul_le_mul h2 (sigmoid_le_exp (-s)) (Real.sigmoid_pos (-s)).le hC0

/-! ### The standard instanton -/

/-- The standard instanton on the cylinder `ℝ × S³` in temporal gauge: the path
`A(t) = φ(t) θ` of left-invariant connections, where `θ = x⁻¹ dx` is the Maurer-Cartan form and
`φ(t) = 1 / (1 + exp(-2t))`. -/
def standardInstanton (t : ℝ) : Form := fun a _ => Real.sigmoid (2 * t) • imUnit a

/-- The time derivative of the standard instanton: `∂A/∂t = 2 φ (1 - φ) θ`. -/
theorem hasDerivAt_standardInstanton (t : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    HasDerivAt (fun s => standardInstanton s a x)
      ((2 * Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t))) • imUnit a) t := by
  have h := hasDerivAt_eval_sigmoid X t
  simp only [eval_X] at h
  have h2 := h.smul_const (imUnit a)
  have h3 : (sigmoidStep X).eval (Real.sigmoid (2 * t)) =
      2 * Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) := by
    simp [sigmoidStep]
  rw [h3] at h2
  exact h2

/-- The standard instanton solves the flow equation `∂A/∂t + F_A = 0` of the round metric. -/
theorem deriv_standardInstanton_add_curvatureForm (t : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    deriv (fun s => standardInstanton s a x) t + curvatureForm (standardInstanton t) a x = 0 := by
  rw [(hasDerivAt_standardInstanton t a x).deriv,
    show standardInstanton t = fun b _ => Real.sigmoid (2 * t) • imUnit b from rfl,
    curvatureForm_smul_imUnit]
  module

/-- The standard instanton is smooth on the cylinder. -/
theorem contDiff_standardInstanton (a : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => standardInstanton p.1 a (‖p.2‖⁻¹ • p.2) :=
  ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_fst)).smul contDiff_const

/-- At the time `0` the standard instanton is the connection `θ / 2`. -/
theorem standardInstanton_zero :
    standardInstanton 0 = fun a _ => (1 / 2 : ℝ) • imUnit a := by
  funext a x
  simp [standardInstanton, Real.sigmoid_zero]

end SingularInstanton
