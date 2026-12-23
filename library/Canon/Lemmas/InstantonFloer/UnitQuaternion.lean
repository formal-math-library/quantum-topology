/-
Lemmas on the imaginary units of the quaternions and on derivatives along the left-invariant
frame of the 3-sphere of unit quaternions.
-/
import Canon.InstantonFloer.UnitQuaternion
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The imaginary units and the left-invariant frame: lemmas

The multiplication table of the imaginary units `u₀ = i`, `u₁ = j`, `u₂ = k` of the quaternions,
and the rules for the derivative `SingularInstanton.frameDeriv a f x` of a function `f` along the
left-invariant vector field `e_a`, whose value at `x` is `x u_a`: constants, linear maps,
products, and functions of the norm.  The last section treats the linear equation `u' = -α u` of
parallel transport: uniqueness of its solutions, a coefficient with a jump for which there is no
solution, and the solution for a constant multiple of a square root of `-1` along a great
circle.
-/

open scoped Quaternion Topology

namespace SingularInstanton

/-! ### The imaginary units -/

/-- The imaginary units have square `-1`. -/
theorem imUnit_mul_self (a : Fin 3) : imUnit a * imUnit a = -1 := by
  fin_cases a
  · show (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1
    ext <;> simp
  · show (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -1
    ext <;> simp
  · show (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1⟩ = -1
    ext <;> simp

/-- The product of two consecutive imaginary units is the third one: `j k = i`, `k i = j`,
`i j = k`. -/
theorem imUnit_mul_succ (a : Fin 3) : imUnit (a + 1) * imUnit (a + 2) = imUnit a := by
  fin_cases a
  · show (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1⟩ = (⟨0, 1, 0, 0⟩ : ℍ[ℝ])
    ext <;> simp
  · show (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = (⟨0, 0, 1, 0⟩ : ℍ[ℝ])
    ext <;> simp
  · show (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = (⟨0, 0, 0, 1⟩ : ℍ[ℝ])
    ext <;> simp

/-- The product of two consecutive imaginary units in the reverse order is minus the third one:
`k j = -i`, `i k = -j`, `j i = -k`. -/
theorem imUnit_mul_pred (a : Fin 3) : imUnit (a + 2) * imUnit (a + 1) = -imUnit a := by
  fin_cases a
  · show (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -(⟨0, 1, 0, 0⟩ : ℍ[ℝ])
    ext <;> simp
  · show (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1⟩ = -(⟨0, 0, 1, 0⟩ : ℍ[ℝ])
    ext <;> simp
  · show (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -(⟨0, 0, 0, 1⟩ : ℍ[ℝ])
    ext <;> simp

/-- The commutator of two consecutive imaginary units is twice the third one: `[j, k] = 2 i`,
`[k, i] = 2 j`, `[i, j] = 2 k`. -/
theorem lie_imUnit (a : Fin 3) : ⁅imUnit (a + 1), imUnit (a + 2)⁆ = (2 : ℝ) • imUnit a := by
  rw [Ring.lie_def, imUnit_mul_succ, imUnit_mul_pred, sub_neg_eq_add, two_smul]

/-- The conjugate of an imaginary unit is its negative. -/
theorem star_imUnit (a : Fin 3) : star (imUnit a) = -imUnit a := by
  fin_cases a
  · show star (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = -(⟨0, 1, 0, 0⟩ : ℍ[ℝ])
    ext <;> simp
  · show star (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -(⟨0, 0, 1, 0⟩ : ℍ[ℝ])
    ext <;> simp
  · show star (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) = -(⟨0, 0, 0, 1⟩ : ℍ[ℝ])
    ext <;> simp

/-- The imaginary units are not zero. -/
theorem imUnit_ne_zero (a : Fin 3) : imUnit a ≠ 0 := by
  intro h
  have h2 := imUnit_mul_self a
  rw [h] at h2
  simp at h2

/-- The imaginary units have real part zero. -/
theorem re_imUnit (a : Fin 3) : (imUnit a).re = 0 := by
  fin_cases a <;> rfl

/-- The imaginary units have norm one. -/
theorem norm_imUnit (a : Fin 3) : ‖imUnit a‖ = 1 := by
  have h : ‖imUnit a‖ * ‖imUnit a‖ = 1 := by
    rw [← norm_mul, imUnit_mul_self, norm_neg, norm_one]
  nlinarith [norm_nonneg (imUnit a)]

/-- A unit quaternion times its conjugate is `1`. -/
theorem mul_star_of_norm_eq_one {w : ℍ[ℝ]} (hw : ‖w‖ = 1) : w * star w = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hw]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
theorem star_mul_of_norm_eq_one {w : ℍ[ℝ]} (hw : ‖w‖ = 1) : star w * w = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hw]
  simp

/-- The inner product of two quaternions in their four components. -/
theorem inner_eq_components (p q : ℍ[ℝ]) :
    inner ℝ p q = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- The tangent vector `∑ c_a e_a` at a point `x` of the sphere has the round length squared
`∑ c_a²`. -/
theorem norm_sq_sum_smul_mul_imUnit {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (c : Fin 3 → ℝ) :
    ‖∑ a, c a • (x * imUnit a)‖ ^ 2 = c ⬝ᵥ c := by
  have h1 : ∑ a, c a • (x * imUnit a) = x * ∑ a, c a • imUnit a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (mul_smul_comm _ _ _).symm
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [h1, norm_mul, hx, one_mul, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    Fin.sum_univ_three]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, e0.1,
    e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2, e2.1, e2.2.1, e2.2.2.1,
    e2.2.2.2, dotProduct, Fin.sum_univ_three, smul_eq_mul]
  ring

/-! ### The curves of the frame -/

/-- The curve `s ↦ x (cos s + sin s u)` starts at `x`. -/
theorem frameCurve_zero (x u : ℍ[ℝ]) :
    x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • u) = x := by
  simp

/-- The curve `s ↦ x (cos s + sin s u)` has velocity `x u` at `s = 0`. -/
theorem hasDerivAt_frameCurve (x u : ℍ[ℝ]) :
    HasDerivAt (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • u)) (x * u) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • u)
      ((-Real.sin 0) • (1 : ℍ[ℝ]) + Real.cos 0 • u) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add ((Real.hasDerivAt_sin 0).smul_const u)
  simpa using h1.const_mul x

/-- For an imaginary unit `u`, the quaternion `cos s + sin s u` has norm one. -/
theorem norm_cos_add_sin_imUnit (a : Fin 3) (s : ℝ) :
    ‖Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a‖ = 1 := by
  have h : ‖Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, Quaternion.imI_add,
      Quaternion.imI_smul, Quaternion.imI_one, Quaternion.imJ_add, Quaternion.imJ_smul,
      Quaternion.imJ_one, Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_one]
    fin_cases a
    · show (Real.cos s • (1 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (1 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 = 1
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq s]
    · show (Real.cos s • (1 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (1 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 = 1
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq s]
    · show (Real.cos s • (1 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (0 : ℝ)) ^ 2 +
        (Real.cos s • (0 : ℝ) + Real.sin s • (1 : ℝ)) ^ 2 = 1
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq s]
  nlinarith [norm_nonneg (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)]

/-- The curves of the frame stay on the sphere through their starting point. -/
theorem norm_frameCurve (a : Fin 3) (x : ℍ[ℝ]) (s : ℝ) :
    ‖x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)‖ = ‖x‖ := by
  rw [norm_mul, norm_cos_add_sin_imUnit, mul_one]

/-- The curves of the frame are one-parameter groups: following the curve through `x` for the
time `s` and then for the time `τ` is following it for the time `s + τ`. -/
theorem frameCurve_mul (a : Fin 3) (x : ℍ[ℝ]) (s τ : ℝ) :
    x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) *
        (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit a) =
      x * (Real.cos (s + τ) • (1 : ℍ[ℝ]) + Real.sin (s + τ) • imUnit a) := by
  rw [mul_assoc]
  congr 1
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, imUnit_mul_self,
    Real.cos_add, Real.sin_add]
  module

/-! ### Derivatives along the frame -/

/-- The derivative along `e_a` of a function that is differentiable at `x`, with derivative `f'`
there, is `f' (x u_a)`. -/
theorem hasDerivAt_comp_frameCurve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 3) {f : ℍ[ℝ] → F} {f' : ℍ[ℝ] →L[ℝ] F} {x : ℍ[ℝ]} (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
      (f' (x * imUnit a)) 0 := by
  have hf' : HasFDerivAt f f' (x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit a)) := by
    rw [frameCurve_zero]
    exact hf
  exact hf'.comp_hasDerivAt 0 (hasDerivAt_frameCurve x (imUnit a))

/-- The derivative along `e_a` of a function that is differentiable at `x`, with derivative `f'`
there, is `f' (x u_a)`. -/
theorem frameDeriv_eq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 3) {f : ℍ[ℝ] → F} {f' : ℍ[ℝ] →L[ℝ] F} {x : ℍ[ℝ]} (hf : HasFDerivAt f f' x) :
    frameDeriv a f x = f' (x * imUnit a) :=
  (hasDerivAt_comp_frameCurve a hf).deriv

/-- The derivative of a constant function along the frame is zero. -/
theorem frameDeriv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 3) (c : F)
    (x : ℍ[ℝ]) : frameDeriv a (fun _ => c) x = 0 := by
  simp [frameDeriv]

/-- The derivative of a continuous linear map `L` along `e_a` at `x` is `L (x u_a)`. -/
theorem frameDeriv_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 3)
    (L : ℍ[ℝ] →L[ℝ] F) (x : ℍ[ℝ]) : frameDeriv a L x = L (x * imUnit a) :=
  frameDeriv_eq_of_hasFDerivAt a L.hasFDerivAt

/-- The frame: the derivative of the coordinate function along `e_a` at `x` is `x u_a`. -/
theorem frameDeriv_id (a : Fin 3) (x : ℍ[ℝ]) : frameDeriv a (fun y => y) x = x * imUnit a :=
  (hasDerivAt_frameCurve x (imUnit a)).deriv

/-- The derivative of `y ↦ y c` along `e_a` at `x` is `x u_a c`. -/
theorem frameDeriv_mul_const (a : Fin 3) (c x : ℍ[ℝ]) :
    frameDeriv a (fun y => y * c) x = x * imUnit a * c :=
  ((hasDerivAt_frameCurve x (imUnit a)).mul_const c).deriv

/-- The real part of a differentiable curve of quaternions is differentiable, with derivative the
real part of the velocity. -/
theorem hasDerivAt_re {γ : ℝ → ℍ[ℝ]} {γ' : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (γ s).re) γ'.re t := by
  have h1 : HasDerivAt (fun s => innerSL ℝ (1 : ℍ[ℝ]) (γ s)) (innerSL ℝ (1 : ℍ[ℝ]) γ') t :=
    (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t h
  have e : ∀ q : ℍ[ℝ], innerSL ℝ (1 : ℍ[ℝ]) q = q.re := fun q => by
    simp [Quaternion.inner_def]
  simp only [e] at h1
  exact h1

/-- The conjugate of a differentiable curve of quaternions is differentiable, with derivative the
conjugate of the velocity. -/
theorem hasDerivAt_star {γ : ℝ → ℍ[ℝ]} {γ' : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => star (γ s)) (star γ') t := by
  have h1 : HasDerivAt (fun s => ((2 * (γ s).re : ℝ) : ℍ[ℝ]) - γ s)
      (((2 * γ'.re : ℝ) : ℍ[ℝ]) - γ') t := by
    have h2 : HasDerivAt (fun s => (2 * (γ s).re) • (1 : ℍ[ℝ])) ((2 * γ'.re) • (1 : ℍ[ℝ])) t :=
      ((hasDerivAt_re h).const_mul 2).smul_const (1 : ℍ[ℝ])
    have h3 : ∀ r : ℝ, r • (1 : ℍ[ℝ]) = (r : ℍ[ℝ]) := fun r => by
      rw [← Quaternion.coe_mul_eq_smul, mul_one]
    simp only [h3] at h2
    exact h2.sub h
  simpa [Quaternion.star_eq_two_re_sub] using h1

/-- The derivative of `y ↦ y.re • v` along `e_a` at `x` is `(x u_a).re • v`. -/
theorem frameDeriv_re_smul (a : Fin 3) (v x : ℍ[ℝ]) :
    frameDeriv a (fun y => y.re • v) x = (x * imUnit a).re • v :=
  ((hasDerivAt_re (hasDerivAt_frameCurve x (imUnit a))).smul_const v).deriv

/-- The derivative of `y ↦ (y w).re • v` along `e_a` at `x` is `(x u_a w).re • v`. -/
theorem frameDeriv_mul_re_smul (a : Fin 3) (w v x : ℍ[ℝ]) :
    frameDeriv a (fun y => (y * w).re • v) x = (x * imUnit a * w).re • v :=
  ((hasDerivAt_re ((hasDerivAt_frameCurve x (imUnit a)).mul_const w)).smul_const v).deriv

/-- The derivative of the conjugation along `e_a` at `x` is `-u_a x*`. -/
theorem frameDeriv_star (a : Fin 3) (x : ℍ[ℝ]) :
    frameDeriv a (fun y => star y) x = -(imUnit a * star x) := by
  rw [frameDeriv, (hasDerivAt_star (hasDerivAt_frameCurve x (imUnit a))).deriv, star_mul,
    star_imUnit, neg_mul]

/-- The product rule along the frame, for functions differentiable at `x`. -/
theorem frameDeriv_mul (a : Fin 3) {g h : ℍ[ℝ] → ℍ[ℝ]} {x : ℍ[ℝ]} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    frameDeriv a (fun y => g y * h y) x = frameDeriv a g x * h x + g x * frameDeriv a h x := by
  have h1 := hasDerivAt_comp_frameCurve a hg.hasFDerivAt
  have h2 := hasDerivAt_comp_frameCurve a hh.hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ =>
      g (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) *
        h (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) _ 0 := h1.mul h2
  simp only [frameCurve_zero] at h3
  rw [frameDeriv, h3.deriv, frameDeriv_eq_of_hasFDerivAt a hg.hasFDerivAt,
    frameDeriv_eq_of_hasFDerivAt a hh.hasFDerivAt]

/-- A function of the norm is constant along the frame. -/
theorem frameDeriv_comp_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 3)
    (φ : ℝ → F) (x : ℍ[ℝ]) : frameDeriv a (fun y => φ ‖y‖) x = 0 := by
  simp only [frameDeriv, norm_frameCurve]
  exact deriv_const _ _

/-! ### The equation of parallel transport -/

/-- Two solutions of the linear equation `u' = -α u` with the same value at `0` agree on `[0, T]`,
if `α` is bounded on `[0, T)`. -/
theorem eqOn_of_hasDerivAt_neg_mul {α : ℝ → ℍ[ℝ]} {K T : ℝ}
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖α τ‖ ≤ K) {u v : ℝ → ℍ[ℝ]}
    (hu : ∀ τ, HasDerivAt u (-(α τ) * u τ) τ) (hv : ∀ τ, HasDerivAt v (-(α τ) * v τ) τ)
    (h0 : u 0 = v 0) : Set.EqOn u v (Set.Icc 0 T) := by
  have hL : ∀ τ ∈ Set.Ico 0 T,
      LipschitzOnWith (Real.toNNReal K) (fun y : ℍ[ℝ] => -(α τ) * y) Set.univ := by
    intro τ hτ
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun y y' => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right ((hK τ hτ).trans (Real.le_coe_toNNReal K)) (norm_nonneg _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun τ y => -(α τ) * y) (s := fun _ => Set.univ)
    hL (fun τ _ => (hu τ).continuousAt.continuousWithinAt) (fun τ _ => (hu τ).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _) (fun τ _ => (hv τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hv τ).hasDerivWithinAt) (fun _ _ => Set.mem_univ _) h0

/-- Two solutions on `[0, T]` of the linear equation `u' = -α u`, with one-sided derivatives at
the ends, that have the same value at `0` agree on `[0, T]`, if `α` is bounded on `[0, T)`. -/
theorem eqOn_of_hasDerivWithinAt_neg_mul {α : ℝ → ℍ[ℝ]} {K T : ℝ}
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖α τ‖ ≤ K) {u v : ℝ → ℍ[ℝ]}
    (hu : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u (-(α τ) * u τ) (Set.Icc 0 T) τ)
    (hv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt v (-(α τ) * v τ) (Set.Icc 0 T) τ)
    (h0 : u 0 = v 0) : Set.EqOn u v (Set.Icc 0 T) := by
  have hL : ∀ τ ∈ Set.Ico 0 T,
      LipschitzOnWith (Real.toNNReal K) (fun y : ℍ[ℝ] => -(α τ) * y) Set.univ := by
    intro τ hτ
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun y y' => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right ((hK τ hτ).trans (Real.le_coe_toNNReal K)) (norm_nonneg _)
  have hmem : ∀ τ ∈ Set.Ico 0 T, Set.Icc 0 T ∈ nhdsWithin τ (Set.Ici τ) := fun τ hτ =>
    Icc_mem_nhdsGE_of_mem hτ
  exact ODE_solution_unique_of_mem_Icc_right (v := fun τ y => -(α τ) * y) (s := fun _ => Set.univ)
    hL (fun τ hτ => (hu τ hτ).continuousWithinAt)
    (fun τ hτ => (hu τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (hmem τ hτ))
    (fun _ _ => Set.mem_univ _) (fun τ hτ => (hv τ hτ).continuousWithinAt)
    (fun τ hτ => (hv τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (hmem τ hτ))
    (fun _ _ => Set.mem_univ _) h0

/-- The linear equation `u' = -α u` on `[0, 2π]` with `u(0) = 1` has no solution when the
coefficient `α` jumps from `1` on `[0, π]` to `0` on `(π, 2π)`: a solution would be `exp(-τ)` on
`[0, π]` and constant on `[π, 2π)`, and so not differentiable at `π`. -/
theorem not_exists_hasDerivWithinAt_step {α : ℝ → ℍ[ℝ]} (h1 : ∀ τ ∈ Set.Icc 0 Real.pi, α τ = 1)
    (h0 : ∀ τ ∈ Set.Ioo Real.pi (2 * Real.pi), α τ = 0) :
    ¬∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ ∀ τ ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt u (-(α τ) * u τ) (Set.Icc 0 (2 * Real.pi)) τ := by
  rintro ⟨u, hu0, hu⟩
  have hpi := Real.pi_pos
  have hsub : Set.Icc 0 Real.pi ⊆ Set.Icc 0 (2 * Real.pi) :=
    Set.Icc_subset_Icc_right (by linarith)
  have hpimem : Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨hpi.le, by linarith⟩
  -- on `[0, π]` the solution is `exp(-τ)`
  have hv : ∀ τ ∈ Set.Icc 0 Real.pi, HasDerivWithinAt (fun τ : ℝ => Real.exp (-τ) • (1 : ℍ[ℝ]))
      (-(1 : ℍ[ℝ]) * (Real.exp (-τ) • (1 : ℍ[ℝ]))) (Set.Icc 0 Real.pi) τ := by
    intro τ _
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (Real.exp (-τ) * -1) τ :=
      (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
    have h3 := (h2.smul_const (1 : ℍ[ℝ])).hasDerivWithinAt (s := Set.Icc 0 Real.pi)
    refine h3.congr_deriv ?_
    simp
  have hu' : ∀ τ ∈ Set.Icc 0 Real.pi,
      HasDerivWithinAt u (-(1 : ℍ[ℝ]) * u τ) (Set.Icc 0 Real.pi) τ := by
    intro τ hτ
    have h2 := (hu τ (hsub hτ)).mono hsub
    rwa [h1 τ hτ] at h2
  have hupi : u Real.pi = Real.exp (-Real.pi) • (1 : ℍ[ℝ]) :=
    eqOn_of_hasDerivWithinAt_neg_mul (α := fun _ => (1 : ℍ[ℝ])) (K := 1) (fun τ _ => by simp) hu'
      hv (by simp [hu0]) ⟨hpi.le, le_refl _⟩
  -- on `(π, 2π)` the solution is constant
  have hopen : IsOpen (Set.Ioo Real.pi (2 * Real.pi)) := isOpen_Ioo
  have hd : ∀ τ ∈ Set.Ioo Real.pi (2 * Real.pi), HasDerivAt u 0 τ := by
    intro τ hτ
    have h2 := (hu τ ⟨by linarith [hτ.1], hτ.2.le⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hτ.1]) hτ.2)
    rwa [h0 τ hτ, neg_zero, zero_mul] at h2
  have hconst : ∀ τ ∈ Set.Ioo Real.pi (2 * Real.pi), u τ = u (3 * Real.pi / 2) := by
    intro τ hτ
    have hmid : 3 * Real.pi / 2 ∈ Set.Ioo Real.pi (2 * Real.pi) := ⟨by linarith, by linarith⟩
    refine (convex_Ioo Real.pi (2 * Real.pi)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hτ hmid
    rw [fderivWithin_of_isOpen hopen hx]
    exact ContinuousLinearMap.ext_ring (by simpa using (hd x hx).deriv)
  -- by continuity at `π` the constant is `u π`
  have hne : (𝓝[Set.Ioo Real.pi (2 * Real.pi)] Real.pi).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by linarith)]
    exact ⟨le_refl _, by linarith⟩
  have hsub2 : Set.Ioo Real.pi (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi) :=
    fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
  have hcont : Filter.Tendsto u (𝓝[Set.Ioo Real.pi (2 * Real.pi)] Real.pi) (𝓝 (u Real.pi)) :=
    ((hu Real.pi hpimem).continuousWithinAt.mono hsub2)
  have hev : u =ᶠ[𝓝[Set.Ioo Real.pi (2 * Real.pi)] Real.pi] fun _ => u (3 * Real.pi / 2) :=
    Filter.eventually_of_mem self_mem_nhdsWithin hconst
  have hC : u Real.pi = u (3 * Real.pi / 2) :=
    tendsto_nhds_unique hcont (tendsto_const_nhds.congr' hev.symm)
  -- so the derivative at `π` from the right is `0`, and `u π = 0`
  have hz : HasDerivWithinAt u 0 (Set.Ioo Real.pi (2 * Real.pi)) Real.pi :=
    (hasDerivWithinAt_const Real.pi _ (u Real.pi)).congr (fun x hx => by rw [hconst x hx, hC]) rfl
  have hz' : HasDerivWithinAt u (-(1 : ℍ[ℝ]) * u Real.pi) (Set.Ioo Real.pi (2 * Real.pi))
      Real.pi := by
    have h2 := (hu Real.pi hpimem).mono hsub2
    rwa [h1 Real.pi ⟨hpi.le, le_refl _⟩] at h2
  have huniq : UniqueDiffWithinAt ℝ (Set.Ioo Real.pi (2 * Real.pi)) Real.pi :=
    uniqueDiffWithinAt_convex (convex_Ioo _ _)
      (by rw [interior_Ioo]; exact ⟨3 * Real.pi / 2, by linarith, by linarith⟩)
      (by rw [closure_Ioo (by linarith)]; exact ⟨le_refl _, by linarith⟩)
  have h3 := huniq.eq_deriv _ hz hz'
  rw [hupi] at h3
  have h5 : (-(1 : ℍ[ℝ]) * (Real.exp (-Real.pi) • (1 : ℍ[ℝ]))).re = 0 := by rw [← h3]; rfl
  simp at h5

/-- For a square root `w` of `-1`, the curve `τ ↦ cos (c τ) - sin (c τ) w` solves the equation
`u' = -(c w) u` of parallel transport. -/
theorem hasDerivAt_cos_sub_sin {w : ℍ[ℝ]} (hw : w * w = -1) (c τ : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • w)
      (-(c • w) * (Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • w)) τ := by
  have hc : HasDerivAt (fun τ : ℝ => c * τ) c τ := by
    simpa using (hasDerivAt_id τ).const_mul c
  have h1 := ((Real.hasDerivAt_cos (c * τ)).comp τ hc).smul_const (1 : ℍ[ℝ])
  have h2 := ((Real.hasDerivAt_sin (c * τ)).comp τ hc).smul_const w
  have h3 := h1.sub h2
  have e : -(c • w) * (Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • w) =
      (-Real.sin (c * τ) * c) • (1 : ℍ[ℝ]) - (Real.cos (c * τ) * c) • w := by
    rw [mul_sub, neg_mul, neg_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, hw]
    module
  rw [e]
  exact h3

/-- For a square root `w` of `-1`, the great circle `τ ↦ cos τ + sin τ w` has velocity
`-sin τ + cos τ w`. -/
theorem hasDerivAt_cos_add_sin (w : ℍ[ℝ]) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • w)
      ((-Real.sin τ) • (1 : ℍ[ℝ]) + Real.cos τ • w) τ :=
  ((Real.hasDerivAt_cos τ).smul_const (1 : ℍ[ℝ])).add ((Real.hasDerivAt_sin τ).smul_const w)

/-- For an imaginary square root `w` of `-1`, the velocity of the great circle
`c : τ ↦ cos τ + sin τ w` is `c w`: in the left-invariant trivialisation the velocity is the
constant `c* c' = w`. -/
theorem star_mul_deriv_cos_add_sin {w : ℍ[ℝ]} (hw : w * w = -1) (hs : star w = -w) (τ : ℝ) :
    star (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • w) *
      deriv (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • w) τ = w := by
  rw [(hasDerivAt_cos_add_sin w τ).deriv, star_add, Quaternion.star_smul, Quaternion.star_smul,
    star_one, hs]
  have h := Real.sin_sq_add_cos_sq τ
  have e : Real.cos τ * Real.cos τ + Real.sin τ * Real.sin τ = 1 := by nlinarith
  calc (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • -w) *
        ((-Real.sin τ) • (1 : ℍ[ℝ]) + Real.cos τ • w)
      = (Real.cos τ * -Real.sin τ) • (1 : ℍ[ℝ]) + (Real.cos τ * Real.cos τ) • w +
          ((Real.sin τ * -Real.sin τ) • -w + (Real.sin τ * Real.cos τ) • -(w * w)) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, neg_mul]
        abel
    _ = (Real.cos τ * Real.cos τ + Real.sin τ * Real.sin τ) • w := by
        rw [hw]
        module
    _ = w := by rw [e, one_smul]

end SingularInstanton
