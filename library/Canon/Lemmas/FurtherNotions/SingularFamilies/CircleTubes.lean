/-
Cylinder functions of circles around great circles, which are not constant.
-/
import Canon.Lemmas.InstantonFloer.SingularModel
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.TubeCylinder

/-!
# Circles around great circles

The circles around the points of an arc of a great circle, in the plane normal to it, form a tube.
The average of the real part of the holonomy around them is a cylinder function.  On the singular
connections of a link with an arc it takes all values between `-1` and `1`.  Around the arc of the
Hopf link its value at a model connection is `-1`, and around a circle of the link it is `0`.

## Main definitions

* `SingularInstanton.circleTube`: the tube.

## Main results

* `SingularInstanton.isCylinder_circleTube`: its cylinder function.
* `SingularInstanton.exists_mem_configurationSpace_eqOn`: singular connections are arbitrary on a
  compact subset of the complement.
* `SingularInstanton.exists_cylinderFunctional_circleTube`: the values of the cylinder function.
* `SingularInstanton.exists_isCylinder_arc`, `SingularInstanton.exists_isCylinder_link`: the tubes
  around the arc and around a circle of the Hopf link.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology Manifold
open Metric MeasureTheory Filter

noncomputable section

namespace SingularInstanton

/-- The circles around the points of the great circle through `b 0` and `b 1` with angles near `s`,
in the directions of `b 2` and `b 3`.  Their radii are about `r (2 + y₀)`. -/
def circleTube (b : Fin 4 → ℍ[ℝ]) (s r : ℝ) (_ : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ℍ[ℝ] :=
  stereoDisc (Real.cos (s + y 1 / 4) • b 0 + Real.sin (s + y 1 / 4) • b 1) (b 2) (b 3)
    (r * (2 + y 0)) !₂[Real.cos τ, Real.sin τ]

variable {b : Fin 4 → ℍ[ℝ]} {s r : ℝ}

/-- The tube is smooth. -/
theorem contDiff_circleTube (b : Fin 4 → ℍ[ℝ]) (s r : ℝ) (j : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => circleTube b s r j p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => r * (2 + p.2 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => s + p.2 1 / 4 := by fun_prop
  simp only [circleTube, stereoDisc_circle]
  exact ((contDiff_const.add ((h0.pow 2).div_const 4)).inv fun p => by positivity).smul
    ((((contDiff_const.sub ((h0.pow 2).div_const 4)).smul ((h1.cos.smul contDiff_const).add
      (h1.sin.smul contDiff_const))).add ((h0.mul contDiff_fst.cos).smul contDiff_const)).add
        ((h0.mul contDiff_fst.sin).smul contDiff_const))

section Orthonormal

variable (hb : Orthonormal ℝ b)
include hb

/-- The components of a point of the tube. -/
theorem inner_circleTube (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    let N := (1 + (r * (2 + y 0)) ^ 2 / 4)⁻¹
    ⟪b 0, circleTube b s r j τ y⟫ = (2 * N - 1) * Real.cos (s + y 1 / 4) ∧
      ⟪b 1, circleTube b s r j τ y⟫ = (2 * N - 1) * Real.sin (s + y 1 / 4) ∧
      ⟪b 2, circleTube b s r j τ y⟫ = r * (2 + y 0) * N * Real.cos τ ∧
      ⟪b 3, circleTube b s r j τ y⟫ = r * (2 + y 0) * N * Real.sin τ := by
  intro N
  have h := orthonormal_iff_ite.1 hb
  have hN : N * (1 - (r * (2 + y 0)) ^ 2 / 4) = 2 * N - 1 := by
    have h1 : N * (1 + (r * (2 + y 0)) ^ 2 / 4) = 1 := inv_mul_cancel₀ (by positivity)
    linear_combination -h1
  simp only [circleTube, stereoDisc_circle, real_inner_smul_right, inner_add_right, h]
  simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination Real.cos (s + y 1 / 4) * hN
  · linear_combination Real.sin (s + y 1 / 4) * hN
  · ring
  · ring

/-- The tube is an immersion. -/
theorem injective_fderiv_circleTube (hr : 0 < r) (hr1 : r ≤ 1 / 3) (j : Fin 1) (τ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : Function.Injective
      (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => circleTube b s r j p.1 p.2) (τ, y)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨dτ, dy⟩ := v
  have hline : HasDerivAt (fun t : ℝ => ((τ + t * dτ, y + t • dy) : ℝ × EuclideanSpace ℝ (Fin 2)))
      (dτ, dy) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const dτ).const_add τ).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const dy).const_add y)
  have h0 : HasDerivAt (fun t : ℝ => circleTube b s r j (τ + t * dτ) (y + t • dy)) 0 0 := by
    have h := ((contDiff_circleTube b s r j).differentiable (by simp)
      (τ, y)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    rwa [hv] at h
  -- the components
  have hτ : HasDerivAt (fun t : ℝ => τ + t * dτ) dτ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dτ).const_add τ
  have hy' (k : Fin 2) : HasDerivAt (fun t : ℝ => (y + t • dy) k) (dy k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dy k)).const_add (y k)
  have hs : HasDerivAt (fun t : ℝ => s + (y + t • dy) 1 / 4) (dy 1 / 4) 0 :=
    ((hy' 1).div_const 4).const_add s
  have hρ : HasDerivAt (fun t : ℝ => r * (2 + (y + t • dy) 0)) (r * dy 0) 0 :=
    ((hy' 0).const_add 2).const_mul r
  obtain ⟨n, hn⟩ : ∃ n, HasDerivAt (fun t : ℝ => (1 + (r * (2 + (y + t • dy) 0)) ^ 2 / 4)⁻¹) n 0 :=
    ⟨_, (((hρ.fun_pow 2).div_const 4).const_add 1).inv (by positivity)⟩
  have h1 (i : Fin 4) := (hasDerivAt_const (0 : ℝ) (b i)).inner ℝ h0
  simp only [inner_zero_left, inner_zero_right, add_zero] at h1
  have c (t : ℝ) := inner_circleTube hb (s := s) (r := r) j (τ + t * dτ) (y + t • dy)
  have e0 := (((hn.const_mul 2).sub_const 1).mul hs.cos).unique
    ((h1 0).congr_of_eventuallyEq (.of_forall fun t => (c t).1.symm))
  have e1 := (((hn.const_mul 2).sub_const 1).mul hs.sin).unique
    ((h1 1).congr_of_eventuallyEq (.of_forall fun t => (c t).2.1.symm))
  have e2 := ((hρ.mul hn).mul hτ.cos).unique
    ((h1 2).congr_of_eventuallyEq (.of_forall fun t => (c t).2.2.1.symm))
  have e3 := ((hρ.mul hn).mul hτ.sin).unique
    ((h1 3).congr_of_eventuallyEq (.of_forall fun t => (c t).2.2.2.symm))
  simp only [Pi.mul_apply, zero_mul, add_zero, zero_smul] at e0 e1 e2 e3
  have h2 := abs_le.1 ((PiLp.norm_apply_le y 0).trans hy)
  set ρ : ℝ := r * (2 + y 0)
  have hρ0 : 0 < ρ := mul_pos hr (by linarith [h2.1])
  have hρ1 : ρ ≤ 1 := by nlinarith [h2.2]
  have hN : 1 / 2 < (1 + ρ ^ 2 / 4)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  set N : ℝ := (1 + ρ ^ 2 / 4)⁻¹
  have hσ := Real.cos_sq_add_sin_sq (s + y 1 / 4)
  have hcs := Real.cos_sq_add_sin_sq τ
  have hn0 : n = 0 := by
    linear_combination 1 / 2 * (Real.cos (s + y 1 / 4) * e0 + Real.sin (s + y 1 / 4) * e1) - n * hσ
  have h3 : (2 * N - 1) * dy 1 = 0 := by
    linear_combination 4 * (Real.cos (s + y 1 / 4) * e1 - Real.sin (s + y 1 / 4) * e0) -
      (2 * N - 1) * dy 1 * hσ
  have h4 : N * r * dy 0 + ρ * n = 0 := by
    linear_combination Real.cos τ * e2 + Real.sin τ * e3 - (N * r * dy 0 + ρ * n) * hcs
  have h5 : ρ * N * dτ = 0 := by
    linear_combination Real.cos τ * e3 - Real.sin τ * e2 - ρ * N * dτ * hcs
  rw [hn0, mul_zero, add_zero] at h4
  have hN0 : N ≠ 0 := by positivity
  refine Prod.ext ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero hρ0.ne' hN0)) ?_
  ext k
  fin_cases k
  · exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hN0 hr.ne')
  · exact (mul_eq_zero.1 h3).resolve_left (by linarith)

/-- The tube lies on the sphere. -/
theorem norm_circleTube (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖circleTube b s r j τ y‖ = 1 := by
  have h := orthonormal_iff_ite.1 hb
  refine norm_stereoDisc ?_ (hb.1 2) (hb.1 3) (by simp [inner_add_left, real_inner_smul_left, h])
    (by simp [inner_add_left, real_inner_smul_left, h]) (by simp [h]) _ _
  have h1 := Real.cos_sq_add_sin_sq (s + y 1 / 4)
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, ← h1, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h]
  simp [sq]

/-- **The cylinder function** of the tube: the average of the real part of the holonomy around its
circles. -/
theorem isCylinder_circleTube {V : Set ℍ[ℝ]} (hr : 0 < r) (hr1 : r ≤ 1 / 3)
    (hV : ∀ τ y, ‖y‖ ≤ 1 → circleTube b s r 0 τ y ∈ V) : ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsCylinder V (circleTube b s r) (fun w => (w 0).re) μ := by
  obtain ⟨μ, hμ⟩ := exists_isCylinder_tube
  refine ⟨μ, contDiff_circleTube b s r, fun j y τ => by simp [circleTube], fun j τ y hy =>
    ⟨Subsingleton.elim 0 j ▸ hV τ y hy, injective_fderiv_circleTube hb hr hr1 j τ hy⟩,
    fun j j' y _ => by rw [Subsingleton.elim j j'], hμ.2.2.2.2⟩

end Orthonormal

/-- The value of a cylinder function at a connection whose holonomies have the same real part. -/
theorem IsCylinder.cylinderFunctional_eq {V : Set ℍ[ℝ]}
    {q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : IsCylinder V q (fun w => (w 0).re) μ) {B : Form} {v : ℝ}
    (h : ∀ y, ‖y‖ ≤ 1 → (holonomyAround B fun τ => q 0 τ y).re = v) :
    cylinderFunctional q (fun w => (w 0).re) μ B = v := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨ρ, hρ, h0⟩, h1⟩ := hμ
  have h2 (y : EuclideanSpace ℝ (Fin 2)) :
      (holonomyAround B fun τ => q 0 τ y).re * μ y = v * μ y := by
    by_cases hy : ‖y‖ ≤ 1
    · rw [h y hy]
    · rw [h0 y (hρ.le.trans (not_le.1 hy).le), mul_zero, mul_zero]
  simp only [cylinderFunctional, h2]
  rw [integral_const_mul, h1, mul_one]

/-! ### Connections with values in a line -/

/-- The connection `c i dθ` for the angle `θ` in the plane of `b 2` and `b 3`. -/
def angularForm (b : Fin 4 → ℍ[ℝ]) (c : ℝ) : Form := fun a x =>
  (c * ((⟪b 2, x⟫ * ⟪b 3, x * imUnit a⟫ - ⟪b 3, x⟫ * ⟪b 2, x * imUnit a⟫) /
    (⟪b 2, x⟫ ^ 2 + ⟪b 3, x⟫ ^ 2))) • imUnit 0

/-- The connection `c i dθ` is smooth where the angle is defined. -/
theorem contDiffOn_angularForm (b : Fin 4 → ℍ[ℝ]) (c : ℝ) (a : Fin 3) :
    ContDiffOn ℝ ∞ (angularForm b c a) {x | ⟪b 2, x⟫ ^ 2 + ⟪b 3, x⟫ ^ 2 ≠ 0} := by
  have h0 (k : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => ⟪b k, x⟫ := contDiff_const.inner ℝ contDiff_id
  have h1 (k : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => ⟪b k, x * imUnit a⟫ :=
    contDiff_const.inner ℝ (contDiff_id.mul contDiff_const)
  exact ContDiffOn.fun_smul (contDiffOn_const.mul
    ((((h0 2).mul (h1 3)).sub ((h0 3).mul (h1 2))).contDiffOn.div
      (((h0 2).pow 2).add ((h0 3).pow 2)).contDiffOn fun x hx => hx)) contDiffOn_const

/-- The connection `c i dθ` has imaginary values. -/
theorem re_angularForm (b : Fin 4 → ℍ[ℝ]) (c : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    (angularForm b c a x).re = 0 :=
  mul_zero _

/-- The value of a connection given by linear forms on a velocity. -/
theorem alongCurve_eq_of_hasDerivAt {A : Form} {L : ℍ[ℝ] → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hA : ∀ a x, A a x = L x (x * imUnit a)) {γ : ℝ → ℍ[ℝ]} {v : ℍ[ℝ]} {τ : ℝ}
    (hγ : ∀ t, ‖γ t‖ = 1) (hv : HasDerivAt γ v τ) : alongCurve A γ τ = L (γ τ) v := by
  have h1 : ⟪γ τ, v⟫ = 0 := by
    have h1 := hv.norm_sq
    have h2 : HasDerivAt (fun t => ‖γ t‖ ^ 2) 0 τ := by simpa [hγ] using hasDerivAt_const τ (1 : ℝ)
    linarith [h1.unique h2]
  have h2 : γ τ * (star (γ τ) * v) = v := by
    rw [← mul_assoc, mul_star_of_norm_eq_one (hγ τ), one_mul]
  set w := star (γ τ) * v with hw
  have h3 : w.re = 0 := by
    rw [inner_eq_components] at h1
    simp only [hw, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linarith
  have h4 : w = w.imI • imUnit 0 + w.imJ • imUnit 1 + w.imK • imUnit 2 := by
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
    · show w.re = w.imI * 0 + w.imJ * 0 + w.imK * 0
      linarith
    · show w.imI = w.imI * 1 + w.imJ * 0 + w.imK * 0
      ring
    · show w.imJ = w.imI * 0 + w.imJ * 1 + w.imK * 0
      ring
    · show w.imK = w.imI * 0 + w.imJ * 0 + w.imK * 1
      ring
  rw [← h2, alongCurve, hv.deriv, ← hw]
  conv_rhs => rw [h4]
  simp only [hA, mul_add, mul_smul_comm, map_add, map_smul]

/-- The connection `c i dθ` has the value `c i` on the velocities of the circles of the tube. -/
theorem alongCurve_angularForm (hb : Orthonormal ℝ b) (hr : 0 < r) (c τ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    alongCurve (angularForm b c) (fun τ => circleTube b s r 0 τ y) τ = c • imUnit 0 := by
  let L (x : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (LinearMap.toSpanSingleton ℝ ℍ[ℝ] (imUnit 0)).comp
    ((c / (⟪b 2, x⟫ ^ 2 + ⟪b 3, x⟫ ^ 2)) •
      (⟪b 2, x⟫ • (innerSL ℝ (b 3)).toLinearMap - ⟪b 3, x⟫ • (innerSL ℝ (b 2)).toLinearMap))
  have hL (x v : ℍ[ℝ]) : L x v = (c * ((⟪b 2, x⟫ * ⟪b 3, v⟫ - ⟪b 3, x⟫ * ⟪b 2, v⟫) /
      (⟪b 2, x⟫ ^ 2 + ⟪b 3, x⟫ ^ 2))) • imUnit 0 := by
    simp [L, div_mul_eq_mul_div, mul_div_assoc]
  refine (alongCurve_eq_of_hasDerivAt (L := L) (fun a x => (hL x (x * imUnit a)).symm)
    (fun t => norm_circleTube hb 0 t y) (hasDerivAt_stereoDisc_circle _ _ _ _ τ)).trans ?_
  rw [hL]
  obtain ⟨-, -, h2, h3⟩ := inner_circleTube hb (s := s) (r := r) 0 τ y
  rw [h2, h3]
  have h1 := abs_le.1 ((PiLp.norm_apply_le y 0).trans hy)
  have h := orthonormal_iff_ite.1 hb
  have hρ : 0 < r * (2 + y 0) := mul_pos hr (by linarith [h1.1])
  have hN : 0 < (1 + (r * (2 + y 0)) ^ 2 / 4)⁻¹ := by positivity
  simp only [real_inner_smul_right, inner_add_right, h]
  set ρ : ℝ := r * (2 + y 0)
  set N : ℝ := (1 + ρ ^ 2 / 4)⁻¹
  have hcs := Real.cos_sq_add_sin_sq τ
  have e : (ρ * N * Real.cos τ) ^ 2 + (ρ * N * Real.sin τ) ^ 2 = (ρ * N) ^ 2 := by
    linear_combination (ρ * N) ^ 2 * hcs
  rw [e, div_eq_one_iff_eq (by positivity) |>.2, mul_one]
  simp
  linear_combination (ρ * N) ^ 2 * hcs

/-- The holonomy of `c i dθ` around the circles of the tube. -/
theorem holonomyAround_angularForm (hb : Orthonormal ℝ b) (hr : 0 < r) (c : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    holonomyAround (angularForm b c) (fun τ => circleTube b s r 0 τ y) =
      Real.cos (c * (2 * Real.pi)) • (1 : ℍ[ℝ]) - Real.sin (c * (2 * Real.pi)) • imUnit 0 := by
  have h := fun τ => alongCurve_angularForm (s := s) hb hr c τ hy
  refine holonomyAround_eq_of_solution (K := ‖c • imUnit 0‖) (fun τ _ => (h τ).symm ▸ le_rfl)
    (u := fun τ => Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • imUnit 0) (by simp)
    fun τ => ?_
  rw [h]
  exact hasDerivAt_cos_sub_sin (imUnit_mul_self 0) c τ

/-! ### Singular connections -/

section Singular

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {A₀ : Form}

/-- **On a compact subset of the complement of a link with an arc singular connections are
arbitrary.** -/
theorem exists_mem_configurationSpace_eqOn (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    {K W : Set ℍ[ℝ]} (hK : IsCompact K) (hKΓ : K ⊆ Γ.complement) (hW : IsOpen W) (hKW : K ⊆ W)
    {B : Form} (hB : ∀ a, ContDiffOn ℝ ∞ (B a) W) (hB0 : ∀ a x, (B a x).re = 0) :
    ∃ B' ∈ configurationSpace Γ.complement G A₀, ∀ a, ∀ x ∈ K, B' a x = B a x := by
  classical
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK (hW.inter hU) fun x hx =>
    ⟨hKW hx, (hV ▸ hKΓ hx).1⟩
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℍ[ℝ])
    (n := ⊤) hK.isClosed hKL
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ (a : Fin 3) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
    if ‖x‖ = 1 then (φ t * χ x) • (B a x - A₀ a x) else 0
  have hψ (a : Fin 3) : ψ a ∈ testFunctions Γ.complement := by
    have hL0 (t : ℝ) {x : ℍ[ℝ]} (hx : x ∉ L) : ψ a t x = 0 := by simp [ψ, hχ0 x hx]
    refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun t x => ?_,
      closedBall 0 2 ×ˢ (L ∩ sphere 0 1), (isCompact_closedBall _ _).prod
        (hL.inter_right isClosed_sphere), fun q hq => hV ▸ ⟨(hLW hq.2.1).2, hq.2.2⟩,
      fun t x htx => ?_⟩
    · have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ‖q.2‖⁻¹ • q.2) p :=
        (contDiffAt_inv_norm_smul hp).comp p contDiffAt_snd
      by_cases hu : ‖p.2‖⁻¹ • p.2 ∈ L
      · have e : (fun q : ℝ × ℍ[ℝ] => (φ q.1 * χ (‖q.2‖⁻¹ • q.2)) •
            (B a (‖q.2‖⁻¹ • q.2) - A₀ a (‖q.2‖⁻¹ • q.2))) =ᶠ[𝓝 p]
            fun q => ψ a q.1 (‖q.2‖⁻¹ • q.2) := by
          filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hp] with q hq
          exact (if_pos (norm_inv_norm_smul hq)).symm
        refine ContDiffAt.congr_of_eventuallyEq ?_ e.symm
        refine ((φ.contDiff.contDiffAt.comp p contDiffAt_fst).mul
          (χ.contMDiff.contDiff.contDiffAt.comp p hr)).smul (.sub ?_ ?_)
        · exact ((hB a _ (hLW hu).1).contDiffAt (hW.mem_nhds (hLW hu).1)).comp p hr
        · exact (hA.1 a).contDiffAt_cylinder hU hV p
            (hV ▸ ⟨(hLW hu).2, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hp)⟩)
      · refine contDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
        filter_upwards [hr.continuousAt.preimage_mem_nhds (hL.isClosed.isOpen_compl.mem_nhds hu)]
          with q hq
        exact hL0 _ hq
    · by_cases hx : x ∈ L
      · dsimp only [ψ]
        split_ifs with h
        · have h1 := hA.2.1 a x (hV ▸ ⟨(hLW hx).2, mem_sphere_zero_iff_norm.2 h⟩)
          simp [hB0, h1]
        · rfl
      · rw [hL0 t hx, Quaternion.re_zero]
    · by_cases ht : t ∈ closedBall (0 : ℝ) 2
      · by_cases hx : x ∈ L
        · exact if_neg fun h => htx ⟨ht, hx, mem_sphere_zero_iff_norm.2 h⟩
        · exact hL0 t hx
      · have h1 : φ t = 0 := φ.zero_of_le_dist (not_le.1 ht).le
        simp [ψ, h1]
  have h1 := isOrbifoldSmooth_of_mem_testPairs hU hV
    (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
    (fun y hy => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hy).det_pos) hA.1
    (φ := fun t => (0, fun a => ψ a t)) ⟨zero_mem_testFunctions, hψ⟩ 0
  refine ⟨A₀ + fun a => ψ a 0, ?_, fun a x hx => ?_⟩
  · rw [configurationSpace, Set.mem_ofPred_eq, add_sub_cancel_left]
    exact h1
  · have h2 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    have h3 : ‖x‖ = 1 := (hKΓ hx).1
    simp [ψ, h2, h3, hχ1.self_of_nhdsSet x hx]

/-- **The values of the cylinder function** of the tube on the singular connections are all numbers
between `-1` and `1`. -/
theorem exists_cylinderFunctional_circleTube (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hb : Orthonormal ℝ b) (hr : 0 < r) {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : IsCylinder Γ.complement (circleTube b s r) (fun w => (w 0).re) μ) (c : ℝ) :
    ∃ B ∈ configurationSpace Γ.complement G A₀,
      cylinderFunctional (circleTube b s r) (fun w => (w 0).re) μ B =
        Real.cos (c * (2 * Real.pi)) := by
  let K : Set ℍ[ℝ] := (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => circleTube b s r 0 p.1 p.2) ''
    Set.Icc 0 (2 * Real.pi) ×ˢ closedBall 0 1
  have hK (τ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : circleTube b s r 0 τ y ∈ K := by
    obtain ⟨t, ht, e⟩ := (hμ.2.1 0 y).exists_mem_Ico₀ Real.two_pi_pos τ
    exact ⟨(t, y), ⟨Set.Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hy⟩, e.symm⟩
  obtain ⟨B, hB, hBK⟩ := exists_mem_configurationSpace_eqOn hG hA (K := K)
    (W := {x | ⟪b 2, x⟫ ^ 2 + ⟪b 3, x⟫ ^ 2 ≠ 0}) (B := angularForm b c)
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (contDiff_circleTube b s r 0).continuous)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hμ.2.2.1 0 p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)).1)
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨-, -, h2, h3⟩ := inner_circleTube hb (s := s) (r := r) 0 p.1 p.2
      have h1 := abs_le.1 ((PiLp.norm_apply_le p.2 0).trans (mem_closedBall_zero_iff.1 hp.2))
      have hρ : 0 < r * (2 + p.2 0) := mul_pos hr (by linarith [h1.1])
      have hN : 0 < (1 + (r * (2 + p.2 0)) ^ 2 / 4)⁻¹ := by positivity
      have e := Real.cos_sq_add_sin_sq p.1
      rw [Set.mem_ofPred_eq, h2, h3, mul_pow, mul_pow _ (Real.sin p.1), ← mul_add, e, mul_one]
      positivity)
    (contDiffOn_angularForm b c) (re_angularForm b c)
  refine ⟨B, hB, hμ.cylinderFunctional_eq fun y hy => ?_⟩
  rw [holonomyAround_congr fun τ => alongCurve_congr fun a => hBK a _ (hK τ hy),
    holonomyAround_angularForm hb hr c hy]
  show Real.cos _ * 1 - Real.sin _ * 0 = Real.cos _
  ring

/-- The points of two great circles. -/
theorem smul_one_add_smul_imUnit (x y : ℝ) : x • (1 : ℍ[ℝ]) + y • imUnit 0 = ⟨x, y, 0, 0⟩ ∧
    x • (1 : ℍ[ℝ]) + y • imUnit 1 = ⟨x, 0, y, 0⟩ := by
  constructor <;> refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · show x * 1 + y * 0 = x
    ring
  · show x * 0 + y * 1 = y
    ring
  · show x * 0 + y * 0 = 0
    ring
  · show x * 0 + y * 0 = 0
    ring
  · show x * 1 + y * 0 = x
    ring
  · show x * 0 + y * 0 = 0
    ring
  · show x * 0 + y * 1 = y
    ring
  · show x * 0 + y * 0 = 0
    ring

/-- **The arc** of the Hopf link: a cylinder function with the value `-1` at a model connection, and
all values between `-1` and `1` on the singular connections. -/
theorem exists_isCylinder_arc (hG : IsOrbifoldMetric greatHopf G)
    (hA : IsSingularModel greatHopf A₀) : ∃ (q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (μ : EuclideanSpace ℝ (Fin 2) → ℝ), IsCylinder greatHopf.complement q (fun w => (w 0).re) μ ∧
        cylinderFunctional q (fun w => (w 0).re) μ A₀ = -1 ∧
        ∀ c : ℝ, ∃ B ∈ configurationSpace greatHopf.complement G A₀,
          cylinderFunctional q (fun w => (w 0).re) μ B = Real.cos (c * (2 * Real.pi)) := by
  have hb : Orthonormal ℝ ![(1 : ℍ[ℝ]), imUnit 1, imUnit 0, imUnit 2] := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [inner_eq_components]
    fin_cases i <;> fin_cases j <;> simp [imUnit]
  obtain ⟨r₀, hr₀, h⟩ := hA.holonomyAround_arcDisc
  obtain ⟨r, hr, hr1⟩ :=
    exists_between (lt_min (half_pos (half_pos hr₀)) (by norm_num : (0 : ℝ) < 1 / 3))
  have e (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      circleTube ![(1 : ℍ[ℝ]), imUnit 1, imUnit 0, imUnit 2] (Real.pi / 4) r 0 τ y =
        arcDisc (1 / 2 + y 1 / (2 * Real.pi)) (r * (2 + y 0)) !₂[Real.cos τ, Real.sin τ] := by
    have h1 : Real.pi / 4 + y 1 / 4 = Real.pi / 2 * (1 / 2 + y 1 / (2 * Real.pi)) := by
      field_simp
      ring
    have h2 : Real.cos (Real.pi / 4 + y 1 / 4) • (1 : ℍ[ℝ]) +
        Real.sin (Real.pi / 4 + y 1 / 4) • imUnit 1 =
          toQuaternion (greatArc (1 / 2 + y 1 / (2 * Real.pi))) := by
      rw [toQuaternion_greatArc, h1, (smul_one_add_smul_imUnit _ _).2]
    rw [arcDisc, ← h2]
    rfl
  have hy1 {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : 0 < r * (2 + y 0) ∧ r * (2 + y 0) < r₀ ∧
      r * (2 + y 0) ≤ 1 ∧ 1 / 2 + y 1 / (2 * Real.pi) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 := abs_le.1 ((PiLp.norm_apply_le y 0).trans hy)
    have h2 := abs_le.1 ((PiLp.norm_apply_le y 1).trans hy)
    have h3 := (lt_min_iff.1 hr1).1
    have h4 := (lt_min_iff.1 hr1).2
    have hπ := Real.two_le_pi
    have h5 : |y 1 / (2 * Real.pi)| < 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_lt_iff₀ (by positivity)]
      linarith [abs_le.2 h2]
    have h6 := abs_lt.1 h5
    exact ⟨mul_pos hr (by linarith [h1.1]), by nlinarith [h1.2], by nlinarith [h1.2],
      by linarith [h6.1], by linarith [h6.2]⟩
  obtain ⟨μ, hμ⟩ := isCylinder_circleTube (V := greatHopf.complement) (s := Real.pi / 4) hb hr
    (hr1.trans_le (min_le_right _ _)).le fun τ y hy => by
      obtain ⟨h1, -, h2, h3⟩ := hy1 hy
      exact e τ y ▸ arcDisc_circle_mem_complement h3 h1 h2 τ
  refine ⟨_, μ, hμ, hμ.cylinderFunctional_eq fun y hy => ?_,
    exists_cylinderFunctional_circleTube hG hA hb hr hμ⟩
  obtain ⟨h1, h2, -, h3⟩ := hy1 hy
  simp only [e, h _ h1 h2 _ h3]
  simp

/-- The disc normal to the first circle of the Hopf link at the point `cos t + sin t i`. -/
def circleDisc (t ρ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] :=
  stereoDisc (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0) (imUnit 1) (imUnit 2) ρ

/-- The components of the centre of the disc. -/
theorem components_circleDisc (t : ℝ) : let p := Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0
    p.re = Real.cos t ∧ p.imI = Real.sin t ∧ p.imJ = 0 ∧ p.imK = 0 := by
  simp only [(smul_one_add_smul_imUnit _ _).1, and_self]

/-- The centre of the disc is orthogonal to its directions. -/
theorem orthonormal_circleDisc (t : ℝ) : ‖Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0‖ = 1 ∧
    ⟪Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0, imUnit 1⟫ = 0 ∧
    ⟪Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0, imUnit 2⟫ = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := components_circleDisc t
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_, ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, inner_eq_components, h0, h1, h2, h3, one_pow,
      ← Real.cos_sq_add_sin_sq t]
    ring
  · rw [inner_eq_components, h0, h1, h2, h3]
    simp [imUnit]
  · rw [inner_eq_components, h0, h1, h2, h3]
    simp [imUnit]

/-- The disc meets the link and the arc at its centre only. -/
theorem circleDisc_mem_complement {t ρ : ℝ} (ht : 0 < Real.sin t) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) :
    circleDisc t ρ z ∈ greatHopf.complement := by
  obtain ⟨h0, h1, h2⟩ := orthonormal_circleDisc t
  refine ⟨norm_stereoDisc h0 (norm_imUnit 1) (norm_imUnit 2) h1 h2
    (by rw [inner_eq_components]; simp [imUnit]) ρ z, fun hx => ?_⟩
  have hσ : ρ ^ 2 * ‖z‖ ^ 2 / 4 < 1 := by
    have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h4 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    nlinarith [sq_nonneg ρ, sq_nonneg ‖z‖]
  have hN : (1 + ρ ^ 2 * ‖z‖ ^ 2 / 4)⁻¹ ≠ 0 := by positivity
  obtain ⟨-, hI, hJ, hK⟩ := stereoDisc_components
    (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0) (imUnit 1) (imUnit 2) ρ z
  obtain ⟨-, h3, h4, h5⟩ := components_circleDisc t
  rw [h3] at hI
  rw [h4] at hJ
  rw [h5] at hK
  have hI' : (circleDisc t ρ z).imI ≠ 0 := by
    refine hI.trans_ne (mul_ne_zero hN ?_)
    simp [imUnit, ht.ne', (sub_pos.2 hσ).ne']
  rcases coordinates_of_mem_singularSet_greatHopf hx with ⟨h3, h4⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · have h5 := (mul_eq_zero.1 (hJ.symm.trans h3)).resolve_left hN
    have h6 := (mul_eq_zero.1 (hK.symm.trans h4)).resolve_left hN
    refine hz0 (eq_zero_of_coordinates ?_ ?_)
    · simpa [imUnit, hρ.ne'] using h5
    · simpa [imUnit, hρ.ne'] using h6
  · exact hI' h
  · exact hI' h

/-- A model connection has holonomy of real part zero around the small circles that link the first
circle. -/
theorem IsSingularModel.re_holonomyAround_circleDisc {A : Form} (h : IsSingularModel greatHopf A) :
    ∃ r₀ > 0, ∀ ρ, 0 < ρ → ρ < r₀ → ∀ t, 0 < Real.sin t →
      (holonomyAround A fun τ => circleDisc t ρ !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  obtain ⟨-, -, ε, hε, -, hδ⟩ := h
  refine ⟨min ε 1, lt_min hε one_pos, fun ρ hρ hρ₀ t ht => ?_⟩
  obtain ⟨h0, h1, h2⟩ := orthonormal_circleDisc t
  have h12 : ⟪imUnit 1, imUnit 2⟫ = 0 := by
    rw [inner_eq_components]
    simp [imUnit]
  have hc : Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0 = toQuaternion (greatHopf.link 0 t) :=
    (smul_one_add_smul_imUnit _ _).1
  have hT : toQuaternion (deriv (fun u => (greatHopf.link 0 u : EuclideanSpace ℝ (Fin 4))) t) =
      ⟨-Real.sin t, Real.cos t, 0, 0⟩ := by
    rw [show deriv (fun u => (greatHopf.link 0 u : EuclideanSpace ℝ (Fin 4))) t = _ from
      (hasDerivAt_greatCircle_zero t).deriv]
    rfl
  refine (hδ (circleDisc t ρ) (contDiff_stereoDisc _ _ _ ρ) fun z hz => ?_).1 0 t
    ((stereoDisc_zero _ _ _ ρ).trans hc) (linearIndependent_fderiv_stereoDisc _ (norm_imUnit 1)
      (norm_imUnit 2) h12 (by rw [inner_eq_components, hT]; simp [imUnit])
      (by rw [inner_eq_components, hT]; simp [imUnit]) ?_ hρ.ne')
  · have hz1 := mem_closedBall_zero_iff.1 hz
    refine ⟨norm_stereoDisc h0 (norm_imUnit 1) (norm_imUnit 2) h1 h2 h12 ρ z,
      mem_thickening_iff.2 ⟨_, Or.inl ⟨0, t, rfl⟩, ?_⟩, fun hz0 => (circleDisc_mem_complement ht hρ
        (hρ₀.trans_le (min_le_right _ _)).le hz1 hz0).2⟩
    rw [dist_eq_norm, ← hc]
    exact (norm_stereoDisc_sub_le h0 (norm_imUnit 1) (norm_imUnit 2) h1 h2 h12 hρ.le z).trans_lt
      ((mul_le_of_le_one_right hρ.le hz1).trans_lt (hρ₀.trans_le (min_le_left _ _)))
  · rw [hT]
    exact fun h => ht.ne' (neg_eq_zero.1 (congrArg (fun q : ℍ[ℝ] => q.re) h))

/-- **A circle** of the Hopf link: a cylinder function with the value `0` at a model connection, and
all values between `-1` and `1` on the singular connections. -/
theorem exists_isCylinder_link (hG : IsOrbifoldMetric greatHopf G)
    (hA : IsSingularModel greatHopf A₀) : ∃ (q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (μ : EuclideanSpace ℝ (Fin 2) → ℝ), IsCylinder greatHopf.complement q (fun w => (w 0).re) μ ∧
        cylinderFunctional q (fun w => (w 0).re) μ A₀ = 0 ∧
        ∀ c : ℝ, ∃ B ∈ configurationSpace greatHopf.complement G A₀,
          cylinderFunctional q (fun w => (w 0).re) μ B = Real.cos (c * (2 * Real.pi)) := by
  have hb : Orthonormal ℝ ![(1 : ℍ[ℝ]), imUnit 0, imUnit 1, imUnit 2] := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [inner_eq_components]
    fin_cases i <;> fin_cases j <;> simp [imUnit]
  obtain ⟨r₀, hr₀, h⟩ := hA.re_holonomyAround_circleDisc
  obtain ⟨r, hr, hr1⟩ :=
    exists_between (lt_min (half_pos (half_pos hr₀)) (by norm_num : (0 : ℝ) < 1 / 3))
  have e (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      circleTube ![(1 : ℍ[ℝ]), imUnit 0, imUnit 1, imUnit 2] (Real.pi / 2) r 0 τ y =
        circleDisc (Real.pi / 2 + y 1 / 4) (r * (2 + y 0)) !₂[Real.cos τ, Real.sin τ] := rfl
  have hy1 {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : 0 < r * (2 + y 0) ∧ r * (2 + y 0) < r₀ ∧
      r * (2 + y 0) ≤ 1 ∧ 0 < Real.sin (Real.pi / 2 + y 1 / 4) := by
    have h1 := abs_le.1 ((PiLp.norm_apply_le y 0).trans hy)
    have h2 := abs_le.1 ((PiLp.norm_apply_le y 1).trans hy)
    have h3 := (lt_min_iff.1 hr1).1
    have h4 := (lt_min_iff.1 hr1).2
    have hπ := Real.two_le_pi
    exact ⟨mul_pos hr (by linarith [h1.1]), by nlinarith [h1.2], by nlinarith [h1.2],
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1]) (by linarith [h2.2])⟩
  obtain ⟨μ, hμ⟩ := isCylinder_circleTube (V := greatHopf.complement) (s := Real.pi / 2) hb hr
    (hr1.trans_le (min_le_right _ _)).le fun τ y hy => by
      obtain ⟨h1, -, h2, h3⟩ := hy1 hy
      exact circleDisc_mem_complement h3 h1 h2 (norm_cos_sin τ).le
        (norm_ne_zero_iff.1 (norm_cos_sin τ ▸ one_ne_zero))
  refine ⟨_, μ, hμ, hμ.cylinderFunctional_eq fun y hy => ?_,
    exists_cylinderFunctional_circleTube hG hA hb hr hμ⟩
  obtain ⟨h1, h2, -, h3⟩ := hy1 hy
  exact h _ h1 h2 _ h3

end Singular

end SingularInstanton
