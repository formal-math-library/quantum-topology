import Canon.Geometry.Manifold.GenericMap.Graphic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The graphic of the cusp normal form

The derivative and the second derivatives of the cusp normal form `(x₀³ ± x₀x₁, x₁, x₂)`, its fold
points with their indices, and its graphic, the semicubical surface `{(-2s³, ∓3s², z)}`. -/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap.CuspForm

/-- The cusp normal form `(x₀³ + σx₀x₁, x₁, x₂)` with a real sign parameter `σ`. -/
def cuspF (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 ^ 3 + σ * x 0 * x 1, x 1, x 2]

/-- The library's cusp normal form of index `ε` is `cuspF ε`. -/
theorem normalForm_cusp (ε : ℤˣ) : SingularityType.cusp.normalForm ε = cuspF ((ε : ℤ) : ℝ) := rfl

/-- A derivative read along a line: for `F` differentiable at `a`, the derivative of
`t ↦ F (a + t • u)` at `0` is `fderiv F a u`. -/
theorem fderiv_apply_of_line {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {a u w : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F a) (h : HasDerivAt (fun t : ℝ => F (a + t • u)) w 0) :
    fderiv ℝ F a u = w := by
  have hl : HasDerivAt (fun t : ℝ => a + t • u) u 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
  have hF' : HasFDerivAt F (fderiv ℝ F a) ((fun t : ℝ => a + t • u) 0) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℝ) hl).unique h

/-- The derivative of the cusp normal form along the line `t ↦ a + t • v`. -/
theorem hasDerivAt_cuspF_line (σ : ℝ) (a v : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => cuspF σ (a + t • v))
      ![3 * (a 0 + s * v 0) ^ 2 * v 0 + σ * (v 0 * (a 1 + s * v 1) + (a 0 + s * v 0) * v 1),
        v 1, v 2] s := by
  have hl : ∀ i, HasDerivAt (fun t : ℝ => a i + t * v i) (v i) s := fun i => by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id s) (v i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => (a 0 + t * v 0) ^ 3 + σ * (a 0 + t * v 0) * (a 1 + t * v 1)) _ s
    have h := HasDerivAt.add (HasDerivAt.fun_pow (hl 0) 3)
      (HasDerivAt.mul (HasDerivAt.const_mul σ (hl 0)) (hl 1))
    refine HasDerivAt.congr_deriv h ?_
    try simp only [Fin.zero_eta, Matrix.cons_val_zero]
    push_cast
    ring
  · exact hl 1
  · exact hl 2

/-- The cusp normal form is differentiable. -/
theorem differentiable_cuspF (σ : ℝ) : Differentiable ℝ (cuspF σ) := by
  intro x
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 0 ^ 3 + σ * x 0 * x 1) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 1) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 2) x
    fun_prop

/-- The derivative of the cusp normal form at `a`. -/
theorem fderiv_cuspF (σ : ℝ) (a u : Fin 3 → ℝ) :
    fderiv ℝ (cuspF σ) a u = ![(3 * a 0 ^ 2 + σ * a 1) * u 0 + σ * a 0 * u 1, u 1, u 2] := by
  rw [fderiv_apply_of_line (differentiable_cuspF σ a) (hasDerivAt_cuspF_line σ a u 0)]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, zero_mul, add_zero]
    ring
  · rfl
  · rfl

/-- The derivative of the cusp normal form at `a` is onto exactly off the critical parabola
`3a₀² + σa₁ = 0`. -/
theorem surjective_fderiv_cuspF_iff (σ : ℝ) (a : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (cuspF σ) a) ↔ 3 * a 0 ^ 2 + σ * a 1 ≠ 0 := by
  constructor
  · intro h hD
    obtain ⟨u, hu⟩ := h ![1, 0, 0]
    rw [fderiv_cuspF] at hu
    have h1 := congrFun hu 1
    have h0 := congrFun hu 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
    rw [hD, h1] at h0
    simp at h0
  · intro hD w
    refine ⟨![(w 0 - σ * a 0 * w 1) / (3 * a 0 ^ 2 + σ * a 1), w 1, w 2], ?_⟩
    rw [fderiv_cuspF]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · rfl
    · rfl

/-- The second derivative of the cusp normal form along the line `t ↦ a + t • v`, at `0`. -/
theorem iteratedDeriv_two_cuspF_line (σ : ℝ) (a v : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => cuspF σ (a + t • v)) 0 =
      ![6 * a 0 * v 0 ^ 2 + 2 * σ * v 0 * v 1, 0, 0] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun t : ℝ => cuspF σ (a + t • v)) = fun s =>
      ![3 * (a 0 + s * v 0) ^ 2 * v 0 + σ * (v 0 * (a 1 + s * v 1) + (a 0 + s * v 0) * v 1),
        v 1, v 2] := by
    funext s
    exact (hasDerivAt_cuspF_line σ a v s).deriv
  rw [hd]
  have hl : ∀ i, HasDerivAt (fun t : ℝ => a i + t * v i) (v i) 0 := fun i => by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (v i))
  have h2 : HasDerivAt (fun s : ℝ =>
      ![3 * (a 0 + s * v 0) ^ 2 * v 0 + σ * (v 0 * (a 1 + s * v 1) + (a 0 + s * v 0) * v 1),
        v 1, v 2]) ![6 * a 0 * v 0 ^ 2 + 2 * σ * v 0 * v 1, 0, 0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := HasDerivAt.add
        (HasDerivAt.mul_const (HasDerivAt.const_mul 3 (HasDerivAt.fun_pow (hl 0) 2)) (v 0))
        (HasDerivAt.const_mul σ (HasDerivAt.add (HasDerivAt.const_mul (v 0) (hl 1))
          (HasDerivAt.mul_const (hl 0) (v 1))))
      convert h using 1
      · funext s
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply]
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        push_cast
        ring
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  exact h2.deriv

/-- A point `a` is a fold point of index `ε` of the cusp normal form (`σ = ±1`) exactly when it lies
on the critical parabola and `εa₀ > 0`. -/
theorem isFoldOfIndexAt_cuspF_iff (σ : ℝ) (a : Fin 3 → ℝ) (ε : ℤˣ) :
    IsFoldOfIndexAt (cuspF σ) a ε ↔ 3 * a 0 ^ 2 + σ * a 1 = 0 ∧ 0 < ((ε : ℤ) : ℝ) * a 0 := by
  constructor
  · rintro ⟨hns, -, v, hv, hker, c, hc, u, hu⟩
    have hD : 3 * a 0 ^ 2 + σ * a 1 = 0 := by
      by_contra h
      exact hns ((surjective_fderiv_cuspF_iff σ a).2 h)
    refine ⟨hD, ?_⟩
    rw [fderiv_cuspF] at hker
    have hv1 : v 1 = 0 := by simpa using congrFun hker 1
    have hv2 : v 2 = 0 := by simpa using congrFun hker 2
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact hv1
      · exact hv2
    rw [iteratedDeriv_two_cuspF_line, fderiv_cuspF] at hu
    have hu1 := congrFun hu 1
    have hu0 := congrFun hu 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hu1 hu0
    simp only [Pi.single_apply, if_false, mul_zero, zero_add, one_ne_zero] at hu1
    rw [hD, hv1, ← hu1] at hu0
    simp only [Pi.single_apply, if_true, mul_one, zero_mul, mul_zero, add_zero] at hu0
    have hpos : 0 < v 0 ^ 2 := by positivity
    have : c = 6 * a 0 * v 0 ^ 2 := hu0.symm
    rw [this] at hc
    have : 0 < ((ε : ℤ) : ℝ) * a 0 * (6 * v 0 ^ 2) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  · rintro ⟨hD, hε⟩
    refine ⟨fun h => (surjective_fderiv_cuspF_iff σ a).1 h hD, fun w => ⟨![0, w 1, w 2], ?_, ?_⟩,
      Pi.single 0 1, ?_, ?_, 6 * a 0, ?_, 0, ?_⟩
    · rw [fderiv_cuspF]
      rfl
    · rw [fderiv_cuspF]
      rfl
    · intro h
      have := congrFun h 0
      simp at this
    · rw [fderiv_cuspF]
      ext i
      fin_cases i
      · simp [hD]
      · simp
      · simp
    · linarith
    · rw [iteratedDeriv_two_cuspF_line]
      ext i
      fin_cases i
      · simp
      · simp
      · simp

/-- The graphic of the cusp normal form (`σ² = 1`): the semicubical curve `{(-2s³, -3σs², z)}`. -/
theorem graphic_cuspF (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (cuspF σ) =
      {z | ∃ s, z 0 = -2 * s ^ 3 ∧ z 1 = -3 * σ * s ^ 2} := by
  ext z
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hD : 3 * a 0 ^ 2 + σ * a 1 = 0 := by
      by_contra h
      exact ha ((surjective_fderiv_cuspF_iff σ a).2 h)
    have ha1 : a 1 = -3 * σ * a 0 ^ 2 := by linear_combination σ * hD - a 1 * hσ
    refine ⟨a 0, ?_, ?_⟩
    · show a 0 ^ 3 + σ * a 0 * a 1 = _
      rw [ha1]
      linear_combination (-3 * a 0 ^ 3) * hσ
    · exact ha1
  · rintro ⟨s, h0, h1⟩
    refine ⟨![s, -3 * σ * s ^ 2, z 2], ?_, ?_⟩
    · intro h
      refine (surjective_fderiv_cuspF_iff σ _).1 h ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-3 * s ^ 2) * hσ
    · ext i
      fin_cases i
      · show s ^ 3 + σ * s * (-3 * σ * s ^ 2) = z 0
        rw [h0]
        linear_combination (-3 * s ^ 3) * hσ
      · exact h1.symm
      · rfl

/-- The fold graphic of index `ε` of the cusp normal form (`σ² = 1`): the branch `0 < εs`. -/
theorem foldGraphic_cuspF (σ : ℝ) (hσ : σ ^ 2 = 1) (ε : ℤˣ) :
    foldGraphic (cuspF σ) ε =
      {z | ∃ s, 0 < ((ε : ℤ) : ℝ) * s ∧ z 0 = -2 * s ^ 3 ∧ z 1 = -3 * σ * s ^ 2} := by
  ext z
  simp only [foldGraphic, mem_image, mem_ofPred_eq, isFoldOfIndexAt_cuspF_iff]
  constructor
  · rintro ⟨a, ⟨hD, hε⟩, rfl⟩
    have ha1 : a 1 = -3 * σ * a 0 ^ 2 := by linear_combination σ * hD - a 1 * hσ
    refine ⟨a 0, hε, ?_, ?_⟩
    · show a 0 ^ 3 + σ * a 0 * a 1 = _
      rw [ha1]
      linear_combination (-3 * a 0 ^ 3) * hσ
    · exact ha1
  · rintro ⟨s, hε, h0, h1⟩
    refine ⟨![s, -3 * σ * s ^ 2, z 2], ⟨?_, hε⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-3 * s ^ 2) * hσ
    · ext i
      fin_cases i
      · show s ^ 3 + σ * s * (-3 * σ * s ^ 2) = z 0
        rw [h0]
        linear_combination (-3 * s ^ 3) * hσ
      · exact h1.symm
      · rfl

/-- `y² = t³` exactly when `(y, t) = (-s³, s²)` for some real `s`. -/
theorem exists_cube_iff (y t : ℝ) : (∃ s, y = -s ^ 3 ∧ t = s ^ 2) ↔ y ^ 2 = t ^ 3 := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    ring
  · intro h
    have ht : 0 ≤ t := by
      by_contra ht
      have : t ^ 3 < 0 := Odd.pow_neg (by decide) (lt_of_not_ge ht)
      nlinarith [sq_nonneg y]
    have hrt : t = √t ^ 2 := (Real.sq_sqrt ht).symm
    have hprod : (y - √t ^ 3) * (y + √t ^ 3) = 0 := by
      rw [hrt] at h
      linear_combination h
    rcases mul_eq_zero.1 hprod with h1 | h1
    · exact ⟨-√t, by linear_combination h1, by rw [neg_sq]; exact hrt⟩
    · exact ⟨√t, by linear_combination h1, hrt⟩

/-- A unit of `ℤ` squares to `1` in `ℝ`. -/
theorem units_sq (ε : ℤˣ) : ((ε : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

end GenericMap.CuspForm

end
