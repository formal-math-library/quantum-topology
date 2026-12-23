/-
Winding numbers of loops around the origin of the plane: free homotopies, linear loops, and the
index of a zero with invertible derivative.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Winding numbers and the index of a zero

The winding number of a loop of the unit circle is its image under
`Circle.fundamentalGroupEquiv`.  A loop in the punctured plane is recorded through its direction,
the loop of the unit circle obtained by normalising.

* `Circle.unitVector`: the point of the unit circle in the direction of a nonzero complex number.
* `Circle.fundamentalGroupEquiv_transport`: the winding number does not change when the base
  point is moved along a path.
* `Circle.fundamentalGroupEquiv_eq_of_freeHomotopy`: freely homotopic loops have the same winding
  number.
* `Circle.winding_linear_pos`, `Circle.winding_linear_neg`: the loop
  `s ↦ a e^{2πis} + b e^{-2πis}` winds once counterclockwise if `‖b‖ < ‖a‖`, once clockwise if
  `‖a‖ < ‖b‖`.
* `Circle.winding_of_hasFDerivAt_pos`, `Circle.winding_of_hasFDerivAt_neg`: if `h` vanishes at
  the origin only (in the closed unit disc) and is real-differentiable there with derivative of
  positive (negative) determinant, the image under `h` of the unit circle winds once
  counterclockwise (clockwise) around the origin.
-/

open unitInterval

namespace Circle

/-- The point of the unit circle in the direction of a nonzero complex number. -/
noncomputable def unitVector (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 hz)⟩

theorem coe_unitVector (z : ℂ) (hz : z ≠ 0) : (unitVector z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

/-- A point `u` of the unit circle of which `v` is a positive multiple is the direction of
`v`. -/
theorem eq_unitVector {u : Circle} {v : ℂ} {c : ℝ} (hc : 0 < c) (h : v = c * (u : ℂ)) :
    ∃ hv : v ≠ 0, u = unitVector v hv := by
  have hv : v ≠ 0 := by
    rw [h]
    exact mul_ne_zero (by exact_mod_cast hc.ne') (Circle.coe_ne_zero u)
  refine ⟨hv, Circle.ext ?_⟩
  have hn : ‖v‖ = c := by
    rw [h, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [coe_unitVector, hn, h, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hc']

/-- A nonzero complex number is its norm times its direction. -/
theorem norm_mul_unitVector (z : ℂ) (hz : z ≠ 0) : z = (‖z‖ : ℝ) * (unitVector z hz : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [coe_unitVector, mul_div_cancel₀ _ hn]

theorem unitVector_congr {z z' : ℂ} (h : z = z') (hz : z ≠ 0) (hz' : z' ≠ 0) :
    unitVector z hz = unitVector z' hz' := by
  subst h
  rfl

/-- A continuous nowhere vanishing family of complex numbers has a continuous direction. -/
noncomputable def unitVectorMap {α : Type*} [TopologicalSpace α] (k : α → ℂ) (hk : Continuous k)
    (h0 : ∀ a, k a ≠ 0) : C(α, Circle) where
  toFun a := unitVector (k a) (h0 a)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact hk.div₀ (Complex.continuous_ofReal.comp hk.norm)
      fun a => by simpa using h0 a

@[simp]
theorem unitVectorMap_apply {α : Type*} [TopologicalSpace α] (k : α → ℂ) (hk : Continuous k)
    (h0 : ∀ a, k a ≠ 0) (a : α) : unitVectorMap k hk h0 a = unitVector (k a) (h0 a) := rfl

/-- The winding number of a loop of the unit circle is unchanged when the loop is carried to
another base point along a path. -/
theorem fundamentalGroupEquiv_transport {z z' : Circle} (δ : Path z z')
    (g : FundamentalGroup Circle z) :
    fundamentalGroupEquiv z' (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      fundamentalGroupEquiv z g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨Γ, hΓ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift γ
  have hΓ0 : Circle.exp (Γ 0) = z := (hΓ 0).trans γ.source
  obtain ⟨Δ, hΔ0, hΔ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift_from δ (Γ 0) hΓ0
  set k : ℤ := Multiplicative.toAdd (fundamentalGroupEquiv z
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) with hk
  have hk1 : Γ 1 = Γ 0 + k * (2 * Real.pi) :=
    (fundamentalGroupEquiv_apply_eq_iff γ Γ hΓ k).1 rfl
  -- the three pieces of the lift of the conjugated loop
  let P₁ : Path (Δ 1) (Γ 0) :=
    { toFun := fun t => Δ (σ t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [hΔ0] }
  let P₂ : Path (Γ 0) (Γ 1) :=
    { toFun := fun t => Γ t
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let P₃ : Path (Γ 1) (Δ 1 + k * (2 * Real.pi)) :=
    { toFun := fun t => Δ t + k * (2 * Real.pi)
      continuous_toFun := by fun_prop
      source' := by rw [hΔ0, hk1]
      target' := rfl }
  let P : C(I, ℝ) := (P₁.trans (P₂.trans P₃)).toContinuousMap
  have hP : ∀ t, Circle.exp (P t) = (δ.symm.trans (γ.trans δ)) t := by
    intro t
    show Circle.exp ((P₁.trans (P₂.trans P₃)) t) = _
    simp only [Path.trans_apply]
    split_ifs
    · show Circle.exp (Δ (σ _)) = δ (σ _)
      exact hΔ _
    · show Circle.exp (Γ _) = γ _
      exact hΓ _
    · show Circle.exp (Δ _ + k * (2 * Real.pi)) = δ _
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      exact hΔ _
  have h := (fundamentalGroupEquiv_apply_eq_iff (δ.symm.trans (γ.trans δ)) P hP k).2 (by
    show (P₁.trans (P₂.trans P₃)) 1 = (P₁.trans (P₂.trans P₃)) 0 + k * (2 * Real.pi)
    rw [Path.target, Path.source])
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, h, hk]
  rfl

/-- Two loops of the unit circle joined by a free homotopy have the same winding number. -/
theorem fundamentalGroupEquiv_eq_of_freeHomotopy (K : C(I × I, Circle))
    (hK : ∀ r, K (r, 0) = K (r, 1)) {z₀ z₁ : Circle} (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (h₀ : ∀ s, γ₀ s = K (0, s)) (h₁ : ∀ s, γ₁ s = K (1, s)) :
    fundamentalGroupEquiv z₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀)) =
      fundamentalGroupEquiv z₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)) := by
  let δ : Path z₀ z₁ :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := by fun_prop
      source' := by rw [← h₀ 0, γ₀.source]
      target' := by rw [← h₁ 0, γ₁.source] }
  have h := FundamentalGroup.transport_of_freeHomotopy K hK γ₀ γ₁ δ h₀ h₁ (fun r => rfl)
  rw [← h, fundamentalGroupEquiv_transport]

/-- The loop `s ↦ a e^{2πis}`, `a ≠ 0`, winds once counterclockwise around the origin. -/
theorem winding_rotation_pos {a : ℂ} (ha : a ≠ 0) {z : Circle} (γ : Path z z)
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧
      a * Complex.exp (2 * Real.pi * s * Complex.I) = c * (γ s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  refine (fundamentalGroupEquiv_apply_eq_iff γ
    ⟨fun s => a.arg + 2 * Real.pi * s, by fun_prop⟩ (fun s => ?_) 1).2 ?_
  · obtain ⟨c, hc, h⟩ := hγ s
    apply Circle.ext
    show (Circle.exp (a.arg + 2 * Real.pi * s) : ℂ) = γ s
    have h1 : ‖a‖ = c := by
      have := congrArg norm h
      rwa [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hc.le, show (2 * Real.pi * s * Complex.I : ℂ) =
          ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at this
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have h2 : (γ s : ℂ) = a * Complex.exp (2 * Real.pi * s * Complex.I) / c := by
      rw [h, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hc']
    rw [h2, Circle.coe_exp, ← h1]
    push_cast
    rw [add_mul, Complex.exp_add]
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I a]
    have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
    field_simp
  · show a.arg + 2 * Real.pi * ((1 : I) : ℝ) = a.arg + 2 * Real.pi * ((0 : I) : ℝ) +
      ((1 : ℤ) : ℝ) * (2 * Real.pi)
    simp

/-- The loop `s ↦ b e^{-2πis}`, `b ≠ 0`, winds once clockwise around the origin. -/
theorem winding_rotation_neg {b : ℂ} (hb : b ≠ 0) {z : Circle} (γ : Path z z)
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧
      b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = c * (γ s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-1) := by
  refine (fundamentalGroupEquiv_apply_eq_iff γ
    ⟨fun s => b.arg - 2 * Real.pi * s, by fun_prop⟩ (fun s => ?_) (-1)).2 ?_
  · obtain ⟨c, hc, h⟩ := hγ s
    apply Circle.ext
    show (Circle.exp (b.arg - 2 * Real.pi * s) : ℂ) = γ s
    have h1 : ‖b‖ = c := by
      have := congrArg norm h
      rwa [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hc.le, show (-(2 * Real.pi * s * Complex.I) : ℂ) =
          ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at this
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have h2 : (γ s : ℂ) = b * Complex.exp (-(2 * Real.pi * s * Complex.I)) / c := by
      rw [h, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hc']
    rw [h2, Circle.coe_exp, ← h1]
    push_cast
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add]
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I b]
    have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
    field_simp
  · show b.arg - 2 * Real.pi * ((1 : I) : ℝ) = b.arg - 2 * Real.pi * ((0 : I) : ℝ) +
      ((-1 : ℤ) : ℝ) * (2 * Real.pi)
    simp
    ring

/-- The loop of the unit circle that follows the direction of a closed curve of nonzero complex
numbers. -/
noncomputable def unitVectorLoop (v : I → ℂ) (hv : Continuous v) (h0 : ∀ s, v s ≠ 0)
    (h01 : v 0 = v 1) : Path (unitVector (v 0) (h0 0)) (unitVector (v 0) (h0 0)) where
  toFun s := unitVector (v s) (h0 s)
  continuous_toFun := (unitVectorMap v hv h0).continuous
  source' := rfl
  target' := unitVector_congr h01.symm _ _

/-- The loop `s ↦ a e^{2πis} + b e^{-2πis}` winds once counterclockwise around the origin when
`‖b‖ < ‖a‖`. -/
theorem winding_linear_pos {a b : ℂ} (hab : ‖b‖ < ‖a‖) {z : Circle} (γ : Path z z)
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧ a * Complex.exp (2 * Real.pi * s * Complex.I) +
      b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = c * (γ s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  have hn : ∀ s : I, ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := fun s => by
    rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hn' : ∀ s : I, ‖Complex.exp (-(2 * Real.pi * s * Complex.I))‖ = 1 := fun s => by
    rw [show (-(2 * Real.pi * s * Complex.I) : ℂ) = ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let k : I × I → ℂ := fun x => a * Complex.exp (2 * Real.pi * x.2 * Complex.I) +
    (x.1 : ℝ) * b * Complex.exp (-(2 * Real.pi * x.2 * Complex.I))
  have hk : Continuous k := by fun_prop
  have h0 : ∀ x, k x ≠ 0 := by
    intro x hx
    have h1 : ‖a * Complex.exp (2 * Real.pi * x.2 * Complex.I)‖ = ‖a‖ := by
      rw [norm_mul, hn, mul_one]
    have h2 : ‖(x.1 : ℝ) * b * Complex.exp (-(2 * Real.pi * x.2 * Complex.I))‖ ≤ ‖b‖ := by
      rw [norm_mul, norm_mul, hn', mul_one, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) x.1.2.2
    have h3 : a * Complex.exp (2 * Real.pi * x.2 * Complex.I) =
        -((x.1 : ℝ) * b * Complex.exp (-(2 * Real.pi * x.2 * Complex.I))) :=
      eq_neg_of_add_eq_zero_left hx
    rw [h3, norm_neg] at h1
    linarith
  let K : C(I × I, Circle) := unitVectorMap k hk h0
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    refine unitVector_congr ?_ (h0 (r, 0)) (h0 (r, 1))
    show a * Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I) +
        (r : ℝ) * b * Complex.exp (-(2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
      a * Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I) +
        (r : ℝ) * b * Complex.exp (-(2 * Real.pi * ((1 : I) : ℝ) * Complex.I))
    simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
  let γ₀ : Path (K (0, 0)) (K (0, 0)) :=
    { toFun := fun s => K (0, s)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := (hK 0).symm }
  have hγ₀ : fundamentalGroupEquiv (K (0, 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀)) = Multiplicative.ofAdd 1 := by
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hab
      exact absurd hab (not_lt.2 (norm_nonneg b))
    refine winding_rotation_pos ha γ₀ fun s => ?_
    have hks : k (0, s) = a * Complex.exp (2 * Real.pi * s * Complex.I) := by
      show a * Complex.exp (2 * Real.pi * s * Complex.I) +
        (((0 : I) : ℝ) : ℂ) * b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = _
      simp
    refine ⟨‖k (0, s)‖, norm_pos_iff.2 (h0 _), ?_⟩
    rw [← hks]
    exact norm_mul_unitVector _ (h0 _)
  rw [← hγ₀]
  refine (fundamentalGroupEquiv_eq_of_freeHomotopy K hK γ₀ γ (fun s => rfl) fun s => ?_).symm
  obtain ⟨c, hc, h⟩ := hγ s
  have hks : k (1, s) = c * (γ s : ℂ) := by
    rw [← h]
    show a * Complex.exp (2 * Real.pi * s * Complex.I) +
      (((1 : I) : ℝ) : ℂ) * b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = _
    simp
  obtain ⟨_, h'⟩ := eq_unitVector hc hks
  exact h'

/-- The loop `s ↦ a e^{2πis} + b e^{-2πis}` winds once clockwise around the origin when
`‖a‖ < ‖b‖`. -/
theorem winding_linear_neg {a b : ℂ} (hab : ‖a‖ < ‖b‖) {z : Circle} (γ : Path z z)
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧ a * Complex.exp (2 * Real.pi * s * Complex.I) +
      b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = c * (γ s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-1) := by
  have hn : ∀ s : I, ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := fun s => by
    rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hn' : ∀ s : I, ‖Complex.exp (-(2 * Real.pi * s * Complex.I))‖ = 1 := fun s => by
    rw [show (-(2 * Real.pi * s * Complex.I) : ℂ) = ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let k : I × I → ℂ := fun x => (x.1 : ℝ) * a * Complex.exp (2 * Real.pi * x.2 * Complex.I) +
    b * Complex.exp (-(2 * Real.pi * x.2 * Complex.I))
  have hk : Continuous k := by fun_prop
  have h0 : ∀ x, k x ≠ 0 := by
    intro x hx
    have h1 : ‖b * Complex.exp (-(2 * Real.pi * x.2 * Complex.I))‖ = ‖b‖ := by
      rw [norm_mul, hn', mul_one]
    have h2 : ‖(x.1 : ℝ) * a * Complex.exp (2 * Real.pi * x.2 * Complex.I)‖ ≤ ‖a‖ := by
      rw [norm_mul, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) x.1.2.2
    have h3 : b * Complex.exp (-(2 * Real.pi * x.2 * Complex.I)) =
        -((x.1 : ℝ) * a * Complex.exp (2 * Real.pi * x.2 * Complex.I)) :=
      eq_neg_of_add_eq_zero_right hx
    rw [h3, norm_neg] at h1
    linarith
  let K : C(I × I, Circle) := unitVectorMap k hk h0
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    refine unitVector_congr ?_ (h0 (r, 0)) (h0 (r, 1))
    show (r : ℝ) * a * Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I) +
        b * Complex.exp (-(2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
      (r : ℝ) * a * Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I) +
        b * Complex.exp (-(2 * Real.pi * ((1 : I) : ℝ) * Complex.I))
    simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
  let γ₀ : Path (K (0, 0)) (K (0, 0)) :=
    { toFun := fun s => K (0, s)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := (hK 0).symm }
  have hγ₀ : fundamentalGroupEquiv (K (0, 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀)) = Multiplicative.ofAdd (-1) := by
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hab
      exact absurd hab (not_lt.2 (norm_nonneg a))
    refine winding_rotation_neg hb γ₀ fun s => ?_
    have hks : k (0, s) = b * Complex.exp (-(2 * Real.pi * s * Complex.I)) := by
      show (((0 : I) : ℝ) : ℂ) * a * Complex.exp (2 * Real.pi * s * Complex.I) +
        b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = _
      simp
    refine ⟨‖k (0, s)‖, norm_pos_iff.2 (h0 _), ?_⟩
    rw [← hks]
    exact norm_mul_unitVector _ (h0 _)
  rw [← hγ₀]
  refine (fundamentalGroupEquiv_eq_of_freeHomotopy K hK γ₀ γ (fun s => rfl) fun s => ?_).symm
  obtain ⟨c, hc, h⟩ := hγ s
  have hks : k (1, s) = c * (γ s : ℂ) := by
    rw [← h]
    show (((1 : I) : ℝ) : ℂ) * a * Complex.exp (2 * Real.pi * s * Complex.I) +
      b * Complex.exp (-(2 * Real.pi * s * Complex.I)) = _
    simp
  obtain ⟨_, h'⟩ := eq_unitVector hc hks
  exact h'

/-- A real-linear map of the complex plane is `w ↦ a w + b w̄` for the complex numbers `a`, `b`
below, and the difference of their squared norms is its determinant. -/
theorem linear_eq_add_conj (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (⟨((A 1).re + (A Complex.I).im) / 2, ((A 1).im - (A Complex.I).re) / 2⟩ : ℂ) * w +
      (⟨((A 1).re - (A Complex.I).im) / 2, ((A 1).im + (A Complex.I).re) / 2⟩ : ℂ) *
        (starRingEnd ℂ) w := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hA : A w = (w.re : ℝ) • A 1 + (w.im : ℝ) • A Complex.I := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  rw [hA]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- The homotopy behind the index of a zero: if `h` vanishes in the closed unit disc only at the
origin and is real-differentiable at the origin with an injective derivative `A`, the image under
`h` of the unit circle has the same winding number around the origin as its image under `A`. -/
theorem winding_of_hasFDerivAt_eq {h : ℂ → ℂ} (hc : Continuous h) (h0 : h 0 = 0)
    (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt h A 0)
    (hA0 : ∀ w, w ≠ 0 → A w ≠ 0) {z z' : Circle} (γ : Path z z) (γ' : Path z' z')
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧
      h (Complex.exp (2 * Real.pi * s * Complex.I)) = c * (γ s : ℂ))
    (hγ' : ∀ s : I, ∃ c : ℝ, 0 < c ∧
      A (Complex.exp (2 * Real.pi * s * Complex.I)) = c * (γ' s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      fundamentalGroupEquiv z' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) := by
  have hn : ∀ s : I, ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := fun s => by
    rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  -- the remainder of `h` divided by the norm
  let ρ : ℂ → ℂ := fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * (h w - A w)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρ : Continuous ρ := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have h1 := hasFDerivAt_iff_tendsto.1 hA
      show Filter.Tendsto ρ (nhds 0) (nhds (ρ 0))
      rw [hρ0, tendsto_zero_iff_norm_tendsto_zero]
      refine h1.congr fun w => ?_
      simp only [ρ, sub_zero, h0, norm_mul, Complex.norm_real, norm_inv, norm_norm]
    · exact (Complex.continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw))).mul
        (hc.sub A.continuous).continuousAt
  let k : I × I → ℂ := fun x => A (Complex.exp (2 * Real.pi * x.2 * Complex.I)) +
    ρ ((x.1 : ℝ) * Complex.exp (2 * Real.pi * x.2 * Complex.I))
  have hk : Continuous k :=
    (A.continuous.comp (by fun_prop)).add (hρ.comp (by fun_prop))
  have hkey : ∀ x : I × I, 0 < (x.1 : ℝ) →
      ((x.1 : ℝ) : ℂ) * k x = h ((x.1 : ℝ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)) := by
    intro x hx
    have h1 : ‖((x.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)‖ = x.1 := by
      rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have h2 : A (((x.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)) =
        ((x.1 : ℝ) : ℂ) * A (Complex.exp (2 * Real.pi * x.2 * Complex.I)) := by
      rw [← Complex.real_smul, map_smul, Complex.real_smul]
    have hx' : ((x.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    show ((x.1 : ℝ) : ℂ) * (A (Complex.exp (2 * Real.pi * x.2 * Complex.I)) +
      ((‖((x.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)‖⁻¹ : ℝ) : ℂ) *
        (h (((x.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)) -
          A (((x.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)))) = _
    rw [h1, h2]
    push_cast
    field_simp
    ring
  have hk0 : ∀ x, k x ≠ 0 := by
    intro x hx
    rcases x.1.2.1.eq_or_lt with h1 | h1
    · have h2 : k x = A (Complex.exp (2 * Real.pi * x.2 * Complex.I)) := by
        show A (Complex.exp (2 * Real.pi * x.2 * Complex.I)) +
          ρ ((x.1 : ℝ) * Complex.exp (2 * Real.pi * x.2 * Complex.I)) = _
        rw [← h1]
        simp [hρ0]
      rw [h2] at hx
      exact hA0 _ (Complex.exp_ne_zero _) hx
    · have h2 := hkey x h1
      rw [hx, mul_zero] at h2
      refine hne _ ?_ ?_ h2.symm
      · exact mul_ne_zero (by exact_mod_cast h1.ne') (Complex.exp_ne_zero _)
      · rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
        exact x.1.2.2
  let K : C(I × I, Circle) := unitVectorMap k hk hk0
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    refine unitVector_congr ?_ (hk0 (r, 0)) (hk0 (r, 1))
    show A (Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) +
        ρ ((r : ℝ) * Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
      A (Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I)) +
        ρ ((r : ℝ) * Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I))
    simp [Complex.exp_two_pi_mul_I]
  refine (fundamentalGroupEquiv_eq_of_freeHomotopy K hK γ' γ (fun s => ?_) fun s => ?_).symm
  · obtain ⟨c, hc', h'⟩ := hγ' s
    have hks : k (0, s) = c * (γ' s : ℂ) := by
      rw [← h']
      show A (Complex.exp (2 * Real.pi * s * Complex.I)) +
        ρ ((((0 : I) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I)) = _
      simp [hρ0]
    obtain ⟨_, h''⟩ := eq_unitVector hc' hks
    exact h''
  · obtain ⟨c, hc', h'⟩ := hγ s
    have hks : k (1, s) = c * (γ s : ℂ) := by
      have := hkey (1, s) (by simp)
      simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul] at this
      rw [this, h']
    obtain ⟨_, h''⟩ := eq_unitVector hc' hks
    exact h''

/-- The index of a zero with derivative of positive determinant.  Let `h` be a continuous map
of the complex plane that vanishes in the closed unit disc only at the origin and is
real-differentiable at the origin, with a derivative `A` of positive determinant.  Then the image
under `h` of the unit circle winds once counterclockwise around the origin. -/
theorem winding_of_hasFDerivAt_pos {h : ℂ → ℂ} (hc : Continuous h) (h0 : h 0 = 0)
    (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt h A 0)
    (hdet : 0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧
      h (Complex.exp (2 * Real.pi * s * Complex.I)) = c * (γ s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  set a : ℂ := ⟨((A 1).re + (A Complex.I).im) / 2, ((A 1).im - (A Complex.I).re) / 2⟩ with ha
  set b : ℂ := ⟨((A 1).re - (A Complex.I).im) / 2, ((A 1).im + (A Complex.I).re) / 2⟩ with hb
  have hab : ‖b‖ < ‖a‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
    nlinarith
  have hlin : ∀ s : I, A (Complex.exp (2 * Real.pi * s * Complex.I)) =
      a * Complex.exp (2 * Real.pi * s * Complex.I) +
        b * Complex.exp (-(2 * Real.pi * s * Complex.I)) := by
    intro s
    have hcj : (starRingEnd ℂ) (2 * Real.pi * s * Complex.I) = -(2 * Real.pi * s * Complex.I) := by
      rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [linear_eq_add_conj A, ← Complex.exp_conj, hcj]
  have hA0 : ∀ w, w ≠ 0 → A w ≠ 0 := by
    intro w hw hAw
    rw [linear_eq_add_conj A] at hAw
    have h1 : ‖a * w‖ = ‖b * (starRingEnd ℂ) w‖ := by
      rw [eq_neg_of_add_eq_zero_left hAw, norm_neg]
    rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
    have h2 : ‖a‖ = ‖b‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 hw) h1
    linarith
  have hv0 : ∀ s : I, A (Complex.exp (2 * Real.pi * s * Complex.I)) ≠ 0 :=
    fun s => hA0 _ (Complex.exp_ne_zero _)
  have hv : Continuous fun s : I => A (Complex.exp (2 * Real.pi * s * Complex.I)) :=
    A.continuous.comp (by fun_prop)
  have h01 : A (Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
      A (Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I)) := by
    simp [Complex.exp_two_pi_mul_I]
  rw [winding_of_hasFDerivAt_eq hc h0 hne hA hA0 γ (unitVectorLoop _ hv hv0 h01) hγ
    (fun s => ⟨_, norm_pos_iff.2 (hv0 s), norm_mul_unitVector _ (hv0 s)⟩)]
  refine winding_linear_pos hab _ fun s => ⟨_, norm_pos_iff.2 (hv0 s), ?_⟩
  rw [← hlin s]
  exact norm_mul_unitVector _ (hv0 s)

/-- The index of a zero with derivative of negative determinant.  Let `h` be a continuous map
of the complex plane that vanishes in the closed unit disc only at the origin and is
real-differentiable at the origin, with a derivative `A` of negative determinant.  Then the image
under `h` of the unit circle winds once clockwise around the origin. -/
theorem winding_of_hasFDerivAt_neg {h : ℂ → ℂ} (hc : Continuous h) (h0 : h 0 = 0)
    (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt h A 0)
    (hdet : (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re < 0)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ s : I, ∃ c : ℝ, 0 < c ∧
      h (Complex.exp (2 * Real.pi * s * Complex.I)) = c * (γ s : ℂ)) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-1) := by
  set a : ℂ := ⟨((A 1).re + (A Complex.I).im) / 2, ((A 1).im - (A Complex.I).re) / 2⟩ with ha
  set b : ℂ := ⟨((A 1).re - (A Complex.I).im) / 2, ((A 1).im + (A Complex.I).re) / 2⟩ with hb
  have hab : ‖a‖ < ‖b‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg b) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
    nlinarith
  have hlin : ∀ s : I, A (Complex.exp (2 * Real.pi * s * Complex.I)) =
      a * Complex.exp (2 * Real.pi * s * Complex.I) +
        b * Complex.exp (-(2 * Real.pi * s * Complex.I)) := by
    intro s
    have hcj : (starRingEnd ℂ) (2 * Real.pi * s * Complex.I) = -(2 * Real.pi * s * Complex.I) := by
      rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [linear_eq_add_conj A, ← Complex.exp_conj, hcj]
  have hA0 : ∀ w, w ≠ 0 → A w ≠ 0 := by
    intro w hw hAw
    rw [linear_eq_add_conj A] at hAw
    have h1 : ‖a * w‖ = ‖b * (starRingEnd ℂ) w‖ := by
      rw [eq_neg_of_add_eq_zero_left hAw, norm_neg]
    rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
    have h2 : ‖a‖ = ‖b‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 hw) h1
    linarith
  have hv0 : ∀ s : I, A (Complex.exp (2 * Real.pi * s * Complex.I)) ≠ 0 :=
    fun s => hA0 _ (Complex.exp_ne_zero _)
  have hv : Continuous fun s : I => A (Complex.exp (2 * Real.pi * s * Complex.I)) :=
    A.continuous.comp (by fun_prop)
  have h01 : A (Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
      A (Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I)) := by
    simp [Complex.exp_two_pi_mul_I]
  rw [winding_of_hasFDerivAt_eq hc h0 hne hA hA0 γ (unitVectorLoop _ hv hv0 h01) hγ
    (fun s => ⟨_, norm_pos_iff.2 (hv0 s), norm_mul_unitVector _ (hv0 s)⟩)]
  refine winding_linear_neg hab _ fun s => ⟨_, norm_pos_iff.2 (hv0 s), ?_⟩
  rw [← hlin s]
  exact norm_mul_unitVector _ (hv0 s)

end Circle
