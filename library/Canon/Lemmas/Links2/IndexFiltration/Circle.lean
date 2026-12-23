import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Links2.FramedFunction.Curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Framed functions on the circle

The circle of radius `1/8` about the point `(0, 1/2)` of the plane has a height in each direction.
Each of these functions has one maximum, and its two frames make it a framed function.
-/

open HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.IndexFiltration

open FramedFunction

/-- The rotation of a point of the circle about its centre. -/
noncomputable def circleRotation (x : Total 1 1 0) (y : EuclideanSpace ℝ (Fin 1)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => x.1 0 * Real.cos (lineCoordinate y) - (x.2.1 0 - 1 / 2) * Real.sin (lineCoordinate y),
    fun _ => 1 / 2 + ((x.2.1 0 - 1 / 2) * Real.cos (lineCoordinate y) +
      x.1 0 * Real.sin (lineCoordinate y)))

/-- The tangent vector of the rotation. -/
noncomputable def circleTangent (x : Total 1 1 0) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => -(x.2.1 0 - 1 / 2), fun _ => x.1 0)

variable {x : Total 1 1 0}

/-- The derivative of the rotation is its tangent vector. -/
theorem fderiv_circleRotation (u : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (circleRotation x) 0 u = lineCoordinate u • circleTangent x := by
  have h1 := lineCoordinate.hasFDerivAt (x := 0)
  have h2 := ((hasFDerivAt_pi.2 fun _ : Fin 1 => (h1.cos.const_mul (x.1 0)).sub
    (h1.sin.const_mul (x.2.1 0 - 1 / 2))).prodMk (hasFDerivAt_pi.2 fun _ : Fin 1 =>
      ((h1.cos.const_mul (x.2.1 0 - 1 / 2)).add
        (h1.sin.const_mul (x.1 0))).const_add (1 / 2))).fderiv
  refine (DFunLike.congr_fun h2 u).trans (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
  · simp [circleTangent]
    ring

/-- The rotation parametrises the circle. -/
theorem isParametrization_circleRotation (hx : x ∈ circleSet) :
    IsParametrization circleSet x (circleRotation x) := by
  have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
  have h1 : ContDiff ℝ ∞ (circleRotation x) := by
    have h1 : ContDiff ℝ ∞ fun y => Real.cos (lineCoordinate y) :=
      Real.contDiff_cos.comp lineCoordinate.contDiff
    have h2 : ContDiff ℝ ∞ fun y => Real.sin (lineCoordinate y) :=
      Real.contDiff_sin.comp lineCoordinate.contDiff
    unfold circleRotation
    fun_prop
  refine ⟨.of_forall fun y => h1.contDiffAt, ?_, fun u w h => ?_, .of_forall fun y => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp [circleRotation, Fin.fin_one_eq_zero i]
  · rw [fderiv_circleRotation, fderiv_circleRotation] at h
    have h2 := congrFun (congrArg Prod.fst h) 0
    have h3 := congrFun (congrArg Prod.snd h) 0
    simp only [circleTangent, Prod.smul_mk, Pi.smul_apply, smul_eq_mul] at h2 h3
    refine lineCoordinate.injective ?_
    linear_combination 64 * x.1 0 * h3 - 64 * (x.2.1 0 - 1 / 2) * h2 - 64 *
      (lineCoordinate u - lineCoordinate w) * hx'
  · change (x.1 0 * Real.cos _ - (x.2.1 0 - 1 / 2) * Real.sin _) ^ 2 +
      (1 / 2 + ((x.2.1 0 - 1 / 2) * Real.cos _ + x.1 0 * Real.sin _) - 1 / 2) ^ 2 = 1 / 64
    linear_combination hx' + (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) *
      Real.sin_sq_add_cos_sq (lineCoordinate y)

/-- The height on the circle in the direction of `(a, b)`. -/
noncomputable def circleHeight (a b : ℝ) (x : Total 1 1 0) : ℝ :=
  1 / 2 + (a * x.1 0 + b * (x.2.1 0 - 1 / 2))

/-- The circle is a family of submanifolds. -/
theorem isSubmersed_circleSet : CobordismProgram.LongManifold.IsSubmersed 1 circleSet :=
  PBordSimplex.circle.submersion

variable {k : ℤ} {a b : ℝ} {v : Total 1 1 0 → ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ)}

/-- The height has a maximum, where the radius is a positive multiple of `(a, b)`, and a minimum,
where it is a negative multiple. -/
theorem isTypicalPoint_circle_iff :
    IsTypicalPoint k circleSet (circleHeight a b) v x (circleRotation x) ↔
      (b * x.1 0 ≠ a * (x.2.1 0 - 1 / 2) ∧ v x = 0) ∨
      (b * x.1 0 = a * (x.2.1 0 - 1 / 2) ∧ a * x.1 0 + b * (x.2.1 0 - 1 / 2) < 0 ∧ 0 ≤ k ∧
        v x = 0) ∨
      (b * x.1 0 = a * (x.2.1 0 - 1 / 2) ∧ 0 < a * x.1 0 + b * (x.2.1 0 - 1 / 2) ∧ 1 ≤ k ∧
        ∃ s : ℝ, s ^ 2 * (a * x.1 0 + b * (x.2.1 0 - 1 / 2)) = 2 ∧
          v x = Pi.single 0 (s • circleTangent x)) := by
  have hd (C A B : ℝ) : (deriv fun s => C + (A * Real.cos s + B * Real.sin s)) =
      fun s => 0 + (B * Real.cos s + -A * Real.sin s) := funext fun s =>
    ((((Real.hasDerivAt_cos s).const_mul A).add
      ((Real.hasDerivAt_sin s).const_mul B)).const_add C).deriv.trans (by ring)
  refine (isTypicalPoint_curve_iff (h := fun s => 1 / 2 +
    ((a * x.1 0 + b * (x.2.1 0 - 1 / 2)) * Real.cos s +
      (b * x.1 0 - a * (x.2.1 0 - 1 / 2)) * Real.sin s)) (by fun_prop) (fun y => ?_)
    fderiv_circleRotation).trans ?_
  · simp only [inMember, circleHeight, circleRotation]
    ring
  simp only [hd]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, sub_eq_zero,
    ne_eq, Left.neg_pos_iff, Left.neg_neg_iff, mul_neg, neg_inj]
  refine or_congr_right (or_congr_right (or_iff_left ?_))
  rintro ⟨h1, -, -, -, w, hw, -⟩
  simp [h1] at hw

/-- The height in each direction has a maximum. -/
theorem exists_top (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ∃ x ∈ circleSet, b * x.1 0 = a * (x.2.1 0 - 1 / 2) ∧
      a * x.1 0 + b * (x.2.1 0 - 1 / 2) = √(a ^ 2 + b ^ 2) / 8 := by
  have h1 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : √(a ^ 2 + b ^ 2) ≠ 0 := fun h => hab (by rw [← h1, h, sq, mul_zero])
  refine ⟨(fun _ => a / (8 * √(a ^ 2 + b ^ 2)), fun _ => 1 / 2 + b / (8 * √(a ^ 2 + b ^ 2)),
    ExtSimplex.vertex 0), ?_, ?_, ?_⟩
  · change (a / (8 * √(a ^ 2 + b ^ 2))) ^ 2 +
      (1 / 2 + b / (8 * √(a ^ 2 + b ^ 2)) - 1 / 2) ^ 2 = 1 / 64
    field_simp
    linear_combination -256 * h1
  · ring
  · field_simp
    linear_combination -2 * h1

/-- The value of the height at its maximum and at its minimum. -/
theorem sq_height_eq (hx : x ∈ circleSet) (h : b * x.1 0 = a * (x.2.1 0 - 1 / 2)) :
    (a * x.1 0 + b * (x.2.1 0 - 1 / 2)) ^ 2 = (a ^ 2 + b ^ 2) / 64 := by
  have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
  linear_combination (a ^ 2 + b ^ 2) * hx' - (b * x.1 0 - a * (x.2.1 0 - 1 / 2)) * h

/-- The maximum of the height is unique. -/
theorem eq_top {y : Total 1 1 0} (hx : x ∈ circleSet) (hy : y ∈ circleSet)
    (hx0 : b * x.1 0 = a * (x.2.1 0 - 1 / 2)) (hx1 : 0 < a * x.1 0 + b * (x.2.1 0 - 1 / 2))
    (hy0 : b * y.1 0 = a * (y.2.1 0 - 1 / 2)) (hy1 : 0 < a * y.1 0 + b * (y.2.1 0 - 1 / 2)) :
    x = y := by
  have h1 : a * x.1 0 + b * (x.2.1 0 - 1 / 2) = a * y.1 0 + b * (y.2.1 0 - 1 / 2) :=
    (sq_eq_sq₀ hx1.le hy1.le).1 ((sq_height_eq hx hx0).trans (sq_height_eq hy hy0).symm)
  have hab : a ^ 2 + b ^ 2 ≠ 0 := fun h =>
    (pow_pos hx1 2).ne' ((sq_height_eq hx hx0).trans (by rw [h, zero_div]))
  refine Prod.ext (funext fun i => mul_left_cancel₀ hab ?_)
    (Prod.ext (funext fun i => mul_left_cancel₀ hab ?_) (Subsingleton.elim _ _)) <;>
    rw [Fin.fin_one_eq_zero i]
  · linear_combination a * h1 + b * (hx0 - hy0)
  · linear_combination b * h1 - a * (hx0 - hy0)

/-- The framed functions whose function is a height.  They have one vector, at the maximum `y`. -/
theorem isTypicalFamily_circle_iff {y : Total 1 1 0} (hy : y ∈ circleSet)
    (hy0 : b * y.1 0 = a * (y.2.1 0 - 1 / 2)) (hy1 : 0 < a * y.1 0 + b * (y.2.1 0 - 1 / 2)) :
    IsTypicalFamily 1 k circleSet (circleHeight a b) v ↔ 1 ≤ k ∧
      ∃ s : ℝ, s ^ 2 * (a * y.1 0 + b * (y.2.1 0 - 1 / 2)) = 2 ∧
        ∀ x ∈ circleSet, v x = if x = y then Pi.single 0 (s • circleTangent y) else 0 := by
  constructor
  · intro h
    have h1 {x : Total 1 1 0} (hx : x ∈ circleSet) := isTypicalPoint_circle_iff.1
      (h.isTypicalPoint_of (isParametrization_circleRotation hx))
    obtain ⟨h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, hk, s, hs, h2⟩ := h1 hy
    · exact absurd hy0 h2
    · exact absurd hy1 h2.not_gt
    · refine ⟨hk, s, hs, fun x hx => ?_⟩
      split_ifs with hxy
      · rw [hxy, h2]
      · obtain ⟨-, h3⟩ | ⟨-, -, -, h3⟩ | ⟨h3, h4, -⟩ := h1 hx
        · exact h3
        · exact h3
        · exact absurd (eq_top hx hy h3 h4 hy0 hy1) hxy
  · rintro ⟨hk, s, hs, hv⟩
    refine ⟨isSubmersed_circleSet, fun x _ => ⟨fun e => 1 / 2 + (a * e.1 0 + b * (e.2.1 0 - 1 / 2)),
      by fun_prop, .of_forall fun _ => rfl⟩, fun x hx => ⟨_, isParametrization_circleRotation hx,
        isTypicalPoint_circle_iff.2 ?_⟩, fun i => Set.Subsingleton.continuousOn ?_ _⟩
    · have h1 := hv x hx
      split_ifs at h1 with hxy
      · subst hxy
        exact .inr (.inr ⟨hy0, hy1, hk, s, hs, h1⟩)
      · by_cases h2 : b * x.1 0 = a * (x.2.1 0 - 1 / 2)
        · refine .inr (.inl ⟨h2, lt_of_le_of_ne (not_lt.1 fun h3 => hxy ?_) fun h3 => ?_, ?_, h1⟩)
          · exact eq_top hx hy h2 h3 hy0 hy1
          · refine (pow_pos hy1 2).ne' ((sq_height_eq hy hy0).trans ?_)
            rw [← sq_height_eq hx h2, h3, sq, mul_zero]
          · omega
        · exact .inl ⟨h2, h1⟩
    · intro x hx x' hx'
      have h1 {x : Total 1 1 0} (hx : x ∈ circleSet ∧ v x i ≠ 0) : x = y := by
        by_contra h
        rw [hv x hx.1, if_neg h] at hx
        exact hx.2 rfl
      rw [h1 hx, h1 hx']

/-- The height in each direction has frames. -/
theorem exists_isTypicalFamily_circle (hk : 1 ≤ k) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ∃ v : Total 1 1 0 → ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ),
      IsTypicalFamily 1 k circleSet (circleHeight a b) v := by
  obtain ⟨y, hy, hy0, hyA⟩ := exists_top hab
  have hA : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨_, (isTypicalFamily_circle_iff hy hy0 (hyA ▸ by positivity)).2
    ⟨hk, 4 / √√(a ^ 2 + b ^ 2), ?_, fun _ _ => rfl⟩⟩
  rw [hyA, div_pow, Real.sq_sqrt hA.le]
  field_simp
  norm_num

end Published2.IndexFiltration
