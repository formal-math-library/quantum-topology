/-
The distance of the upper half-space and the Möbius transformations.
-/
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLength

/-!
# The distance of hyperbolic space

The distance of two points of the upper half-space for its Riemannian metric, the least length of a
curve that joins them, is given by `cosh d = 1 + ‖p - q‖² / (2 pₙ qₙ)`.  In dimension three the
Möbius transformations of `SL(2, ℂ)` preserve it.

## Main results

* `UpperHalfSpace.isLeast_length`: the distance, in every dimension.
* `UpperHalfSpace.norm_sub_sq_smul`: the Möbius transformations are isometries.
-/

open Set
open scoped MatrixGroups

noncomputable section

namespace UpperHalfSpace

/-- **The distance of the upper half-space**: among the `C¹` curves from `p` to `q` there is a
shortest one for `UpperHalfSpace.riemannianMetric`, and its length is the number `d ≥ 0` with
`cosh d = 1 + ‖p - q‖² / (2 pₙ qₙ)`. -/
theorem isLeast_length {n : ℕ} (p q : UpperHalfSpace n) :
    IsLeast {L : ℝ | ∃ γ : ℝ → UpperHalfSpace n, γ 0 = p ∧ γ 1 = q ∧
        ContDiffOn ℝ 1 (fun t => (γ t).coe) (Icc 0 1) ∧
        L = ∫ t in (0 : ℝ)..1, √(riemannianMetric (γ t) (deriv (fun t => (γ t).coe) t)
          (deriv (fun t => (γ t).coe) t))}
      (Real.arcosh (1 + ‖p.coe - q.coe‖ ^ 2 /
        (2 * p.coe (Fin.last n) * q.coe (Fin.last n)))) := by
  let x : Hyperbolic.HalfSpaceModel n := ⟨p.coe, p.last_pos⟩
  let y : Hyperbolic.HalfSpaceModel n := ⟨q.coe, q.last_pos⟩
  have h := Hyperbolic.HalfSpaceModel.isLeast_length x y
  rw [← Real.arcosh_cosh (dist_nonneg (x := x) (y := y)), x.cosh_dist] at h
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, h0, h1, hγ, hL⟩ := h.1
    exact ⟨fun t => ⟨(γ t).1, (γ t).2⟩, UpperHalfSpace.ext (congrArg Subtype.val h0),
      UpperHalfSpace.ext (congrArg Subtype.val h1), hγ, hL⟩
  · rintro _ ⟨γ, rfl, rfl, hγ, rfl⟩
    exact h.2 ⟨fun t => ⟨(γ t).coe, (γ t).last_pos⟩, rfl, rfl, hγ, rfl⟩

/-- The third and fourth components of a Möbius transformation of a point of `H³`: the height is
divided by `‖c p + d‖²`, and there is no `k` component. -/
theorem moebiusQuaternion_imJ_imK (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g.moebiusQuaternion p.toQuaternion).imJ = (Quaternion.normSq
        ((g 1 0 : Quaternion ℝ) * p.toQuaternion + (g 1 1 : Quaternion ℝ)))⁻¹ * p.coe 2 ∧
      (g.moebiusQuaternion p.toQuaternion).imK = 0 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hre := congrArg Complex.re hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.sub_im, Complex.mul_im,
    Complex.one_im] at hre him
  rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm]
  generalize (Quaternion.normSq
    ((g 1 0 : Quaternion ℝ) * p.toQuaternion + (g 1 1 : Quaternion ℝ)))⁻¹ = N
  simp only [Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, toQuaternion_re,
    toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  exact ⟨by linear_combination N * p.coe 2 * hre, by linear_combination N * p.coe 2 * him⟩

/-- The difference of two values of the Möbius transformation `x ↦ (a x + b) (c x + d)⁻¹` of a
division ring, for coefficients that commute with one another. -/
theorem mul_moebius_sub_mul {D : Type*} [DivisionRing D] {a b c d P Q : D} (hac : Commute a c)
    (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) (hdet : a * d - b * c = 1)
    (hP : c * P + d ≠ 0) (hQ : c * Q + d ≠ 0) :
    (Q * c + d) * ((a * P + b) * (c * P + d)⁻¹ - (a * Q + b) * (c * Q + d)⁻¹) * (c * P + d) =
      P - Q := by
  have key : ∀ x, (Q * c + d) * (a * x + b) = (Q * a + b) * (c * x + d) + (x - Q) := fun x => by
    have e1 : Q * c * (a * x) = Q * a * (c * x) := by
      rw [mul_assoc, ← mul_assoc c, ← hac.eq, mul_assoc a, ← mul_assoc]
    have e2 : Q * c * b = Q * a * d - Q := by
      rw [mul_assoc, ← hbc.eq, mul_assoc Q a, sub_eq_iff_eq_add'.1 hdet]
      noncomm_ring
    have e3 : d * (a * x) = b * (c * x) + x := by
      rw [← mul_assoc, ← had.eq, sub_eq_iff_eq_add'.1 hdet]
      noncomm_ring
    rw [add_mul, mul_add, mul_add, e1, e2, e3, ← hbd.eq]
    noncomm_ring
  have h1 := key Q
  rw [sub_self, add_zero] at h1
  rw [mul_sub, ← mul_assoc, ← mul_assoc, key, h1, mul_inv_cancel_right₀ hQ, sub_mul,
    inv_mul_cancel_right₀ hP, add_sub_cancel_left]

/-- The Möbius transformations of `SL(2, ℂ)` preserve the distance of hyperbolic 3-space. -/
theorem norm_sub_sq_smul (g : SL(2, ℂ)) (p q : UpperHalfSpace) :
    ‖(g • p).coe - (g • q).coe‖ ^ 2 / (2 * (g • p).coe 2 * (g • q).coe 2) =
      ‖p.coe - q.coe‖ ^ 2 / (2 * p.coe 2 * q.coe 2) := by
  have hP := coe_mul_toQuaternion_add_coe_ne_zero g p
  have hQ := coe_mul_toQuaternion_add_coe_ne_zero g q
  obtain ⟨hpJ, hpK⟩ := moebiusQuaternion_imJ_imK g p
  obtain ⟨hqJ, hqK⟩ := moebiusQuaternion_imJ_imK g q
  have hcomm : ∀ x y : ℂ, Commute (x : Quaternion ℝ) (y : Quaternion ℝ) := fun x y => by
    rw [commute_iff_eq, ← Quaternion.coeComplex_mul, mul_comm, Quaternion.coeComplex_mul]
  have hdet : (g 0 0 : Quaternion ℝ) * (g 1 1 : Quaternion ℝ) -
      (g 0 1 : Quaternion ℝ) * (g 1 0 : Quaternion ℝ) = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, sub_eq_iff_eq_add'] at h
    rw [← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, h, Quaternion.coeComplex_add,
      add_sub_cancel_left, Quaternion.coeComplex_one]
  have key := congrArg Quaternion.normSq (mul_moebius_sub_mul (hcomm _ _) (hcomm _ _) (hcomm _ _)
    (hcomm _ _) hdet hP hQ)
  have hN : ∀ r : UpperHalfSpace, Quaternion.normSq
      (r.toQuaternion * (g 1 0 : Quaternion ℝ) + (g 1 1 : Quaternion ℝ)) =
        Quaternion.normSq ((g 1 0 : Quaternion ℝ) * r.toQuaternion + (g 1 1 : Quaternion ℝ)) :=
    fun r => by
      simp only [Quaternion.normSq_def', toQuaternion_re, toQuaternion_imI, toQuaternion_imJ,
        toQuaternion_imK, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
        Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
      ring
  have hnorm : ∀ r s : UpperHalfSpace, ‖r.coe - s.coe‖ ^ 2 =
      Quaternion.normSq (r.toQuaternion - s.toQuaternion) := fun r s => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Quaternion.normSq_def']
    simp
  have hval : ∀ r : UpperHalfSpace, (g.moebiusQuaternion r.toQuaternion).imK = 0 →
      (g • r).toQuaternion = g.moebiusQuaternion r.toQuaternion := fun r hr =>
    QuaternionAlgebra.ext rfl rfl rfl hr.symm
  rw [map_mul, map_mul, hN] at key
  have h2 : ∀ r : UpperHalfSpace, (g • r).coe 2 = (g.moebiusQuaternion r.toQuaternion).imJ :=
    fun _ => rfl
  rw [hnorm, hnorm, hval p hpK, hval q hqK, h2, h2, hpJ, hqJ, ← key]
  have hp := p.height_pos.ne'
  have hq := q.height_pos.ne'
  have hP' := Quaternion.normSq_ne_zero.2 hP
  have hQ' := Quaternion.normSq_ne_zero.2 hQ
  rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Matrix.SpecialLinearGroup.moebiusQuaternion]
  field_simp

end UpperHalfSpace

end
