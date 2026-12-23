import Canon.Lemmas.JonesRep.LieClosure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# A rotation by an irrational angle gives an element of the Lie algebra

Let `g` be an invertible element of a real Banach algebra that satisfies
`(g - 1) * (g * g - (2 * cos θ) • g + 1) = 0`: in a representation, `g` is a rotation by the
angle `θ` in some planes and the identity on a complement. If `θ` is an irrational multiple of
`π` and a closed set `H` contains the powers of `g`, then `H` contains the rotations by all
angles in the same planes, and so `g - g⁻¹`, which generates them, lies in `lieSet H`
(`sub_mem_lieSet_of_cubic`, and `sub_mem_lieSet_of_cubic_complex` for a complex algebra).

The proof writes the rotations as `1 + (cos φ - 1) • E + sin φ • J` with
`E = 1 - (g + g⁻¹ - 2 cos θ) / (2 - 2 cos θ)` and `J = (g - g⁻¹) / (2 sin θ)`, shows that this
is `exp (φ • J)` (`exp_smul_eq_of_mul_self_eq_neg`), and uses that the multiples of `θ` are dense
in the circle (`denseRange_nsmul_angle`).
-/

namespace JonesRep

open NormedSpace Filter Topology

section Real

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- If `J * E = J` and `J * J = -E` in a real Banach algebra, then
`exp (φ • J) = 1 + (cos φ - 1) • E + sin φ • J`: the element `J` generates rotations in the
part of the algebra cut out by `E`. -/
theorem exp_smul_eq_of_mul_self_eq_neg {E J : 𝔸} (hJE : J * E = J) (hJJ : J * J = -E) (φ : ℝ) :
    exp (φ • J) = 1 + (Real.cos φ - 1) • E + Real.sin φ • J := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hR : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + (Real.cos t - 1) • E + Real.sin t • J)
      ((-Real.sin t) • E + Real.cos t • J) t := by
    intro t
    have h1 := ((Real.hasDerivAt_cos t).sub_const 1).smul_const E
    have h2 := (Real.hasDerivAt_sin t).smul_const J
    exact (h1.const_add 1).add h2
  have hF : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => exp (t • (-J)) * (1 + (Real.cos t - 1) • E + Real.sin t • J)) 0 t := by
    intro t
    have h := (hasDerivAt_exp_smul_const (-J) t).mul (hR t)
    have e : exp (t • -J) * -J * (1 + (Real.cos t - 1) • E + Real.sin t • J) +
        exp (t • -J) * ((-Real.sin t) • E + Real.cos t • J) = 0 := by
      have e' : -J * (1 + (Real.cos t - 1) • E + Real.sin t • J) +
          ((-Real.sin t) • E + Real.cos t • J) = 0 := by
        simp only [mul_add, mul_one, mul_smul_comm, neg_mul, hJE, hJJ]
        module
      rw [mul_assoc, ← mul_add, e', mul_zero]
    rw [e] at h
    exact h
  have hconst : ∀ t : ℝ,
      exp (t • (-J)) * (1 + (Real.cos t - 1) • E + Real.sin t • J) = 1 := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
      (fun t => (hF t).deriv) t 0
    simpa using h
  calc exp (φ • J)
      = exp (φ • J) * (exp (φ • (-J)) * (1 + (Real.cos φ - 1) • E + Real.sin φ • J)) := by
        rw [hconst, mul_one]
    _ = 1 + (Real.cos φ - 1) • E + Real.sin φ • J := by
        have hcomm : Commute (φ • J) (φ • (-J)) := by
          rw [smul_neg]
          exact (Commute.refl _).neg_right
        rw [← mul_assoc, ← exp_add_of_commute hcomm, smul_neg, add_neg_cancel, exp_zero,
          one_mul]

/-- The multiples `k • θ`, `k : ℕ`, of an angle `θ` that is an irrational multiple of `π` are
dense in the circle. -/
theorem denseRange_nsmul_angle {θ : ℝ} (hθ : Irrational (θ / Real.pi)) :
    DenseRange (fun k : ℕ => k • (θ : Real.Angle)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h : Irrational (θ / (2 * Real.pi)) := by
    have h2 := hθ.div_natCast (m := 2) (by norm_num)
    rwa [div_div, mul_comm] at h2
  have h' : DenseRange (fun k : ℕ => k • (θ : AddCircle (2 * Real.pi))) :=
    denseRange_zsmul_iff_nsmul.1 (AddCircle.denseRange_zsmul_coe_iff.2 h)
  exact h'

/-- The seed of the density argument. Let `g` be invertible with inverse `g'` in a real Banach
algebra, with `(g - 1) * (g * g - (2 * cos θ) • g + 1) = 0` for an angle `θ` that is an
irrational multiple of `π`: `g` is a rotation by `θ` in a plane and the identity elsewhere. If a
closed set `H` contains all powers of `g`, then `g - g'` lies in `lieSet H`. -/
theorem sub_mem_lieSet_of_cubic {H : Set 𝔸} (hcl : IsClosed H) {g g' : 𝔸} (h1 : g * g' = 1)
    (h2 : g' * g = 1) (hH : ∀ k : ℕ, g ^ k ∈ H) {θ : ℝ}
    (hg : (g - 1) * (g * g - (2 * Real.cos θ) • g + 1) = 0)
    (hθ : Irrational (θ / Real.pi)) : g - g' ∈ lieSet H := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hs0 : Real.sin θ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
    refine hθ ⟨n, ?_⟩
    rw [← hn]
    field_simp
    simp
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc1 : 2 - 2 * Real.cos θ ≠ 0 := by
    intro h0
    apply hs0
    have : Real.cos θ = 1 := by linarith
    rw [this] at hsc
    nlinarith
  set c : ℝ := Real.cos θ with hc
  have hc1' : 1 - c ≠ 0 := fun h0 => hc1 (by linarith)
  -- the element `S = g + g' - 2 c` is fixed by `g` and by `g'`
  have hS : (g * g - (2 * c) • g + 1) * g' = g + g' - (2 * c) • 1 := by
    rw [add_mul, sub_mul, mul_assoc, h1, smul_mul_assoc, h1, one_mul, mul_one]
    abel
  have hgS : g * (g + g' - (2 * c) • 1) = g + g' - (2 * c) • 1 := by
    have h : (g - 1) * (g + g' - (2 * c) • 1) = 0 := by
      rw [← hS, ← mul_assoc, hg, zero_mul]
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h
  have hg'S : g' * (g + g' - (2 * c) • 1) = g + g' - (2 * c) • 1 := by
    conv_lhs => rw [← hgS, ← mul_assoc, h2, one_mul]
  have hgg : g * g = g + g' - (2 * c) • 1 - 1 + (2 * c) • g := by
    have h := hgS
    rw [mul_sub, mul_add, h1, mul_smul_comm, mul_one] at h
    rw [← h]
    abel
  have hg'g' : g' * g' = g + g' - (2 * c) • 1 - 1 + (2 * c) • g' := by
    have h := hg'S
    rw [mul_sub, mul_add, h2, mul_smul_comm, mul_one] at h
    rw [← h]
    abel
  -- the projection `E` and the rotation generator `J`
  set E : 𝔸 := 1 - (2 - 2 * c)⁻¹ • (g + g' - (2 * c) • 1) with hE
  set J : 𝔸 := (2 * Real.sin θ)⁻¹ • (g - g') with hJ
  have hJE : J * E = J := by
    have h : (g - g') * (g + g' - (2 * c) • 1) = 0 := by
      rw [sub_mul, hgS, hg'S, sub_self]
    rw [hE, mul_sub, mul_one, mul_smul_comm, hJ, smul_mul_assoc, h, smul_zero, smul_zero,
      sub_zero]
  have hJJ : J * J = -E := by
    have h : (g - g') * (g - g') =
        (2 + 2 * c) • (g + g' - (2 * c) • 1) - (4 * Real.sin θ ^ 2) • 1 := by
      have e : 4 * Real.sin θ ^ 2 = 4 - 4 * c ^ 2 := by linarith
      rw [e, sub_mul, mul_sub, mul_sub, h1, h2, hgg, hg'g']
      module
    rw [hJ, smul_mul_smul_comm, h, hE]
    match_scalars <;> field_simp <;>
      first | linear_combination (-1 : ℝ) * hsc | linear_combination (4 * c) * hsc
  have hgEJ : g = 1 + (c - 1) • E + Real.sin θ • J := by
    rw [hE, hJ]
    match_scalars <;> field_simp <;> ring
  have hX : g - g' = (2 * Real.sin θ) • J := by
    rw [hJ, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hs0), one_smul]
  -- `g` is the rotation by `θ`, and the rotations by all angles lie in `H`
  have hexp := exp_smul_eq_of_mul_self_eq_neg hJE hJJ
  have hgexp : exp (θ • J) = g := by
    rw [hexp θ]
    exact hgEJ.symm
  have hP : ∀ x : Real.Angle, 1 + (x.cos - 1) • E + x.sin • J ∈ H := by
    have hclosed : IsClosed {x : Real.Angle | 1 + (x.cos - 1) • E + x.sin • J ∈ H} := by
      refine hcl.preimage ?_
      have hcos := Real.Angle.continuous_cos
      have hsin := Real.Angle.continuous_sin
      fun_prop
    have hmem : ∀ k : ℕ,
        k • (θ : Real.Angle) ∈ {x : Real.Angle | 1 + (x.cos - 1) • E + x.sin • J ∈ H} := by
      intro k
      have e : k • (θ : Real.Angle) = ((k * θ : ℝ) : Real.Angle) := by
        rw [← Real.Angle.coe_nsmul, nsmul_eq_mul]
      show 1 + ((k • (θ : Real.Angle)).cos - 1) • E + (k • (θ : Real.Angle)).sin • J ∈ H
      rw [e, Real.Angle.cos_coe, Real.Angle.sin_coe, ← hexp, mul_smul,
        Nat.cast_smul_eq_nsmul, exp_nsmul, hgexp]
      exact hH k
    intro x
    exact hclosed.closure_subset_iff.2 (Set.range_subset_iff.2 hmem)
      (denseRange_nsmul_angle hθ x)
  intro t
  rw [hX, smul_smul, hexp]
  have h := hP ((t * (2 * Real.sin θ) : ℝ) : Real.Angle)
  rwa [Real.Angle.cos_coe, Real.Angle.sin_coe] at h

end Real

/-- The seed of the density argument in a complex Banach algebra: if `g` is invertible with
inverse `g'`, `(g - 1) * (g * g - (2 * cos θ) • g + 1) = 0` for an angle `θ` that is an
irrational multiple of `π`, and a closed set `H` contains all powers of `g`, then `g - g'` lies
in `lieSet H`. -/
theorem sub_mem_lieSet_of_cubic_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {H : Set 𝔸} (hcl : IsClosed H) {g g' : 𝔸} (h1 : g * g' = 1)
    (h2 : g' * g = 1) (hH : ∀ k : ℕ, g ^ k ∈ H) {θ : ℝ}
    (hg : (g - 1) * (g * g - (2 * Real.cos θ : ℂ) • g + 1) = 0)
    (hθ : Irrational (θ / Real.pi)) : g - g' ∈ lieSet H := by
  refine sub_mem_lieSet_of_cubic hcl h1 h2 hH ?_ hθ
  have e : (2 * Real.cos θ) • g = (2 * Real.cos θ : ℂ) • g := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [e]
  exact hg

end JonesRep
