/-
The quotient of hyperbolic 3-space by a loxodromic transformation.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# The quotient of hyperbolic 3-space by a loxodromic transformation

For complex numbers `L` and `c` with `re L ≠ 0`, the affine map `z ↦ exp L * z + c` of `ℂ` extends
to a loxodromic transformation of hyperbolic 3-space, which multiplies the heights by `exp (re L)`.
The group that it generates acts freely and properly discontinuously, and the quotient is a solid
torus.

## Main definition

* `Hyperbolic.axialModel L c hL`: the complete hyperbolic structure on this quotient.
-/

open Matrix

namespace Hyperbolic

/-- The powers of the transformation multiply the heights by the powers of `exp (re L)`. -/
theorem zpow_moebius_affineMatrix_t (L c : ℂ) (n : ℤ) (p : UpperHalfSpace) :
    ((moebius (affineMatrix L c) ^ n) p).t = Real.exp (n * L.re) * p.t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_one_add, IsometryEquiv.mul_apply]
    refine (affineMatrix_smul_t L c _).trans ?_
    rw [ih, ← mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  | pred n ih =>
    have h : (moebius (affineMatrix L c)) ((moebius (affineMatrix L c) ^ (-(n : ℤ) - 1)) p) =
        (moebius (affineMatrix L c) ^ (-(n : ℤ))) p := by
      rw [← IsometryEquiv.mul_apply, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -n by ring]
    have h1 := (affineMatrix_smul_t L c
      ((moebius (affineMatrix L c) ^ (-(n : ℤ) - 1)) p)).symm.trans
        ((congrArg UpperHalfSpace.t h).trans ih)
    apply mul_left_cancel₀ (Real.exp_pos L.re).ne'
    rw [h1, ← mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf

/-- The complete hyperbolic structure on the quotient of hyperbolic 3-space by the group generated
by the extension of `z ↦ exp L * z + c`, for `re L ≠ 0`. -/
noncomputable def axialModel (L c : ℂ) (hL : L.re ≠ 0) :
    CompleteStructure (MulAction.orbitRel.Quotient
      (Subgroup.zpowers (moebius (affineMatrix L c))) UpperHalfSpace) where
  Γ := Subgroup.zpowers (moebius (affineMatrix L c))
  free := by
    rintro _ ⟨n, rfl⟩ p hp
    have h1 : ((moebius (affineMatrix L c) ^ n) p).t = p.t := congrArg UpperHalfSpace.t hp
    rw [zpow_moebius_affineMatrix_t, mul_eq_right₀ p.t_pos.ne', Real.exp_eq_one_iff,
      mul_eq_zero, or_iff_left hL, Int.cast_eq_zero] at h1
    rw [h1]
    exact zpow_zero _
  properlyDiscontinuous := by
    intro q r
    refine ((Set.finite_Icc (-⌈2 * r / |L.re|⌉) ⌈2 * r / |L.re|⌉).image
      fun n : ℤ => moebius (affineMatrix L c) ^ n).subset ?_
    rintro _ ⟨⟨n, rfl⟩, _, ⟨p, hp, rfl⟩, hp'⟩
    refine ⟨n, ?_, rfl⟩
    have h1 := UpperHalfSpace.abs_log_t_sub_log_t_le ((moebius (affineMatrix L c) ^ n) p) p
    rw [zpow_moebius_affineMatrix_t, Real.log_mul (Real.exp_pos _).ne' p.t_pos.ne', Real.log_exp,
      add_sub_cancel_right, abs_mul] at h1
    have h2 : dist ((moebius (affineMatrix L c) ^ n) p) p ≤ 2 * r := by
      have h3 := dist_triangle_right ((moebius (affineMatrix L c) ^ n) p) p q
      have h4 : dist ((moebius (affineMatrix L c) ^ n) p) q ≤ r := hp'
      have h5 : dist p q ≤ r := hp
      linarith
    have h6 : |(n : ℝ)| ≤ ⌈2 * r / |L.re|⌉ :=
      ((le_div_iff₀ (abs_pos.2 hL)).2 (h1.trans h2)).trans (Int.le_ceil _)
    exact_mod_cast abs_le.1 h6
  homeomorph := Homeomorph.refl _

end Hyperbolic
