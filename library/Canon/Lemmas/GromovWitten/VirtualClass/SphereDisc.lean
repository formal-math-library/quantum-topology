/-
Discs of the sphere and their preimages under power maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarMap

/-!
# Discs of the sphere

Lemmas on the discs `sphereDisc R` and `rootDisc m R`, over which polar maps are glued.

## Main results

* `GromovWitten.mem_sphereDisc_or`: every point lies in one of the two discs if `1 < R`.
* `GromovWitten.PolarMap.IsRoots.pos`: the orders of the poles are positive.
-/

open Function Set OnePoint Metric
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {R : ℝ} {m : ℕ} {u ζ : ℂ}

@[simp]
theorem coe_mem_sphereDisc {z : ℂ} : (z : OnePoint ℂ) ∈ sphereDisc R ↔ ‖z‖ < R := by
  rw [sphereDisc, OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff]

@[simp]
theorem infty_notMem_sphereDisc : (∞ : OnePoint ℂ) ∉ sphereDisc R := fun ⟨_, _, h⟩ =>
  OnePoint.coe_ne_infty _ h

theorem isOpen_sphereDisc (R : ℝ) : IsOpen (sphereDisc R) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

/-- The two discs `|z| < R` and `|1 / z| < R` cover the sphere. -/
theorem mem_sphereDisc_or (hR : 1 < R) (q : OnePoint ℂ) :
    q ∈ sphereDisc R ∨ sphereInv q ∈ sphereDisc R := by
  induction q using OnePoint.rec with
  | infty => exact Or.inr (by simpa using one_pos.trans hR)
  | coe z =>
    rw [coe_mem_sphereDisc, or_iff_not_imp_left, not_lt]
    intro hz
    have hz1 : 1 < ‖z‖ := hR.trans_le hz
    rw [sphereInv_coe_of_ne (norm_pos_iff.1 (one_pos.trans hz1)), coe_mem_sphereDisc, norm_inv]
    exact (inv_lt_one_of_one_lt₀ hz1).trans hR

theorem mem_rootDisc : u ∈ rootDisc m R ↔ ‖u‖ ^ m < R :=
  Iff.rfl

theorem isOpen_rootDisc (m : ℕ) (R : ℝ) : IsOpen (rootDisc m R) :=
  isOpen_lt (by fun_prop) continuous_const

@[simp]
theorem coe_pow_mem_sphereDisc : ((u ^ m : ℂ) : OnePoint ℂ) ∈ sphereDisc R ↔ u ∈ rootDisc m R := by
  rw [coe_mem_sphereDisc, norm_pow, mem_rootDisc]

theorem zero_mem_rootDisc (hR : 1 < R) : (0 : ℂ) ∈ rootDisc m R := by
  rw [mem_rootDisc, norm_zero]
  exact (pow_le_one₀ le_rfl zero_le_one).trans_lt hR

/-- A root of unity turns the disc. -/
theorem mul_mem_rootDisc (hζ : ζ ^ m = 1) : ζ * u ∈ rootDisc m R ↔ u ∈ rootDisc m R := by
  rw [mem_rootDisc, mem_rootDisc, ← norm_pow, mul_pow, hζ, one_mul, norm_pow]

/-- The point `u ^ (-m)` lies in the disc `|z| < R` if and only if the inverse of `u` does in the
disc of the roots. -/
theorem sphereInv_coe_pow_mem (hm : m ≠ 0) :
    sphereInv ((u ^ m : ℂ) : OnePoint ℂ) ∈ sphereDisc R ↔ u ≠ 0 ∧ u⁻¹ ∈ rootDisc m R := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hm]
  · rw [sphereInv_coe_of_ne (pow_ne_zero m hu), ← inv_pow, coe_pow_mem_sphereDisc]
    simp [hu]

variable {n : ℕ} {μ : Fin n → ℕ} {P : PolarMap μ} {D : Fin n → ℂ → P.curve.carrier}

/-- The orders of the poles are positive. -/
theorem PolarMap.IsRoots.pos (hD : P.IsRoots R D) (hR : 1 < R) (i : Fin n) : 0 < μ i := by
  have h := hD.toFun_apply i 0 (zero_mem_rootDisc hR)
  rw [hD.apply_zero, (P.toFun_eq_infty_iff _).2 (mem_range_self i)] at h
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0, pow_zero, sphereInv_coe_of_ne one_ne_zero] at h
  exact OnePoint.coe_ne_infty _ h.symm

/-- The part of a polar map over a disc is open. -/
theorem PolarMap.isOpen_preimage (P : PolarMap μ) (R : ℝ) :
    IsOpen {x | P.toFun x ∈ sphereDisc R} :=
  (isOpen_sphereDisc R).preimage P.mdifferentiable.continuous

end GromovWitten

end
