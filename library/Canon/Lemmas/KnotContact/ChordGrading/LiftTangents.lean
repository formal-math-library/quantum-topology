/-
The tangent planes of the unit conormal lift of a knot.
-/
import Canon.Lemmas.Checks.KnotContact.LagrangianProjection
import Canon.Lemmas.KnotContact.TorusCoordinates

/-!
# The tangent planes of the unit conormal lift

At a point of the unit conormal lift of a knot the tangent plane is spanned by the lift of the unit
tangent of the knot, which turns the covector by the curvature of the knot in its direction, and by
the rotation of the covector about the tangent line.

## Main results

* `KnotContact.mem_tangentConeAt_iff`: the tangent vectors.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {x : Phase}

/-- The unit tangent of the knot at a point of the lift. -/
def liftTangent (K : SpaceKnot) (x : Phase) : Space :=
  unitTangent K (parameter K x.1)

/-- The curvature of the knot at a point of the lift in the direction of the covector. -/
def liftCurvature (K : SpaceKnot) (x : Phase) : ℝ :=
  ⟪x.2, deriv (deriv (K 0)) (parameter K x.1)⟫ / ‖deriv (K 0) (parameter K x.1)‖ ^ 2

/-- The covector of a point of the lift is a unit vector normal to the knot there. -/
theorem covector_of_mem (hx : x ∈ unitConormal K) : K 0 (parameter K x.1) = x.1 ∧ ‖x.2‖ = 1 ∧
    ⟪x.2, deriv (K 0) (parameter K x.1)⟫ = 0 := by
  obtain ⟨s, hs, hn, ho⟩ := hx
  rw [← hs]
  exact ⟨Function.invFun_eq ⟨s, rfl⟩, hn, by rw [(deriv_parameter K s).1, ho]⟩

/-- The unit tangent and the covector at a point of the lift are orthogonal unit vectors. -/
theorem isUnitPair_liftTangent (hx : x ∈ unitConormal K) : IsUnitPair (liftTangent K x) x.2 := by
  obtain ⟨-, hu, hs⟩ := covector_of_mem hx
  refine ⟨?_, hu, ?_⟩
  · rw [liftTangent, unitTangent, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 _))]
  · simp [liftTangent, unitTangent, real_inner_smul_right, hs]

/-- **The tangent vectors of the unit conormal lift.** -/
theorem mem_tangentConeAt_iff (hx : x ∈ unitConormal K) {v : Phase} :
    v ∈ tangentConeAt ℝ (unitConormal K) x ↔ ∃ b d : ℝ, v = (b • liftTangent K x,
      -(b * liftCurvature K x) • liftTangent K x + d • cross (liftTangent K x) x.2) := by
  have hp := isUnitPair_liftTangent hx
  obtain ⟨hKx, hu, hs⟩ := covector_of_mem hx
  set s := parameter K x.1 with hs'
  have hn : ‖deriv (K 0) s‖ ≠ 0 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)
  have hK : deriv (K 0) s = ‖deriv (K 0) s‖ • liftTangent K x := (smul_inv_smul₀ hn _).symm
  obtain ⟨hTT, huu, hTu⟩ := hp.inner_self
  set T := liftTangent K x
  set κ := liftCurvature K x with hκ
  have hcu : ⟪cross T x.2, x.2⟫ = 0 := (real_inner_comm _ _).trans (inner_self_cross T x.2).2
  have hcT : ⟪cross T x.2, T⟫ = 0 := (real_inner_comm _ _).trans (inner_self_cross T x.2).1
  have hx' : x = (K 0 s, x.2) := Prod.ext hKx.symm rfl
  rw [show tangentConeAt ℝ (unitConormal K) x = tangentConeAt ℝ (unitConormal K) (K 0 s, x.2) from
    congrArg _ hx', Checks.LagrangianProjection.mem_tangentConeAt_unitConormal hu hs]
  have hκn (a : ℝ) : a * ‖deriv (K 0) s‖ * κ * ‖deriv (K 0) s‖ =
      a * ⟪x.2, deriv (deriv (K 0)) s⟫ := by
    rw [hκ, liftCurvature, ← hs']
    field_simp
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    have h4 : ⟪v.2 + (a * ‖deriv (K 0) s‖ * κ) • T, T⟫ = 0 := by
      have h5 : ‖deriv (K 0) s‖ * ⟪v.2 + (a * ‖deriv (K 0) s‖ * κ) • T, T⟫ = 0 := by
        rw [hK, real_inner_smul_right] at h3
        rw [inner_add_left, real_inner_smul_left, hTT]
        linarith [hκn a]
      exact (mul_eq_zero.1 h5).resolve_left hn
    have h5 := eq_smul_add_smul_of_inner_eq_zero hp h4
    have h6 : ⟪v.2 + (a * ‖deriv (K 0) s‖ * κ) • T, x.2⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left, hTu, real_inner_comm, h2]
      simp
    rw [h6, zero_smul, zero_add] at h5
    refine ⟨a * ‖deriv (K 0) s‖, ⟪v.2 + (a * ‖deriv (K 0) s‖ * κ) • T, cross T x.2⟫,
      Prod.ext ?_ ?_⟩
    · simp only [h1, mul_smul, ← hK]
    · simp only [← h5]
      module
  · rintro ⟨b, d, rfl⟩
    refine ⟨b / ‖deriv (K 0) s‖, ?_, ?_, ?_⟩
    · nth_rw 2 [hK]
      rw [smul_smul, div_mul_cancel₀ _ hn]
    · rw [real_inner_comm]
      simp [inner_add_left, real_inner_smul_left, hTu, hcu]
    · have h5 := hκn (b / ‖deriv (K 0) s‖)
      rw [div_mul_cancel₀ _ hn] at h5
      nth_rw 1 [hK]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hTT, hcT]
      linarith

end KnotContact

end
