/-
A smooth cut inside a hollow ball.
-/
import Canon.Lemmas.Kirby.DottedCircleChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cut inside a hollow ball

Inside the hollow ball of discs of radius `ε` about the centres `c i` a smooth hypersurface
follows the boundary: away from the discs it is the sphere of radius `ρ`, and near the disc `i`,
in the variable `q = |w - c i| ^ 2`, it bends onto the cylinder `q = μ`.  It is the zero level of
`|z| ^ 2 - (ρ ^ 2 - |w| ^ 2) (1 - ∑ i, bump (|w - c i| ^ 2))`, the bump being flat at `ν`, one at
`μ` and more below.  Its defining function is positive everywhere outside the ball of radius `ρ`
and inside the discs, so no restriction of the domain is needed.

## Main definitions

* `HandleCalculus.HollowCut.bump`, `HandleCalculus.HollowCut.cutFun`: the bump and the function;
* `HandleCalculus.HollowCut.IsCutData`: the conditions on `ε`, `μ`, `ν` and `ρ`.

## Main results

* `HandleCalculus.HollowCut.IsCutData.setOf_le_subset`: the sublevel lies in the open hollow ball;
* `HandleCalculus.HollowCut.IsCutData.cutFun_eq`: near one disc only one bump is there.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology
open Kirby (secondCoord)

namespace HandleCalculus.HollowCut

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The bump: `exp (1 / (ν - μ) - 1 / (ν - q))` for `q < ν`, zero from `ν` on. -/
def bump (μ ν q : ℝ) : ℝ := expNegInvGlue (ν - q) / expNegInvGlue (ν - μ)

variable {μ ν q : ℝ}

theorem contDiff_bump : ContDiff ℝ ∞ (bump μ ν) :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _

theorem bump_eq_zero (h : ν ≤ q) : bump μ ν q = 0 := by
  simp [bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]

theorem bump_nonneg : 0 ≤ bump μ ν q :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_self (h : μ < ν) : bump μ ν μ = 1 :=
  div_self (expNegInvGlue.pos_of_pos (sub_pos.2 h)).ne'

theorem bump_eq_exp (hμ : μ < ν) (hq : q < ν) :
    bump μ ν q = Real.exp ((ν - μ)⁻¹ - (ν - q)⁻¹) := by
  rw [bump, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 (sub_pos.2 hq)),
    if_neg (not_le.2 (sub_pos.2 hμ)), ← Real.exp_sub]
  congr 1
  ring

theorem one_lt_bump (hμ : μ < ν) (hq : q < μ) : 1 < bump μ ν q := by
  rw [bump_eq_exp hμ (hq.trans hμ), Real.one_lt_exp_iff, sub_pos]
  exact inv_strictAnti₀ (sub_pos.2 hμ) (by linarith)

theorem bump_le_one (hμ : μ < ν) (hq : μ ≤ q) : bump μ ν q ≤ 1 := by
  rw [bump, div_le_one (expNegInvGlue.pos_of_pos (sub_pos.2 hμ))]
  exact expNegInvGlue.monotone (by linarith)

/-- The bump falls at the rate `bump / (ν - q) ^ 2`. -/
theorem hasDerivAt_bump : HasDerivAt (bump μ ν) (-((ν - q)⁻¹ ^ 2 * bump μ ν q)) q := by
  have h : HasDerivAt expNegInvGlue ((ν - q)⁻¹ ^ 2 * expNegInvGlue (ν - q)) (ν - q) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (ν - q)
  refine ((h.comp q ((hasDerivAt_id q).const_sub ν)).div_const _).congr_deriv ?_
  rw [bump]
  ring

variable {k : ℕ} {c : Fin k → ℂ} {ε ρ : ℝ} {p : E4}

/-- The function with the cut as zero level. -/
def cutFun (c : Fin k → ℂ) (μ ν ρ : ℝ) (p : E4) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 -
    (ρ ^ 2 - ‖secondCoord p‖ ^ 2) * (1 - ∑ i, bump μ ν (‖secondCoord p - c i‖ ^ 2))

theorem contDiff_cutFun : ContDiff ℝ ∞ (cutFun c μ ν ρ) :=
  (((Kirby.DottedCircle.contDiff_coord 0).pow 2).add
    ((Kirby.DottedCircle.contDiff_coord 1).pow 2)).sub
    ((contDiff_const.sub (Kirby.DottedCircle.contDiff_secondCoord.norm_sq ℝ)).mul
      (contDiff_const.sub (ContDiff.sum fun _ _ => contDiff_bump.comp
        ((Kirby.DottedCircle.contDiff_secondCoord.sub contDiff_const).norm_sq ℝ))))

/-- The conditions on the radii of a cut in a hollow ball. -/
structure IsCutData (c : Fin k → ℂ) (ε μ ν ρ : ℝ) : Prop where
  /-- The radius of the discs is positive. -/
  eps_pos : 0 < ε
  /-- The cylinder is outside the disc. -/
  sq_lt : ε ^ 2 < μ
  /-- The bump has room to vanish. -/
  lt : μ < ν
  /-- The sphere lies in the unit ball. -/
  lt_one : ρ < 1
  /-- The radius of the sphere is positive. -/
  pos : 0 < ρ
  /-- The bumps lie inside the sphere. -/
  norm_add_lt : ∀ i, ‖c i‖ + √ν < ρ
  /-- The bumps are disjoint. -/
  separated : ∀ i j, i ≠ j → 2 * √ν < ‖c i - c j‖

namespace IsCutData

variable (h : IsCutData c ε μ ν ρ)
include h

theorem nu_pos : 0 < ν := ((sq_nonneg ε).trans_lt h.sq_lt).trans h.lt

/-- A point with a bump is strictly inside the sphere. -/
theorem norm_secondCoord_lt {i : Fin k} (hi : ‖secondCoord p - c i‖ ^ 2 ≤ ν) :
    ‖secondCoord p‖ < ρ := by
  have h1 : ‖secondCoord p - c i‖ ≤ √ν := Real.le_sqrt_of_sq_le hi
  linarith [h.norm_add_lt i, norm_le_norm_add_norm_sub' (secondCoord p) (c i)]

/-- Next to one disc the bumps of the others vanish. -/
theorem bump_eq_zero_of_ne {i j : Fin k} (hi : ‖secondCoord p - c i‖ ^ 2 ≤ ν) (hj : j ≠ i) :
    bump μ ν (‖secondCoord p - c j‖ ^ 2) = 0 := by
  refine bump_eq_zero ?_
  have h1 : ‖secondCoord p - c i‖ ≤ √ν := Real.le_sqrt_of_sq_le hi
  have h2 := norm_sub_le_norm_sub_add_norm_sub (c j) (secondCoord p) (c i)
  rw [norm_sub_rev (c j) (secondCoord p)] at h2
  have h3 : √ν ≤ ‖secondCoord p - c j‖ := by linarith [h.separated j i hj]
  exact (Real.sqrt_le_left (norm_nonneg _)).1 h3

/-- Next to one disc there is only its bump. -/
theorem cutFun_eq {i : Fin k} (hi : ‖secondCoord p - c i‖ ^ 2 ≤ ν) :
    cutFun c μ ν ρ p = p 0 ^ 2 + p 1 ^ 2 -
      (ρ ^ 2 - ‖secondCoord p‖ ^ 2) * (1 - bump μ ν (‖secondCoord p - c i‖ ^ 2)) := by
  rw [cutFun, Finset.sum_eq_single i (fun j _ hj => h.bump_eq_zero_of_ne hi hj)
    (fun hn => absurd (Finset.mem_univ i) hn)]

omit h in
/-- Away from all discs the function is `|p| ^ 2 - ρ ^ 2`. -/
theorem cutFun_eq_of_forall (hp : ∀ i, ν ≤ ‖secondCoord p - c i‖ ^ 2) :
    cutFun c μ ν ρ p = ‖p‖ ^ 2 - ρ ^ 2 := by
  rw [cutFun, Finset.sum_eq_zero fun i _ => bump_eq_zero (hp i),
    Kirby.DottedCircle.norm_sq_eq]
  ring

/-- Within the cylinders the function is positive. -/
theorem pos_of_lt {i : Fin k} (hi : ‖secondCoord p - c i‖ ^ 2 < μ) :
    0 < cutFun c μ ν ρ p := by
  rw [h.cutFun_eq (hi.le.trans h.lt.le)]
  have h1 := one_lt_bump h.lt hi
  have h2 : 0 < ρ ^ 2 - ‖secondCoord p‖ ^ 2 := by
    nlinarith [h.norm_secondCoord_lt (hi.le.trans h.lt.le), norm_nonneg (secondCoord p), h.pos]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The sublevel lies in the closed ball of radius `ρ` and outside the cylinders. -/
theorem norm_le_of_le (hp : cutFun c μ ν ρ p ≤ 0) :
    ‖p‖ ≤ ρ ∧ ∀ i, μ ≤ ‖secondCoord p - c i‖ ^ 2 := by
  have hμ : ∀ i, μ ≤ ‖secondCoord p - c i‖ ^ 2 := fun i => not_lt.1 fun hlt =>
    (h.pos_of_lt hlt).not_ge hp
  refine ⟨le_of_sq_le_sq ?_ h.pos.le, hμ⟩
  by_cases hi : ∃ i, ‖secondCoord p - c i‖ ^ 2 ≤ ν
  · obtain ⟨i, hi⟩ := hi
    rw [h.cutFun_eq hi] at hp
    have h2 : 0 < ρ ^ 2 - ‖secondCoord p‖ ^ 2 := by
      nlinarith [h.norm_secondCoord_lt hi, norm_nonneg (secondCoord p), h.pos]
    rw [Kirby.DottedCircle.norm_sq_eq]
    nlinarith [bump_le_one h.lt (hμ i), bump_nonneg (μ := μ) (ν := ν)
      (q := ‖secondCoord p - c i‖ ^ 2)]
  · have hi' : ∀ i, ν ≤ ‖secondCoord p - c i‖ ^ 2 := fun i => (not_le.1 fun h' => hi ⟨i, h'⟩).le
    rw [cutFun_eq_of_forall hi'] at hp
    linarith

/-- The sublevel lies in the open hollow ball. -/
theorem setOf_le_subset : {p | cutFun c μ ν ρ p ≤ 0} ⊆
    {p | ‖p‖ < 1 ∧ ∀ i, ε < ‖secondCoord p - c i‖} := fun _ hp =>
  ⟨(h.norm_le_of_le hp).1.trans_lt h.lt_one, fun i =>
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h.sq_lt.trans_le ((h.norm_le_of_le hp).2 i))⟩

/-- The sublevel is compact. -/
theorem isCompact_setOf_le : IsCompact {p | cutFun c μ ν ρ p ≤ 0} :=
  (isCompact_closedBall (0 : E4) ρ).of_isClosed_subset
    (isClosed_le contDiff_cutFun.continuous continuous_const)
    fun _ hp => mem_closedBall_zero_iff.2 (h.norm_le_of_le hp).1

end IsCutData

end HandleCalculus.HollowCut

end
