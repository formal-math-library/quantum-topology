/-
Turning the discs about the zero fibre.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Exit
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Saddle

/-!
# Turning the discs about the zero fibre

Near the zero fibre a Lefschetz function is the coordinate of discs.  Multiplication of the
coordinate by a number of modulus at most one commutes with the Lefschetz flow there.

## Main definitions

* `FurtherProofs.ContactClass.LefschetzFlow.turn f l x`: the point `x` turned by `l`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter

noncomputable section

namespace FurtherProofs.ContactClass

namespace LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} (f : LefschetzFlow ρ c F C)

/-- The point of the disc through `x` with the coordinate of `x` times `l`. -/
def turn (l : ℂ) (x : V) : V := f.tube (f.tube.centre x, l * F x)

variable {f} {x : V} {l m : ℂ} {t : ℝ}

/-- The coordinate of a turned point stays within the tube. -/
theorem norm_mul_lt (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) :
    ‖l * F x‖ < f.tube.radius := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans_lt
    (f.tube.norm_lt x (f.mem_domain x hx hF))

/-- The coordinate of a turned point. -/
theorem apply_turn (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) :
    F (f.turn l x) = l * F x :=
  have h := f.mem_domain x hx hF
  f.tube.apply_toFun _ (f.tube.centre_mem x h) (f.tube.apply_centre x h) _ (norm_mul_lt hx hF hl)

/-- A turned point lies on the same disc. -/
theorem centre_turn (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) :
    f.tube.centre (f.turn l x) = f.tube.centre x :=
  have h := f.mem_domain x hx hF
  f.tube.centre_toFun _ (f.tube.centre_mem x h) (f.tube.apply_centre x h) _ (norm_mul_lt hx hF hl)

/-- A turned point lies in the domain. -/
theorem level_turn (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) :
    ρ (f.turn l x) ≤ c := by
  have h := f.mem_domain x hx hF
  have hz := f.tube.centre_mem x h
  have hz0 := f.tube.apply_centre x h
  rcases le_or_gt (ρ (f.tube.centre x)) (c - f.tube.depth) with h1 | h1
  · exact (f.tube.level_toFun_lt _ hz hz0 h1 _ (norm_mul_lt hx hF hl)).le
  · have h2 := f.tube.level_toFun _ hz hz0 h1 _ (f.tube.norm_lt x h)
    rw [f.tube.toFun_centre x h] at h2
    rw [turn, f.tube.level_toFun _ hz hz0 h1 _ (norm_mul_lt hx hF hl)]
    have h3 : ‖l * F x‖ ^ 2 ≤ ‖F x‖ ^ 2 := by
      gcongr
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hl
    linarith

/-- A turned point stays near the zero fibre. -/
theorem norm_turn_lt (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) :
    ‖F (f.turn l x)‖ < f.depth := by
  rw [apply_turn hx hF hl, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans_lt hF

/-- Turning by `1`. -/
theorem turn_one (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) : f.turn 1 x = x := by
  rw [turn, one_mul, f.tube.toFun_centre x (f.mem_domain x hx hF)]

/-- Turning twice. -/
theorem turn_turn (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) (m : ℂ) :
    f.turn m (f.turn l x) = f.turn (m * l) x := by
  rw [turn, centre_turn hx hF hl, apply_turn hx hF hl, turn, mul_assoc]

/-- Near the zero fibre the flow is a turn. -/
theorem apply_eq_turn (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (ht : t ≤ 0) :
    f t x = f.turn (Real.exp t) x :=
  f.apply_eq_tube x hx hF t ht

/-- The flow commutes with the turns. -/
theorem apply_turn_eq (hx : ρ x ≤ c) (hF : ‖F x‖ < f.depth) (hl : ‖l‖ ≤ 1) (ht : t ≤ 0) :
    f t (f.turn l x) = f.turn l (f t x) := by
  have h1 : ‖(Real.exp t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg t)]
    exact Real.exp_le_one_iff.2 ht
  rw [apply_eq_turn (level_turn hx hF hl) (norm_turn_lt hx hF hl) ht, apply_eq_turn hx hF ht,
    turn_turn hx hF hl, turn_turn hx hF h1, mul_comm]

end LefschetzFlow

end FurtherProofs.ContactClass
