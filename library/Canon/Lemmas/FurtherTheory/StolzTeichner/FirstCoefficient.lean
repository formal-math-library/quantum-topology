import Canon.FurtherTheory.StolzTeichner.ProjectiveSpace

/-!
# The constant coefficient of a line of polynomials

A point of `ℂPᵐ` is a line of polynomials of degree at most `m`. Whether the constant coefficient
vanishes does not change in a larger projective space, and a product has constant coefficient zero
exactly when a factor does.
-/

namespace FurtherTheory

open Polynomial

namespace ProjectiveSpace

theorem rep_zero_eq_zero_iff {m : ℕ} {v : Fin (m + 1) → ℂ} (hv : v ≠ 0) :
    (Projectivization.mk ℂ v hv).rep 0 = 0 ↔ v 0 = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  exact Units.mul_right_eq_zero a

/-- The constant coefficient of a line of polynomials vanishes exactly when that of its image in a
larger projective space does. -/
theorem inclusion_rep_zero_iff {m : ℕ} (x : ProjectiveSpace m) :
    (inclusion m x).rep 0 = 0 ↔ x.rep 0 = 0 := by
  conv_lhs => rw [← x.mk_rep]
  refine (rep_zero_eq_zero_iff _).trans ?_
  show (ofFn (m + 1) x.rep).coeff 0 = 0 ↔ _
  rw [ofFn_coeff_eq_val_of_lt _ m.succ_pos]
  rfl

theorem mul_rep_zero_iff {m n : ℕ} (x : ProjectiveSpace m) (y : ProjectiveSpace n) :
    (mul m n (x, y)).rep 0 = 0 ↔ x.rep 0 = 0 ∨ y.rep 0 = 0 := by
  refine (rep_zero_eq_zero_iff _).trans ?_
  show (ofFn (m + 1) x.rep * ofFn (n + 1) y.rep).coeff 0 = 0 ↔ _
  rw [mul_coeff_zero, ofFn_coeff_eq_val_of_lt _ m.succ_pos, ofFn_coeff_eq_val_of_lt _ n.succ_pos]
  exact mul_eq_zero

end ProjectiveSpace

instance : Subsingleton (ProjectiveSpace 0) := by
  refine ⟨fun x y => ?_⟩
  induction x using Projectivization.ind with | _ v hv =>
  induction y using Projectivization.ind with | _ w hw =>
  have h (u : Fin 1 → ℂ) (hu : u ≠ 0) : u 0 ≠ 0 := fun h =>
    hu (funext fun i => (congrArg u (Subsingleton.elim i 0)).trans h)
  refine (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).2 ⟨v 0 / w 0, funext fun i => ?_⟩
  rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, Pi.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ (h w hw)]

end FurtherTheory
