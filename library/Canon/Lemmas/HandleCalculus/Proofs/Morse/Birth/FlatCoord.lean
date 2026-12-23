/-
Coordinates in which the regular model of a birth is linear, in any dimension.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Model

/-!
# Coordinates in which the regular function is linear, in dimension `n + 1`

As `u ↦ u ^ 3 / 3 + u` is a diffeomorphism of the line, the regular function of the birth model
together with the coordinates other than the first form coordinates of space.

## Main definitions

* `HandleCalculus.BirthModel.flatCoord`: this homeomorphism, smooth both ways.
-/

noncomputable section

open scoped ContDiff
open Canon.BirthModel (cubicRoot cubicRoot_spec cubicRoot_eq contDiff_cubicRoot strictMono_cubic)

namespace HandleCalculus.BirthModel

variable {n : ℕ}

/-- The coordinates `(flat, v)`. -/
def flatCoord (s : Fin n → ℝ) : Space n ≃ₜ Space n where
  toFun p := WithLp.toLp 2 (Fin.cons (flat s p) fun i => p i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons (cubicRoot (p 0 - transForm s p)) fun i => p i.succ)
  left_inv p := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [flat, transForm, cubicRoot_eq]
    · simp
  right_inv p := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [flat, transForm, cubicRoot_spec]
    · simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 fun _ => ℝ).comp (continuous_pi fun i => ?_)
    have := (contDiff_flat s).continuous
    refine Fin.cases ?_ (fun i => ?_) i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 fun _ => ℝ).comp (continuous_pi fun i => ?_)
    have := contDiff_cubicRoot.continuous
    have := (contDiff_transForm s).continuous
    refine Fin.cases ?_ (fun i => ?_) i <;> simp <;> fun_prop

variable {s : Fin n → ℝ}

@[simp]
theorem flatCoord_apply_zero (p : Space n) : flatCoord s p 0 = flat s p := by
  simp [flatCoord]

@[simp]
theorem flatCoord_apply_succ (p : Space n) (i : Fin n) : flatCoord s p i.succ = p i.succ := by
  simp [flatCoord]

@[simp]
theorem flatCoord_symm_apply_zero (p : Space n) :
    (flatCoord s).symm p 0 = cubicRoot (p 0 - transForm s p) := by
  simp [flatCoord]

@[simp]
theorem flatCoord_symm_apply_succ (p : Space n) (i : Fin n) :
    (flatCoord s).symm p i.succ = p i.succ := by
  simp [flatCoord]

theorem transSq_flatCoord (p : Space n) : transSq (flatCoord s p) = transSq p := by
  simp [transSq]

theorem contDiff_flatCoord (s : Fin n → ℝ) : ContDiff ℝ ∞ (flatCoord s) := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_flat s
  refine Fin.cases ?_ (fun i => ?_) i <;> simp <;> fun_prop

theorem contDiff_flatCoord_symm (s : Fin n → ℝ) : ContDiff ℝ ∞ (flatCoord s).symm := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_cubicRoot
  have := contDiff_transForm s
  refine Fin.cases ?_ (fun i => ?_) i <;> simp <;> fun_prop

@[simp]
theorem flatCoord_zero (s : Fin n → ℝ) : flatCoord s 0 = 0 := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [flat, transForm]

end HandleCalculus.BirthModel
