/-
The Lie superalgebra osp(1|2) in coordinates.
-/
import Canon.Lemmas.LieSuper.Osp12
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The Lie superalgebra `osp(1|2)`

The smallest orthosymplectic Lie superalgebra, for use in examples, in the basis `h`, `e`, `f` of
its even part and `q₁`, `q₂` of its odd part.

## Main definitions

* `Published2.LieSuper.ospOneTwo K`: `osp(1|2)` over the field `K`, on the space `K⁵`.
* `Published2.LieSuper.ospCartan K`: the line spanned by `h`.
* `Published2.LieSuper.ospWeight c`: the linear function on this line with the value `c` at `h`.
-/

namespace Published2.LieSuper

open LieSuperalgebraB.Witness Module

variable (K : Type*) [Field K]

/-- The Lie superalgebra `osp(1|2)` on `K⁵`, with the basis `h`, `e`, `f`, `q₁`, `q₂`. -/
def ospOneTwo : LieSuperalgebraB K (Fin 5 → K) where
  part := ospPart
  isCompl := isCompl_ospPart
  bracket := ospBracket
  bracket_mem := ospBracket_mem
  bracket_skew := ospBracket_skew
  jacobi := ospBracket_jacobi

/-- The line in `osp(1|2)` spanned by `h`. -/
def ospCartan : Submodule K (Fin 5 → K) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The element `h` of the line. -/
def ospH : ospCartan K :=
  ⟨![1, 0, 0, 0, 0], by simp [ospCartan]⟩

variable {K}

theorem ospOneTwo_bracket (v w : Fin 5 → K) : (ospOneTwo K).bracket v w =
    ![v 1 * w 2 - v 2 * w 1 + v 3 * w 4 + v 4 * w 3,
      2 * (v 0 * w 1 - v 1 * w 0) - 2 * v 3 * w 3,
      2 * (v 2 * w 0 - v 0 * w 2) + 2 * v 4 * w 4,
      v 0 * w 3 + v 1 * w 4 - v 3 * w 0 - v 4 * w 1,
      v 2 * w 3 - v 0 * w 4 + v 4 * w 0 - v 3 * w 2] :=
  rfl

theorem ospH_coe : (ospH K : Fin 5 → K) = ![1, 0, 0, 0, 0] :=
  rfl

/-- The action of `h`. -/
theorem ospH_bracket (v : Fin 5 → K) :
    (ospOneTwo K).bracket (ospH K) v = ![0, 2 * v 1, -(2 * v 2), v 3, -v 4] := by
  ext i
  fin_cases i <;> simp [ospOneTwo_bracket, ospH_coe]

/-- In characteristic zero a subspace that is closed under the bracket and contains `q₁` and `q₂` is
everything. -/
theorem eq_top_of_odd [CharZero K] {M : Submodule K (Fin 5 → K)}
    (hM : ∀ x ∈ M, ∀ y ∈ M, (ospOneTwo K).bracket x y ∈ M) (h1 : ![0, 0, 0, 1, 0] ∈ M)
    (h2 : ![0, 0, 0, 0, 1] ∈ M) : M = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = v 0 • (ospOneTwo K).bracket ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1] +
      (-v 1 / 2) • (ospOneTwo K).bracket ![0, 0, 0, 1, 0] ![0, 0, 0, 1, 0] +
      (v 2 / 2) • (ospOneTwo K).bracket ![0, 0, 0, 0, 1] ![0, 0, 0, 0, 1] +
      v 3 • ![0, 0, 0, 1, 0] + v 4 • ![0, 0, 0, 0, 1] := by
    ext k
    fin_cases k <;> simp [ospOneTwo_bracket]
  rw [hv]
  exact add_mem (add_mem (add_mem (add_mem (M.smul_mem _ (hM _ h1 _ h2)) (M.smul_mem _ (hM _ h1 _ h1)))
    (M.smul_mem _ (hM _ h2 _ h2))) (M.smul_mem _ h1)) (M.smul_mem _ h2)

/-- Every element of the line is a multiple of `h`. -/
theorem eq_smul_ospH (x : ospCartan K) : x = (x : Fin 5 → K) 0 • ospH K := by
  obtain ⟨h1, h2, h3, h4⟩ := x.2
  ext i
  fin_cases i <;> simp [ospH, h1, h2, h3, h4]

/-- The linear function on the line with the value `c` at `h`. -/
def ospWeight (c : K) : Dual K (ospCartan K) :=
  c • (LinearMap.proj 0).domRestrict (ospCartan K)

theorem ospWeight_apply (c : K) (x : ospCartan K) : ospWeight c x = c * (x : Fin 5 → K) 0 :=
  rfl

theorem ospWeight_ospH (c : K) : ospWeight c (ospH K) = c :=
  mul_one c

theorem ospWeight_zero : ospWeight (0 : K) = 0 :=
  zero_smul K _

theorem ospWeight_injective : Function.Injective (ospWeight (K := K)) := fun c d h => by
  rw [← ospWeight_ospH c, h, ospWeight_ospH]

/-- Every linear function on the line is determined by its value at `h`. -/
theorem eq_ospWeight (α : Dual K (ospCartan K)) : α = ospWeight (α (ospH K)) := by
  ext x
  rw [eq_smul_ospH x, map_smul, map_smul, ospWeight_ospH]

end Published2.LieSuper
