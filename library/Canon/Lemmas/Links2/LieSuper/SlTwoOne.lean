/-
The Lie superalgebra sl(2|1) and its Chevalley generators.
-/
import Canon.Lemmas.LieSuper.OfSubmodule
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# The Lie superalgebra `sl(2|1)`

The `3 × 3` matrices of supertrace zero, where the first two basis vectors are even and the third is
odd, for use in examples.

## Main definitions

* `Published2.LieSuper.slTwoOne K`: `sl(2|1)` over the field `K`.
* `Published2.LieSuper.slE`, `Published2.LieSuper.slF`, `Published2.LieSuper.slH`: generators of it,
  made of the matrix units next to the diagonal.
* `Published2.LieSuper.slCartan`: the matrix of the eigenvalues of the `slH i` on the `slE j`.
-/

namespace Published2.LieSuper

open Matrix LieSuperalgebraB

/-- The degrees of the three basis vectors. -/
def slDegree : Fin 3 → ZMod 2 :=
  ![0, 0, 1]

variable (K : Type*) [Field K]

/-- The Lie superalgebra `sl(2|1)` over a field. -/
noncomputable def slTwoOne : LieSuperalgebraB K (LinearMap.ker (supertrace (R := K) slDegree)) :=
  ofSubmodule (parityPart (R := K) slDegree) (LinearMap.ker (supertrace (R := K) slDegree))
    (ker_supertrace_closed slDegree) (ker_supertrace_graded slDegree)

variable {K}

/-- The supertrace of a `3 × 3` matrix. -/
theorem mem_ker_supertrace {X : Matrix (Fin 3) (Fin 3) K} :
    X ∈ LinearMap.ker (supertrace (R := K) slDegree) ↔ X 0 0 + X 1 1 - X 2 2 = 0 := by
  rw [LinearMap.mem_ker, supertrace_apply]
  simp [Fin.sum_univ_three, slDegree, sub_eq_add_neg, ZMod.val_one]

/-- The bracket of two homogeneous matrices. -/
theorem slTwoOne_bracket {i j : ZMod 2} {x y : LinearMap.ker (supertrace (R := K) slDegree)}
    (hx : x ∈ (slTwoOne K).part i) (hy : y ∈ (slTwoOne K).part j) :
    ((slTwoOne K).bracket x y : Matrix (Fin 3) (Fin 3) K) =
      x * y - (-1 : K) ^ (i.val * j.val) • (y * x : Matrix (Fin 3) (Fin 3) K) :=
  LieSuper.superCommutator_of_mem hx hy

variable (K)

/-- The raising generators `E₁₂` and `E₂₃`. -/
def slE : Fin 2 → LinearMap.ker (supertrace (R := K) slDegree) :=
  ![⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], mem_ker_supertrace.2 (by simp)⟩,
    ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], mem_ker_supertrace.2 (by simp)⟩]

/-- The lowering generators `E₂₁` and `-E₃₂`. -/
def slF : Fin 2 → LinearMap.ker (supertrace (R := K) slDegree) :=
  ![⟨!![0, 0, 0; 1, 0, 0; 0, 0, 0], mem_ker_supertrace.2 (by simp)⟩,
    ⟨!![0, 0, 0; 0, 0, 0; 0, -1, 0], mem_ker_supertrace.2 (by simp)⟩]

/-- The diagonal elements `E₁₁ - E₂₂` and `-E₂₂ - E₃₃`. -/
def slH : Fin 2 → LinearMap.ker (supertrace (R := K) slDegree) :=
  ![⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], mem_ker_supertrace.2 (by simp)⟩,
    ⟨!![0, 0, 0; 0, -1, 0; 0, 0, -1], mem_ker_supertrace.2 (by simp)⟩]

/-- The eigenvalues of the diagonal elements on the raising generators. -/
def slCartan : Matrix (Fin 2) (Fin 2) K :=
  !![2, -1; 1, 0]

variable {K}

theorem mem_slTwoOne_part {i : ZMod 2} {X : Matrix (Fin 3) (Fin 3) K}
    {hX : X ∈ LinearMap.ker (supertrace (R := K) slDegree)} :
    (⟨X, hX⟩ : LinearMap.ker (supertrace (R := K) slDegree)) ∈ (slTwoOne K).part i ↔
      ∀ a b, slDegree a + slDegree b ≠ i → X a b = 0 :=
  Iff.rfl

theorem slE_mem (i : Fin 2) : slE K i ∈ (slTwoOne K).part (![0, 1] i) := by
  fin_cases i <;> refine mem_slTwoOne_part.2 fun a b h => ?_ <;> revert h <;> fin_cases a <;>
    fin_cases b <;> simp [slDegree]

theorem slF_mem (i : Fin 2) : slF K i ∈ (slTwoOne K).part (![0, 1] i) := by
  fin_cases i <;> refine mem_slTwoOne_part.2 fun a b h => ?_ <;> revert h <;> fin_cases a <;>
    fin_cases b <;> simp [slDegree]

theorem slH_mem (i : Fin 2) : slH K i ∈ (slTwoOne K).part 0 := by
  fin_cases i <;> refine mem_slTwoOne_part.2 fun a b h => ?_ <;> revert h <;> fin_cases a <;>
    fin_cases b <;> (simp [slDegree]; try decide)

theorem slE_bracket_slF (i j : Fin 2) :
    (slTwoOne K).bracket (slE K i) (slF K j) = if i = j then slH K i else 0 := by
  refine Subtype.ext ((slTwoOne_bracket (slE_mem i) (slF_mem j)).trans ?_)
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [slE, slF, slH, ZMod.val_one]

theorem slH_bracket_slE (i j : Fin 2) :
    (slTwoOne K).bracket (slH K i) (slE K j) = slCartan K i j • slE K j := by
  refine Subtype.ext ((slTwoOne_bracket (slH_mem i) (slE_mem j)).trans ?_)
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    (simp [slE, slH, slCartan]; try norm_num)

theorem slH_bracket_slF (i j : Fin 2) :
    (slTwoOne K).bracket (slH K i) (slF K j) = -slCartan K i j • slF K j := by
  refine Subtype.ext ((slTwoOne_bracket (slH_mem i) (slF_mem j)).trans ?_)
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    (simp [slF, slH, slCartan]; try norm_num)

theorem slH_linearIndependent : LinearIndependent K (slH K) := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have h2 := congrFun (congrFun (congrArg Subtype.val h) 2) 2
  simp at h0 h2
  exact ⟨h0, h2⟩

/-- A subspace that is closed under the bracket and contains the generators is everything. -/
theorem eq_top_of_slE_of_slF {M : Submodule K (LinearMap.ker (supertrace (R := K) slDegree))}
    (hM : ∀ x ∈ M, ∀ y ∈ M, (slTwoOne K).bracket x y ∈ M) (hE : ∀ i, slE K i ∈ M)
    (hF : ∀ i, slF K i ∈ M) : M = ⊤ := by
  refine eq_top_iff.2 fun X _ => ?_
  have hX := mem_ker_supertrace.1 X.2
  have hH : ∀ i, slH K i ∈ M := fun i => by
    have h := hM _ (hE i) _ (hF i)
    rwa [slE_bracket_slF, if_pos rfl] at h
  have h1 : X = (X : Matrix (Fin 3) (Fin 3) K) 0 0 • slH K 0 + -(X : Matrix (Fin 3) (Fin 3) K) 2 2 • slH K 1 +
      (X : Matrix (Fin 3) (Fin 3) K) 0 1 • slE K 0 + (X : Matrix (Fin 3) (Fin 3) K) 1 2 • slE K 1 +
      (X : Matrix (Fin 3) (Fin 3) K) 1 0 • slF K 0 + -(X : Matrix (Fin 3) (Fin 3) K) 2 1 • slF K 1 +
      (X : Matrix (Fin 3) (Fin 3) K) 0 2 • (slTwoOne K).bracket (slE K 0) (slE K 1) +
      -(X : Matrix (Fin 3) (Fin 3) K) 2 0 • (slTwoOne K).bracket (slF K 1) (slF K 0) := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, Submodule.coe_smul]
    rw [slTwoOne_bracket (slE_mem 0) (slE_mem 1), slTwoOne_bracket (slF_mem 1) (slF_mem 0)]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [slE, slF, slH]
    linear_combination hX
  rw [h1]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (M.smul_mem _ (hH 0))
    (M.smul_mem _ (hH 1))) (M.smul_mem _ (hE 0))) (M.smul_mem _ (hE 1))) (M.smul_mem _ (hF 0)))
    (M.smul_mem _ (hF 1))) (M.smul_mem _ (hM _ (hE 0) _ (hE 1)))) (M.smul_mem _ (hM _ (hF 1) _ (hF 0)))

end Published2.LieSuper
