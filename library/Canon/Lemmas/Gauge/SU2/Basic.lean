/-
Matrices of the Lie algebra of `SU(2)`.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.SU2Rep.Coordinates

/-!
# Matrices of the Lie algebra of `SU(2)`

* `Gauge.coe_span_lieAlgebra_specialUnitaryGroup`: the Lie algebra of `SU(n)` is a real subspace of
  the matrices: it equals its real span.
* `Gauge.lieAlgebra_specialUnitaryGroup_two`: the Lie algebra of `SU(2)` is the space of traceless
  skew-Hermitian matrices.
* `Gauge.su2Mat_mem_lieAlgebra`: the matrices with coordinates `a`, `b`, `c` lie in the Lie algebra
  of `SU(2)`.
* `Gauge.eq_zero_of_mem_su2_of_commute`: a matrix of `su(2)` that commutes with the matrices with
  coordinates `(1, 0, 0)` and `(0, 1, 0)` is zero.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- The Lie algebra of `SU(n)` is a real subspace of the matrices: it equals its real span. -/
theorem coe_span_lieAlgebra_specialUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    (Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup n ℂ)) : Set (Matrix n n ℂ)) =
      lieAlgebra (Matrix.specialUnitaryGroup n ℂ) := by
  let p : Submodule ℝ (Matrix n n ℂ) :=
    { carrier := lieAlgebra (Matrix.specialUnitaryGroup n ℂ)
      add_mem' := by
        intro X Y hX hY
        rw [mem_lieAlgebra_specialUnitaryGroup_iff] at hX hY ⊢
        exact ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
          by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
      zero_mem' := by
        rw [mem_lieAlgebra_specialUnitaryGroup_iff]
        simp
      smul_mem' := by
        intro c X hX
        rw [mem_lieAlgebra_specialUnitaryGroup_iff] at hX ⊢
        exact ⟨by rw [Matrix.conjTranspose_smul, hX.1]; simp,
          by rw [Matrix.trace_smul, hX.2, smul_zero]⟩ }
  exact congrArg (fun q : Submodule ℝ (Matrix n n ℂ) => (q : Set (Matrix n n ℂ)))
    (Submodule.span_eq p)

/-- The Lie algebra of `SU(2)` is the space of traceless skew-Hermitian matrices. -/
theorem lieAlgebra_specialUnitaryGroup_two :
    lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      (SU2Rep.su2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext X
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  exact SU2Rep.mem_su2_iff.symm

/-- The matrices with coordinates `a`, `b`, `c` lie in the Lie algebra of `SU(2)`. -/
theorem su2Mat_mem_lieAlgebra (a b c : ℝ) :
    SU2Rep.su2Mat a b c ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [lieAlgebra_specialUnitaryGroup_two]
  exact SU2Rep.su2Mat_mem a b c

open SU2Rep

/-- A matrix of `su(2)` that commutes with the matrices with coordinates `(1, 0, 0)` and
`(0, 1, 0)` is zero. -/
theorem eq_zero_of_mem_su2_of_commute {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (h1 : X * su2Mat 1 0 0 = su2Mat 1 0 0 * X) (h2 : X * su2Mat 0 1 0 = su2Mat 0 1 0 * X) :
    X = 0 := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  obtain ⟨-, hc, hb⟩ := (su2Mat_commute_iff a b c 1 0 0).mp h1
  obtain ⟨-, -, ha⟩ := (su2Mat_commute_iff a b c 0 1 0).mp h2
  rw [su2Mat_eq_zero_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

end Gauge
