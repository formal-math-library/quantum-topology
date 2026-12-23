/-
The standard action on the matrices of a loop at a plane.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction
import Mathlib.Tactic.FinCases

/-!
# The standard action for a loop at a plane

For a loop at a plane the entries of the matrix `A` transform as the tensor product of the vector
representation and its dual, so the second divided power of `E` takes the lowest of them, `A₁₀`,
to a multiple of the highest, `A₀₁`, and that of `F` takes `A₀₁` to a multiple of `A₁₀`.  Neither
vanishes, as `D_q` has a character with value one at both.

## Main results

* `FurtherNotions.exists_standard_loop_plane`: the standard action exists for a loop at a plane, and
  its second divided powers act on `A` by these multiples.
-/

noncomputable section

namespace FurtherNotions

open QuantumGroup SourceTargetQuiver ReductiveDatum

/-- The matrices `A = !![0, 1; 1, 0]` and `D = 0` satisfy the relations of a loop at a plane. -/
theorem loop_plane_character (q : ℂˣ) (a b : ℂ)
    (h : LoopRelation q (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 a b) : a = b := by
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
  · obtain ⟨i₁, i₂⟩ := i
    obtain ⟨j₁, j₂⟩ := j
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals ring
  · simp
  · simp

/-- There is a character of `D_q` of a loop at a plane with value one at `A₀₁` and at `A₁₀`. -/
theorem exists_loop_plane_value (q : ℂˣ) :
    ∃ χ : QuantumQuiverAlgebra q oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
      χ (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 0 1) = 1 ∧
        χ (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 1 0) = 1 := by
  let G : oneLoop.MatrixFamily (fun _ => 2) ℂ := fun x => match x with
    | .inl _ => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    | .inr _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)
  have hrel : ∀ a b, QuiverRelation q G a b → a = b := by
    rintro a b (⟨e, _, h⟩ | ⟨e, h, -⟩ | ⟨x, y, hxy, -⟩)
    · exact loop_plane_character q a b h
    · exact absurd rfl h
    · exact absurd hxy (by simp [Fin.fin_one_eq_zero])
  have hG := (QuiverFrobenius.quiverRelation_forall q G).1 hrel
  exact ⟨_, QuiverFrobenius.quiverLift_gen G hG (.inl 0) 0 1,
    QuiverFrobenius.quiverLift_gen G hG (.inl 0) 1 0⟩

/-- On `D_q` of a loop at a plane there is a standard action.  In it `E^(2)` takes `A₁₀` to
`-q⁻¹ A₀₁` and `F^(2)` takes `A₀₁` to `-q A₁₀`, and neither of these entries is zero. -/
theorem exists_standard_loop_plane (q : ℂˣ) :
    ∃ ρ : QuantumGlModuleAlgebra q (Q := oneLoop) (fun _ => 2)
        (QuantumQuiverAlgebra q oneLoop fun _ => 2),
      IsStandardAction (QuantumQuiverAlgebra.gen q oneLoop fun _ => 2) ρ ∧
        (ρ.atVertex 0).act (RestrictedUq.E (gl 2).latticeDatum ℂ q 0 2)
            (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 1 0) =
          (-(↑q⁻¹ : ℂ)) • QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 0 1 ∧
        (ρ.atVertex 0).act (RestrictedUq.F (gl 2).latticeDatum ℂ q 0 2)
            (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 0 1) =
          (-(q : ℂ)) • QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 1 0 ∧
        QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 0 1 ≠ 0 ∧
        QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) 1 0 ≠ 0 := by
  obtain ⟨ρ, hρ⟩ :=
    QuiverFrobenius.exists_standardAction (q := q) (Q := oneLoop) (d := fun _ => 2)
  obtain ⟨χ, h01, h10⟩ := exists_loop_plane_value q
  refine ⟨ρ, hρ, ?_, ?_, fun e => ?_, fun e => ?_⟩
  · have he := hρ.act_E_two 0 (.inl 0) (1 : Fin 2) (0 : Fin 2) (0 : Fin 1)
    simp at he
    simpa using he
  · have he := hρ.act_F_two 0 (.inl 0) (0 : Fin 2) (1 : Fin 2) (0 : Fin 1)
    simp at he
    simpa using he
  · rw [e, map_zero] at h01
    exact zero_ne_one h01
  · rw [e, map_zero] at h10
    exact zero_ne_one h10

end FurtherNotions

end
