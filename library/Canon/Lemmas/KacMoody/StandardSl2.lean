/-
The standard representation of the Lie algebra of the Cartan matrix of type `A₁`.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.KacMoodyEnveloping
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The standard representation of `sl₂`

Serre's generators `e`, `f`, `h` for the Cartan matrix of type `A₁` act on `ℚ²` by the usual three
matrices.
-/

noncomputable section

open QuantumGroup.ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace KacMoody.StandardSl2

/-- The operator `e`. -/
def opE : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 1; 0, 0]

/-- The operator `f`. -/
def opF : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![0, 0; 1, 0]

/-- The operator `h`. -/
def opH : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![1, 0; 0, -1]

theorem exists_lieHom :
    ∃ ρ : (CartanMatrix.A 1).ToLieAlgebra ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin 2 → ℚ),
      (∀ i, ρ (serreE ℚ _ i) = opE) ∧ (∀ i, ρ (serreF ℚ _ i) = opF) ∧
        ∀ i, ρ (serreH ℚ _ i) = opH := by
  have hA : ∀ i j, CartanMatrix.A 1 i j = 2 := fun i j => if_pos (Subsingleton.elim i j)
  have hij : ∀ {i j : Fin 1}, i ≠ j → False := fun h => h (Subsingleton.elim _ _)
  refine FurtherNotions.SerreHalf.IsChevalleySystem.exists_lieHom
    ⟨fun _ => ?_, fun _ _ h => (hij h).elim, fun i j => ?_, fun i j => ?_⟩ (fun _ _ => lie_self _)
    (fun _ _ h => (hij h).elim) fun _ _ h => (hij h).elim
  all_goals
    try rw [hA i j]
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [LieRing.of_associative_ring_bracket, opE, opF, opH, Matrix.mulVec,
      dotProduct] <;> ring

/-- The **standard representation** of `sl₂` on `ℚ²`. -/
def standard : (CartanMatrix.A 1).ToLieAlgebra ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin 2 → ℚ) :=
  exists_lieHom.choose

theorem standard_e_apply (i : Fin 1) (v : Fin 2 → ℚ) : standard (serreE ℚ _ i) v = ![v 1, 0] := by
  rw [standard, exists_lieHom.choose_spec.1 i]
  ext j
  fin_cases j <;> simp [opE, Matrix.mulVec, dotProduct]

theorem standard_f_apply (i : Fin 1) (v : Fin 2 → ℚ) : standard (serreF ℚ _ i) v = ![0, v 0] := by
  rw [standard, exists_lieHom.choose_spec.2.1 i]
  ext j
  fin_cases j <;> simp [opF, Matrix.mulVec, dotProduct]

theorem standard_h_apply (i : Fin 1) (v : Fin 2 → ℚ) :
    standard (serreH ℚ _ i) v = ![v 0, -v 1] := by
  rw [standard, exists_lieHom.choose_spec.2.2 i]
  ext j
  fin_cases j <;> simp [opH, Matrix.mulVec, dotProduct]

end KacMoody.StandardSl2
