import Canon.PlanarAlgebra.AnnularTL.CellModule
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.CapPosition
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Forms on cell modules at small sizes

## Main results

* `FurtherNotions.capAt_comp_capAt`: the four caps of four points, glued with one another.
* `FurtherNotions.apply_eq_zero_of_self_eq_zero`: vectors of length zero are orthogonal to all others.
* `FurtherNotions.coeffSum_act`: when all closed curves are worth one, the diagrams keep the sum of the
  coefficients on the cell modules without curves through.
-/

namespace FurtherNotions

open AnnularTL

/-- The caps of four points, glued with one another. -/
theorem capAt_comp_capAt :
    (∀ i : Fin 4, (Diagram.capAt 2 i).comp (Diagram.capAt 2 i).adjoint = Diagram.id 2 ∧
        (Diagram.capAt 2 i).circles (Diagram.capAt 2 i).adjoint = 1) ∧
      (∀ i : Fin 3, (Diagram.capAt 2 i).comp (Diagram.capAt 2 (i + 1 : ℕ)).adjoint = Diagram.id 2 ∧
        (Diagram.capAt 2 i).circles (Diagram.capAt 2 (i + 1 : ℕ)).adjoint = 0) ∧
      ((Diagram.capAt 2 0).comp (Diagram.capAt 2 3).adjoint = Diagram.rotation 2 (-2) ∧
        (Diagram.capAt 2 0).circles (Diagram.capAt 2 3).adjoint = 0) ∧
      ((Diagram.capAt 2 0).comp (Diagram.capAt 2 2).adjoint).throughCount = 0 ∧
        ((Diagram.capAt 2 1).comp (Diagram.capAt 2 3).adjoint).throughCount = 0 := by
  refine ⟨fun i => ⟨Winding.diagram_ext ?_ ?_, ?_⟩, fun i => ⟨Winding.diagram_ext ?_ ?_, ?_⟩,
    ⟨Winding.diagram_ext ?_ ?_, ?_⟩, ?_, ?_⟩
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · revert i; decide
  all_goals decide

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- A form with real squares is Hermitian. -/
theorem conj_apply_of_real (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (hB : ∀ v, (B v v).im = 0) (x y : E) :
    (starRingEnd ℂ) (B y x) = B x y := by
  have h1 := hB (x + y)
  have h2 := hB (x + Complex.I • y)
  simp [hB x, hB y] at h1 h2
  apply Complex.ext <;> simp <;> linarith

/-- A vector of length zero is orthogonal to all others. -/
theorem apply_eq_zero_of_self_eq_zero (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hB : ∀ v, 0 ≤ (B v v).re ∧ (B v v).im = 0) {w : E} (hw : B w w = 0) (u : E) : B w u = 0 := by
  have hsymm := conj_apply_of_real B fun v => (hB v).2
  let c : PreInnerProductSpace.Core ℂ E :=
    { inner := fun x y => B x y
      conj_inner_symm := hsymm
      re_inner_nonneg := fun x => (hB x).1
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  have h : ‖B w u‖ * ‖B u w‖ ≤ (B w w).re * (B u u).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ E _ _ _ c w u
  rw [← hsymm, RCLike.norm_conj, hw, Complex.zero_re, zero_mul] at h
  rw [← hsymm, norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg _))), map_zero]

/-- The sum of the coefficients of a vector in a cell module without curves through. -/
noncomputable def coeffSum (z : ℂˣ) (n : ℕ) : CellModule 0 z n →ₗ[ℂ] ℂ :=
  (cellRelations 0 z n).liftQ (Finsupp.linearCombination ℂ fun _ => 1)
    (Submodule.span_le.2 fun _ h => absurd h.1 (lt_irrefl 0))

/-- The sum on a diagram, when closed curves around the hole are worth one. -/
theorem coeffSum_value {z : ℂˣ} (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = 1) {n : ℕ} (D : Diagram 0 n) :
    coeffSum z n (CellModule.value z D) = 1 := by
  have h : D.throughCount = 0 := D.throughCount_eq_iff.2 fun x => x.2.elim0
  rw [CellModule.value, dif_pos h, hz, one_pow, one_smul]
  exact (Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (one_smul ℂ _)

/-- When all closed curves are worth one, the diagrams keep the sum. -/
theorem coeffSum_act {z : ℂˣ} (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = 1) {n p : ℕ} (a : Diagram n p)
    (v : CellModule 0 z n) : coeffSum z p (CellModule.act 1 z a v) = coeffSum z n v := by
  have h : (coeffSum z p).comp (CellModule.act 1 z a) = coeffSum z n :=
    CellModule.hom_ext fun D => by
      rw [LinearMap.comp_apply, ← CellModule.value_coe, CellModule.act_value, one_pow, one_smul,
        coeffSum_value hz, coeffSum_value hz]
  exact congr($h v)

end FurtherNotions
