/-
Normal forms and gluing elements depend continuously on real coordinates.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Matrix

/-!
# Continuity in the coordinates

The normal form of a triple with non-zero vertex functions, the frames of its three sides and the
elements that glue such triples with non-zero edge functions depend continuously on these real
numbers, in the flags and in `PGL_m(ℝ)`.

## Main statements

* `GarsideBaxter.HigherTeichmuller.continuous_matrixClass`: classes of continuous matrices.
* `GarsideBaxter.HigherTeichmuller.continuous_turn`: the turn of a triple whose vertex functions
  are continuous.
* `GarsideBaxter.HigherTeichmuller.continuous_crossingElement_standardTriple`: gluing elements.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ} {Z : Type*} [TopologicalSpace Z]

/-- A continuous family of invertible matrices is continuous in `GL_m(ℝ)`. -/
theorem continuous_mkOfDetNeZero {M : Z → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    (h : ∀ z, (M z).det ≠ 0) :
    Continuous fun z => GeneralLinearGroup.mkOfDetNeZero (M z) (h z) := by
  refine Units.continuous_iff.2 ⟨hM, ?_⟩
  simp only [Matrix.coe_units_inv]
  refine continuous_iff_continuousAt.2 fun z => ?_
  exact (continuousAt_matrix_inv _ (by
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (h z))).comp hM.continuousAt

/-- **Classes of continuous matrices are continuous.** -/
theorem continuous_matrixClass {M : Z → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    (h : ∀ z, (M z).det ≠ 0) :
    Continuous (Y := RealPGL m) fun z => matrixClass (M z) (h z) :=
  QuotientGroup.continuous_mk.comp (continuous_mkOfDetNeZero hM h)

/-- The forms of a continuous table are continuous. -/
theorem continuous_tableRow {ρ : Z → ℕ → ℕ → ℝ} (hρ : ∀ a c, Continuous fun z => ρ z a c)
    (c a : ℕ) : Continuous fun z => (tableRow (ρ z) c a : Fin m → ℝ) := by
  induction c generalizing a with
  | zero => exact continuous_const
  | succ c ih => exact (hρ a c).smul ((ih a).add (ih (a + 1)))

/-- The left edge of a continuous table is continuous. -/
theorem continuous_edgeMatrix {ρ : Z → ℕ → ℕ → ℝ} (hρ : ∀ a c, Continuous fun z => ρ z a c) :
    Continuous fun z => (edgeMatrix (ρ z) : Matrix (Fin m) (Fin m) ℝ) :=
  continuous_matrix fun i j => (continuous_apply j).comp (continuous_tableRow hρ i 0)

/-- The turn of a continuous table is continuous. -/
theorem continuous_turnMatrix {ρ : Z → ℕ → ℕ → ℝ} (hρ : ∀ a c, Continuous fun z => ρ z a c) :
    Continuous fun z => (turnMatrix (ρ z) : Matrix (Fin m) (Fin m) ℝ) :=
  continuous_matrix fun i j =>
    continuous_const.mul ((continuous_edgeMatrix hρ).matrix_elem i.rev j)

/-- The table of continuous non-zero values at the triples is continuous. -/
theorem continuous_tableFactor_extendTriples {v : Z → TripleIndex m → ℝ} (hv : Continuous v)
    (h0 : ∀ z w, v z w ≠ 0) (a c : ℕ) :
    Continuous fun z => tableFactor m (extendTriples (v z)) a c := by
  refine Continuous.inv₀ (continuous_finsetProd _ fun k _ => ?_) fun z =>
    Finset.prod_ne_zero_iff.2 fun k _ => extendTriples_ne_zero (h0 z) _ _ _
  unfold extendTriples
  split_ifs with h
  · exact (continuous_apply _).comp hv
  · exact continuous_const

/-- The triple with given vertex functions in the frame of its first side. -/
abbrev standardTriple {v : TripleIndex m → ℝ} (h0 : ∀ w, v w ≠ 0) : Fin 3 → Flag ℝ m :=
  fun i => tableFrames (isFullTable_extendTriples h0) i

/-- The standard triple is in general position. -/
theorem isGenericTriple_standardTriple {v : TripleIndex m → ℝ} (h0 : ∀ w, v w ≠ 0) :
    IsGenericTriple (standardTriple h0) :=
  (isGenericFrames_iff _).1 (isGenericFrames_tableFrames (isFullTable_extendTriples h0))

/-- The frame of the standard triple is the identity. -/
theorem projFrame_standardTriple {v : TripleIndex m → ℝ} (h0 : ∀ w, v w ≠ 0) (hm : 0 < m) :
    projFrame (standardTriple h0) = 1 := by
  have hρ := isFullTable_extendTriples h0
  rw [projFrame_mk _ hm (isGenericFrames_tableFrames hρ), projFrameOf,
    dif_pos (by simp [frameMatrix_tableFrames]), ← map_one ProjGenLinGroup.mk]
  exact congrArg _ (Units.ext (frameMatrix_tableFrames hρ))

/-- **The turn of a triple is continuous** where its vertex functions are. -/
theorem continuous_turn {S : Z → Fin 3 → Flag ℝ m} (hS : ∀ z, IsGenericTriple (S z))
    (hm : 0 < m) (hv : ∀ w : TripleIndex m, Continuous fun z => vertexCoordinate (S z) w.1)
    (k : Fin 3) : Continuous (Y := RealPGL m) fun z =>
      projFrame (fun i => S z (k + i)) * (projFrame (S z))⁻¹ := by
  have step : ∀ S : Z → Fin 3 → Flag ℝ m, (∀ z, IsGenericTriple (S z)) →
      (∀ w : TripleIndex m, Continuous fun z => vertexCoordinate (S z) w.1) →
      Continuous (Y := RealPGL m) fun z =>
        projFrame (fun i => S z (1 + i)) * (projFrame (S z))⁻¹ := fun S hS hv => by
    simp only [projFrame_rotate (hS _) hm]
    exact continuous_matrixClass (continuous_turnMatrix fun a c =>
      continuous_tableFactor_extendTriples (continuous_pi hv)
        (fun z => vertexCoordinate_ne_zero (hS z)) a c) _
  have h1 := step S hS hv
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  · simp only [zero_add, mul_inv_cancel]
    exact continuous_const
  · exact h1
  · have h2 := step (fun z i => S z (1 + i)) (fun z => (hS z).rotate 1) fun w => by
      obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 w.2
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
      simp only [vertexCoordinate_rotate _ 1 hs hpos]
      refine hv ⟨fun i => w.1 (i - 1), Finset.mem_filter.2 ⟨?_, fun i => hpos _⟩⟩
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      simp [show (0 : Fin 3) - 1 = 2 by decide, show (2 : Fin 3) - 1 = 1 by decide]
      omega
    refine (h2.mul h1).congr fun z => ?_
    simp only [← add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]
    exact (mul_assoc _ _ _).trans (congrArg _ (inv_mul_cancel_left _ _))

/-- The frames of the sides of the standard triple are continuous. -/
theorem continuous_projFrame_standardTriple {v : Z → TripleIndex m → ℝ} (hv : Continuous v)
    (h0 : ∀ z w, v z w ≠ 0) (hm : 0 < m) (k : Fin 3) :
    Continuous (Y := RealPGL m) fun z => projFrame fun i => standardTriple (h0 z) (k + i) := by
  refine (continuous_turn (fun z => isGenericTriple_standardTriple (h0 z)) hm (fun w => ?_)
    k).congr fun z => ?_
  · exact ((continuous_apply w).comp hv).congr fun z =>
      (vertexCoordinate_tableFrames (h0 z) w).symm
  · rw [projFrame_standardTriple (h0 z) hm, inv_one, mul_one]

/-- The class of a crossing with continuous non-zero edge functions is continuous. -/
theorem continuous_crossClass {ξ : Z → ℕ → ℝ}
    (hξ : ∀ a, 0 < a → a < m → Continuous fun z => ξ z a)
    (h0 : ∀ z a, 0 < a → a < m → ξ z a ≠ 0) :
    Continuous (Y := RealPGL m) fun z => crossClass (ξ z) := by
  have hd := fun z => det_crossMatrix_ne_zero (h0 z)
  simp only [crossClass, dif_pos (hd _)]
  refine continuous_matrixClass (continuous_matrix fun i j => ?_) hd
  simp only [crossMatrix, of_apply]
  split_ifs with h
  · exact continuous_const.mul (continuous_finsetProd _ fun k hk =>
      hξ _ k.succ_pos (by have := Finset.mem_range.1 hk; omega))
  · exact continuous_const

/-- **Gluing elements of standard triples are continuous.** -/
theorem continuous_crossingElement_standardTriple {v v' : Z → TripleIndex m → ℝ}
    (hv : Continuous v) (h0 : ∀ z w, v z w ≠ 0) (hv' : Continuous v') (h0' : ∀ z w, v' z w ≠ 0)
    {ξ : Z → ℕ → ℝ} (hξ : ∀ a, 0 < a → a < m → Continuous fun z => ξ z a)
    (hξ0 : ∀ z a, 0 < a → a < m → ξ z a ≠ 0) (hm : 0 < m) (k k' : Fin 3) :
    Continuous (Y := RealPGL m) fun z =>
      crossingElement (fun i => standardTriple (h0 z) (k + i))
        (fun i => standardTriple (h0' z) (k' + i)) (ξ z) :=
  ((continuous_projFrame_standardTriple hv' h0' hm k').inv.mul
    (continuous_crossClass hξ hξ0)).mul (continuous_projFrame_standardTriple hv h0 hm k)

end GarsideBaxter.HigherTeichmuller
