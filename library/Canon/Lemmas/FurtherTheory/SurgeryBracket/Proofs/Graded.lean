/-
The graded pieces of the Y-filtration are spaces of Jacobi diagrams.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Main
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.Tangle.Parenthesized

/-!
# The graded pieces of the Y-filtration

The lowest terms of the LMO invariant identify the graded pieces with the spaces of diagrams
without struts.  Without colours these are zero in odd internal degrees, as trivalent graphs have
an even number of vertices, and in even degrees they hold the disjoint unions of theta graphs.

## Main results

* `FurtherTheory.SurgeryBracket.nonempty_yGraded_equiv`: the graded pieces.
* `FurtherTheory.SurgeryBracket.strutlessPart_eq_bot_of_odd`: odd degrees without colours.
* `FurtherTheory.SurgeryBracket.strutlessPart_ne_bot`: even degrees.
* `FurtherTheory.SurgeryBracket.subsingleton_yGraded_cubeClass_iff`: homology cubes.
-/

open Jacobi FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace
  FiniteTypeFoundations.JacobiSeries

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ}

/-- **The graded pieces are spaces of diagrams**: `G_i` is the space of Jacobi diagrams without
struts of internal degree `i`. -/
theorem nonempty_yGraded_equiv (M₀ : LagrangianClass g f) (i : ℕ) :
    Nonempty (YGraded M₀ i ≃ₗ[ℚ] strutlessPart ℚ (Fin g ⊕ Fin f) i) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isAssociator_isGroupLike_rat
  obtain ⟨w, hw⟩ := NonAssocWord.exists_length_eq g
  obtain ⟨v, hv⟩ := NonAssocWord.exists_length_eq f
  obtain ⟨-, -, -, -, -, Gr, -⟩ := isDegreeLE_iff_exists_linearMap_lmo_proved Φ hΦ hΦ' w v hw hv M₀
  exact ⟨Gr i⟩

variable {C : Type}

/-- Without colours there is nothing in odd internal degrees. -/
theorem strutlessPart_eq_bot_of_odd [IsEmpty C] {i : ℕ} (hi : Odd i) :
    strutlessPart ℚ C i = ⊥ := by
  have h : keep ℚ (vertexCount_stable (C := C) i) = 0 := hom_ext fun n L _ _ G col => by
    have : IsEmpty L := col.isEmpty
    have hn := even_card_vertices G
    rw [Fintype.card_eq_zero (α := L), add_zero, Fintype.card_fin] at hn
    rw [keep_of, if_neg, LinearMap.zero_apply]
    rw [Nat.card_fin]
    rintro rfl
    exact Nat.not_even_iff_odd.2 hi hn
  rw [eq_bot_iff]
  rintro _ ⟨a, rfl⟩
  refine (Submodule.mem_bot ℚ).2 (GradedCompletion.ext fun d => ?_)
  rw [LinearMap.comp_apply, yPart, iDegreePart, GradedCompletion.component_mapL,
    GradedCompletion.component_mapL, h, LinearMap.zero_apply, map_zero, map_zero]

/-- Disjoint unions of theta graphs are not zero. -/
theorem exists_crossEval_ne_zero (k : ℕ) : ∃ (V L : Type) (_ : Fintype V) (_ : Fintype L)
    (_ : IsEmpty L) (G : Diagram V L), Fintype.card V = 2 * k ∧
      ∀ col : L → C, crossEval ℚ 0 (of ℚ G col) ≠ 0 := by
  induction k with
  | zero => exact ⟨Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, Diagram.nil _ _, rfl,
      fun col => by
        have h := crossEval_one (k := ℚ) (0 : C → Fin 3 → ℚ)
        rw [one_def] at h
        rw [Subsingleton.elim col _, h]
        exact one_ne_zero⟩
  | succ k ih =>
    obtain ⟨V, L, _, _, _, G, hV, hG⟩ := ih
    refine ⟨V ⊕ Fin 2, L ⊕ Empty, inferInstance, inferInstance, inferInstance, G.sum Diagram.theta,
      by simp [hV, mul_add], fun col => ?_⟩
    have h := crossEval_mul (0 : C → Fin 3 → ℚ) (of ℚ G isEmptyElim)
      (of ℚ Diagram.theta isEmptyElim)
    rw [crossEval_theta, show of ℚ G isEmptyElim * of ℚ Diagram.theta isEmptyElim = _ from
      mulHom_of_of _ _ _ _] at h
    rw [Subsingleton.elim col _, h]
    exact mul_ne_zero (hG _) (by norm_num)

/-- Every even internal degree has a diagram without struts. -/
theorem strutlessPart_ne_bot (k : ℕ) : strutlessPart ℚ (Fin g ⊕ Fin f) (2 * k) ≠ ⊥ := by
  obtain ⟨V, L, _, _, _, G, hV, hG⟩ := exists_crossEval_ne_zero (C := Fin g ⊕ Fin f) k
  let e : V ≃ Fin (2 * k) := Fintype.equivFinOfCardEq hV
  let e' : L ≃ Fin 0 := Equiv.equivOfIsEmpty L (Fin 0)
  intro h
  have hD : ofDiagram ℚ (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _)) e'))
      (Fin.elim0 : Fin 0 → Fin g ⊕ Fin f) ∈ strutlessPart ℚ (Fin g ⊕ Fin f) (2 * k) :=
    ofDiagram_mem_strutless fun l => l.elim0
  rw [h] at hD
  have h0 := congrArg (GradedCompletion.component _ k) ((Submodule.mem_bot ℚ).1 hD)
  refine hG isEmptyElim ?_
  rw [ofDiagram, GradedCompletion.component_ofHomogeneous, if_pos (by simp), map_zero] at h0
  rw [← of_map G e e' isEmptyElim Fin.elim0 fun l => isEmptyElim l]
  exact (congrArg (crossEval ℚ 0) h0).trans (map_zero _)

/-- **Homology cubes**: the graded piece of degree `i` is zero exactly when `i` is odd. -/
theorem subsingleton_yGraded_cubeClass_iff (i : ℕ) :
    Subsingleton (YGraded cubeClass i) ↔ Odd i := by
  obtain ⟨e⟩ := nonempty_yGraded_equiv cubeClass i
  rw [e.toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot]
  refine ⟨fun h => Nat.not_even_iff_odd.1 ?_, strutlessPart_eq_bot_of_odd⟩
  rintro ⟨k, rfl⟩
  exact strutlessPart_ne_bot k (two_mul k ▸ h)

end FurtherTheory.SurgeryBracket

end
