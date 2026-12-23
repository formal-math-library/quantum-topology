/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Fusion
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Level
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic

/-!
# The fusion rules of the symplectic quantum groups

The fusion category that the vector representation of `𝔰𝔭_{2n}` generates has the fusion rules of a
symplectic fusion category, or of an ortho-symplectic one with rows and columns exchanged.

## Main results

* `TubaWenzl.IsVectorFusionCategory.exists_isBoxRuleLabelling`.
-/

open CategoryTheory MonoidalCategory QuantumGroup TensorCat Tilting

universe v u

namespace TubaWenzl

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] {n : ℕ} {q : ℂ} {V : A}

/-- **The fusion rules for `𝔰𝔭_{2n}`, `n ≥ 2`**.  The simple objects are labelled by Young diagrams,
and tensoring with `V` adds or removes a box.  If `q ^ 2` has even order, the labels are those of a
symplectic fusion category, and otherwise those of an ortho-symplectic one with rows and columns
exchanged. -/
theorem IsVectorFusionCategory.exists_isBoxRuleLabelling (hn : 2 ≤ n)
    (h : IsVectorFusionCategory .C n q V) :
    ∃ (M : ℕ) (L : YoungDiagram → A), 1 ≤ M ∧ Nonempty (L oneBox ≅ V) ∧
      if 2 ∣ orderOf (q ^ 2) then
        orderOf (q ^ 2) = 2 * (M + n + 1) ∧ IsBoxRuleLabelling (symplecticLabels n M) L
      else orderOf (q ^ 2) = M + 2 * n ∧
        IsBoxRuleLabelling (YoungDiagram.transpose '' orthoSymplecticLabels M n) L := by
  have := h.isFusion
  obtain ⟨C, s, _, θ, F, _, hC, hcartan, -, hω, hq, h1, h2, h3, h4, hF⟩ := h.exists_functor
  have hvec : vectorWeight .C n = typeCWeight n oneBox := by
    rw [typeCWeight_oneBox h.minParam_le]
    refine funext fun i : Fin n => ?_
    simp [vectorWeight, Pi.single_apply, Fin.ext_iff]
  have ho := orderOf_sq_zpow_index h.ne_A h.minParam_le hcartan hC hq
  simp only [reduceCtorEq, if_false, true_and, if_neg (show ¬ n = 1 by omega)] at ho
  rw [hvec] at hω hF
  have h0 : F.Monoidal := inferInstance
  let := IsLocallyFinite.toAbelian ℂ A
  obtain ⟨L, hL, e⟩ := exists_labelling_of_functor_typeC h.minParam_le hcartan hC hω F h0 h1 h2 h3
    h4 hF h.exists_retract
  rw [ho] at hL
  have hal {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :=
    typeCWeight_mem_alcove_iff hn hcartan hC (orderOf (q ^ 2)) hμ
  have hbox := (hal hL.2.1.1).1 hL.2.1.2
  have hrow : (YoungDiagram.ofRowLens [1] (by decide)).rowLen 0 = 1 :=
    YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
  rw [hrow] at hbox
  by_cases h5 : 2 ∣ orderOf (q ^ 2)
  · simp only [if_pos h5] at hbox ⊢
    refine ⟨orderOf (q ^ 2) / 2 - n - 1, L, by omega, e, by omega, ?_⟩
    convert hL using 1
    refine Set.ext fun μ => and_congr_right fun hμ => ?_
    rw [hal hμ, if_pos h5]
    omega
  · simp only [if_neg h5] at hbox ⊢
    refine ⟨orderOf (q ^ 2) - 2 * n, L, by omega, e, by omega, ?_⟩
    convert hL using 1
    rw [← labelSet_false_true]
    refine Set.ext fun μ => and_congr_right fun hμ => ?_
    rw [hal hμ, if_neg h5, if_pos rfl]
    omega

end TubaWenzl
