/-
Lemmas only: the conformal weight of the dual of a weight.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.PointTurn

/-!
# The conformal weight of the dual weight

The lowest sewing element of the modules of a weight and of its dual has the lowest energy in the
first factor, hence also in the second.  So the conformal weight of a weight is an energy of the
module of its dual, and is at least the lowest one.  By symmetry the two are equal.

## Main results

* `LevelVacua.LevelData.conformalWeight_dual`: a weight and its dual have the same conformal weight.
-/

noncomputable section

open scoped TensorProduct
open ModularFunctor

namespace LevelVacua

variable (D : LevelData)

/-- An eigenvalue of the energy of a module exceeds the conformal weight by a natural number. -/
theorem exists_eq_conformalWeight_add {w : D.Label} {δ : ℂ} {u : D.module w} (hu : u ≠ 0)
    (h : sugawaraOperator D w 0 u = δ • u) : ∃ d : ℕ, δ = D.conformalWeight w + d := by
  by_contra! hδ
  have hd := Module.End.eigenspaces_iSupIndep (sugawaraOperator D w 0) δ
  refine hu (Submodule.disjoint_def.1 hd u (Module.End.mem_eigenspace_iff.2 h) ?_)
  refine Submodule.span_le.2 ?_ (span_energyVectors D w Submodule.mem_top)
  rintro v ⟨d, hv⟩
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hδ d).symm
    (Module.End.mem_eigenspace_iff.2 hv))

/-- The module of the dual weight has a vector whose energy is the conformal weight. -/
theorem exists_sugawaraOperator_dual_eq (w : D.Label) :
    ∃ u : D.module (LabelSet.dual w), u ≠ 0 ∧
      sugawaraOperator D (LabelSet.dual w) 0 u = (D.conformalWeight w : ℂ) • u := by
  obtain ⟨γ, hγ⟩ := exists_sewingFamily D
  by_contra! h
  set T := sugawaraOperator D (LabelSet.dual w) 0 - (D.conformalWeight w : ℂ) • LinearMap.id
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun u hu => by
    by_contra h0
    exact h u h0 (sub_eq_zero.1 hu)
  refine (hγ w).2.1 (Module.Flat.lTensor_preserves_injective_linearMap (M := D.module w) T hT ?_)
  have h1 := (hγ w).sugawara 0 0
  have h2 := (hγ w).2.2.1 0
  rw [add_zero, neg_zero] at h1
  rw [map_zero, LinearMap.lTensor_sub, LinearMap.sub_apply, ← h1, h2, LinearMap.lTensor_smul,
    LinearMap.smul_apply, LinearMap.lTensor_id, LinearMap.id_apply, Int.cast_zero, add_zero,
    sub_self]

/-- The conformal weight of the dual of a weight is at most that of the weight. -/
theorem conformalWeight_dual_le (w : D.Label) :
    D.conformalWeight (LabelSet.dual w) ≤ D.conformalWeight w := by
  obtain ⟨u, hu, h⟩ := exists_sugawaraOperator_dual_eq D w
  obtain ⟨d, hd⟩ := exists_eq_conformalWeight_add D hu h
  have hd' : D.conformalWeight w = D.conformalWeight (LabelSet.dual w) + d := by exact_mod_cast hd
  rw [hd']
  exact le_add_of_nonneg_right d.cast_nonneg

variable {D}

/-- **A weight and its dual have the same conformal weight.** -/
theorem LevelData.conformalWeight_dual (x : D.Label) :
    D.conformalWeight (LabelSet.dual x) = D.conformalWeight x := by
  refine (conformalWeight_dual_le D x).antisymm ?_
  have h := conformalWeight_dual_le D (LabelSet.dual x)
  rwa [LabelSet.dual_dual] at h

end LevelVacua

end
