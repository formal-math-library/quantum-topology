/-
Signs of moving classes of operators over longer and longer necks.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable

/-!
# Limits of operators of finite rank over the pieces

* `FurtherProofs.InstantonKnot.IsExhausting.isSplitting_of_mem_approximable`: limits of operators
  of finite rank over the pieces are glued to operators which split.
-/

open Filter Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι Z : Type*} [TopologicalSpace Z] {l : Filter ι} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ E' F' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **Limits of operators of finite rank** over the pieces are glued to operators which split. -/
theorem IsExhausting.isSplitting_of_mem_approximable {P : ∀ i, Pieces (E i) (F i) E' F'}
    (hP : IsExhausting l P) {C : E' →L[ℝ] F'} (hC : C ∈ approximable E' F') :
    IsSplitting l P (fun i => (P i).glueF ∘L C ∘L (P i).cut) C := fun ε hε => by
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  filter_upwards [hc, hP.eventually_norm_cutF_le hC (div_pos hε hc0),
    hP.eventually_norm_cut_le hC (div_pos hε hc0)] with i hi h1 h2
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [norm_sub_rev]
    refine (h1 _).trans ((mul_le_mul_of_nonneg_left (hi.norm_cut u) (by positivity)).trans_eq ?_)
    field_simp
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub]
    refine (hi.norm_glueF _).trans ((mul_le_mul_of_nonneg_left (h2 v) hc0.le).trans_eq ?_)
    field_simp

end FurtherProofs.InstantonKnot
