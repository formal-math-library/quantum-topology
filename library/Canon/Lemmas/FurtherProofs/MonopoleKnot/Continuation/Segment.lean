/-
Segments between families of monopole equations over the same ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Families

/-!
# Segments between families over given ends

Two families of monopole equations over the same ends are joined linearly if their metric is that of
the four-manifold, and if one of them has no perturbations on inner necks.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.exists_segment`
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : S.Family Λ} {P' : S.Family Λ'}

/-- **Segments to families without perturbations on inner necks.**  The perturbations of slices on
the segment are those of the first family. -/
theorem exists_segment (h : P.IsOver W) (h' : P'.IsOver W)
    (hP' : ∀ m, ∃ k, P'.neckTerm m = W.endTerm k) (l : Λ) (l' : Λ') :
    ∃ R : S.Family ℝ, R.IsOver W ∧ (∀ m, ∃ m', R.neckTerm m = P.neckTerm m') ∧
      (∀ s, R.metric s = 1) ∧
        ∀ s v x, R.term s v x = (1 - s) • P.term l v x + s • P'.term l' v x := by
  classical
  let R : S.Family ℝ :=
    { metric := fun _ => 1
      isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
      core := ⋃ m ∈ {m | (P.neckTerm m).IsInner}, (P.neckTerm m).support
      isCompact_core := (toFinite _).isCompact_biUnion fun m hm => hm.isCompact_support
      metric_eq_one := fun _ _ _ => rfl
      form := fun _ => 0
      contMDiffOn_form := fun k => contMDiffOn_const.congr fun z _ =>
        map_zero (S.targets.turn k z.2)
      isForm := fun _ _ => ⟨rfl, rfl⟩
      form_eq_zero := fun _ _ _ => rfl
      Index := P.Index
      neckTerm := P.neckTerm
      coefficient := fun m s =>
        if ∃ k, P.neckTerm m = W.endTerm k then 1 else (1 - s) * P.coefficient m l
      contDiff_coefficient := fun m => by
        split_ifs
        exacts [contDiff_const, (contDiff_const.sub contDiff_id).mul contDiff_const]
      support_subset := fun m => by
        by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
        · exact .inr fun s s' => by simp [hm]
        · exact .inl fun x hx => mem_biUnion (h.isInner m (not_exists.1 hm)) hx
      isSeparated := fun _ _ => .inl (.of_forall fun _ => rfl) }
  have hR : R.IsOver W := ⟨fun _ _ => .one, fun k => by
    obtain ⟨m, hm, -⟩ := h.exists_endTerm k
    exact ⟨m, hm, funext fun _ => if_pos ⟨k, hm⟩⟩, h.isInner, h.disjoint⟩
  have h1 (m : P.Index) (s : ℝ) :
      R.coefficient m s = (1 - s) * P.coefficient m l + s * R.coefficient m 1 := by
    by_cases hm : ∃ k, P.neckTerm m = W.endTerm k
    · obtain ⟨k, hk⟩ := hm
      have h2 : P.coefficient m l = 1 := congrFun (h.coefficient_eq_one hk) l
      have h3 (s : ℝ) : R.coefficient m s = 1 := if_pos ⟨k, hk⟩
      rw [h3, h3, h2]
      ring
    · have h3 (s : ℝ) : R.coefficient m s = (1 - s) * P.coefficient m l := if_neg hm
      rw [h3, h3]
      ring
  have h2 (v : M → PairSpace) (x : M) := hR.term_eq (l := 1) (fun m hm =>
    (if_neg (not_exists.2 hm)).trans (by simp)) v x
  refine ⟨(R.addForm (b := fun s => 1 - s) (by fun_prop) (P.isForm_form l)).addForm
    (b := fun s => s) contDiff_id (P'.isForm_form l'), ⟨hR.posDef, hR.exists_endTerm, hR.isInner,
      hR.disjoint⟩, fun m => ⟨m, rfl⟩, fun _ => rfl, fun s v x => ?_⟩
  rw [addForm_term, addForm_term, h'.term_eq fun m hm => absurd (hP' m) (not_exists.2 hm)]
  have h3 : ∑ᶠ k, (W.endTerm k).term (W.endTerm k).weight v x =
      ∑ m, R.coefficient m 1 • (P.neckTerm m).term (P.neckTerm m).weight v x :=
    (zero_add _).symm.trans ((h2 v x).symm.trans (zero_add _))
  have h4 : R.term s v x = ∑ m, R.coefficient m s • (P.neckTerm m).term (P.neckTerm m).weight v x :=
    zero_add _
  rw [h3, h4]
  simp only [h1 _ s, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, term]
  module

end FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver
