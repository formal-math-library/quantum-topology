/-
The ends of four-manifolds with a proper time and a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedEnds

/-!
# The ends of four-manifolds with a proper time

An oriented four-manifold with a proper time is a cylinder over a closed three-manifold far out.  If
this consists of slices, for early times and in another way for late times, and if a line does not
depend on the time far out, then the four-manifold with the line has ends over the slices.

## Main results

* `FurtherProofs.InstantonKnot.IsDivision.elim_noSlice`,
  `FurtherProofs.InstantonKnot.IsDivision.noSlice_elim`: slices on one side of a cut.
* `FurtherProofs.InstantonKnot.IsTimed.exists_isLineSpace`: the ends.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y M : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]
  {o : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
  {i : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ} {b : ℝ}

/-- An empty family of slices may be added after the others. -/
theorem IsDivision.elim_noSlice {ι : Type} {N : ι → FloerSlice} {a : ∀ i, (N i).Space → Y}
    (h : IsDivision o a) : IsDivision (N := Sum.elim N noSlice) o
      (Sum.rec a fun k => k.elim : ∀ i, (Sum.elim N noSlice i).Space → Y) where
  isLocalDiffeomorph := Sum.rec h.isLocalDiffeomorph fun k => k.elim
  preserves := Sum.rec h.preserves fun k => k.elim
  bijective := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, y⟩ hij
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, y⟩ hij
        rfl
      all_goals first | exact i.elim | exact j.elim
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 y
      exact ⟨⟨.inl i, x⟩, rfl⟩

/-- An empty family of slices may be added before the others. -/
theorem IsDivision.noSlice_elim {ι : Type} {N : ι → FloerSlice} {a : ∀ i, (N i).Space → Y}
    (h : IsDivision o a) : IsDivision (N := Sum.elim noSlice N) o
      (Sum.rec (fun k => k.elim) a : ∀ i, (Sum.elim noSlice N i).Space → Y) where
  isLocalDiffeomorph := Sum.rec (fun k => k.elim) h.isLocalDiffeomorph
  preserves := Sum.rec (fun k => k.elim) h.preserves
  bijective := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨i | i, x⟩ ⟨j | j, y⟩ hij
      · exact i.elim
      · exact i.elim
      · exact j.elim
      · obtain ⟨⟩ := @h.bijective.1 ⟨i, x⟩ ⟨j, y⟩ hij
        rfl
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.bijective.2 y
      exact ⟨⟨.inr i, x⟩, rfl⟩

/-- **The ends of a manifold with a proper time** and a line which does not depend on the time far
out. -/
theorem IsTimed.exists_isLineSpace (h : IsTimed o oM i t b) (hb : 0 ≤ b) {ι κ : Type}
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {a : ∀ i, (N i).Space → Y}
    {a' : ∀ k, (N' k).Space → Y} (ha : IsDivision o a) (ha' : IsDivision o a')
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} (hT : T.IsOriented oM)
    {P : M → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) P)
    {L : Y → Matrix (Fin 2) (Fin 2) ℂ} (hL : ∀ p, b < |p.1| → P (i p) = L p.2)
    (hN : ∀ i, (N i).bundle.IsOfLine fun x => L (a i x))
    (hN' : ∀ k, (N' k).bundle.IsOfLine fun x => L (a' k x)) :
    ∃ (e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M)
      (e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M), IsLineSpace T P e e' ∧
        (∀ j p, e j p = i (p.1 - b, a j p.2)) ∧ ∀ k p, e' k p = i (p.1 + b, a' k p.2) := by
  have hlt (r x : ℝ) : r < -1 * x ↔ x < -r := by rw [neg_one_mul, lt_neg]
  have hle (r x : ℝ) : r ≤ -1 * x ↔ x ≤ -r := by rw [neg_one_mul, le_neg]
  obtain ⟨e, he, hs, hd, hU⟩ := h.exists_ends (ε := -1) (by norm_num) 0 (fun j => (N j).isOriented)
    ha.isLocalDiffeomorph ha.preserves ha.bijective hT
  obtain ⟨e', he', hs', hd', hU'⟩ := h.exists_ends (ε := 1) (by norm_num) 0
    (fun k => (N' k).isOriented) ha'.isLocalDiffeomorph ha'.preserves ha'.bijective hT
  simp only [hlt, hle, neg_zero, add_zero] at hs hU
  simp only [neg_one_mul, add_zero, ← sub_eq_add_neg] at he
  simp only [one_mul, neg_zero, add_zero] at he' hs' hU'
  have hA : ⋃ j, (e j).target = {z | t z < -b} := by
    simp only [← (e _).image_source_eq_target, (hs _).1]
    simpa using hU 0 le_rfl
  have hA' : ⋃ k, (e' k).target = {z | b < t z} := by
    simp only [← (e' _).image_source_eq_target, (hs' _).1]
    simpa using hU' 0 le_rfl
  have hAA (j : ι) (k : κ) : Disjoint (e j).target (e' k).target :=
    (disjoint_left.2 fun z (hz : t z < -b) (hz' : b < t z) => by linarith).mono
      ((subset_iUnion _ j).trans hA.le) ((subset_iUnion _ k).trans hA'.le)
  refine ⟨e, e', ⟨hP, fun j => (hs j).1, fun k => (hs' k).1,
    fun j => ⟨(hs j).2.1, _, hN j, fun p hp => ?_⟩,
    fun k => ⟨(hs' k).2.1, _, hN' k, fun p hp => ?_⟩, fun j => (hs j).2.2 1 one_pos,
    fun k => (hs' k).2.2 1 one_pos, ?_, fun r hr => ?_, fun x => ?_⟩, he, he'⟩
  · have hp : p.1 < 0 := (hs j).1.le hp
    rw [he]
    exact hL _ (lt_abs.2 (.inr (by linarith)))
  · have hp : 0 < p.1 := (hs' k).1.le hp
    rw [he']
    exact hL _ (lt_abs.2 (.inl (by linarith)))
  · rintro (j | k) (j' | k') hne
    · exact hd (ne_of_apply_ne _ hne)
    · exact hAA j k'
    · exact (hAA j' k).symm
    · exact hd' (ne_of_apply_ne _ hne)
  · rw [hU r hr, hU' r hr]
    refine (congrArg IsCompact (Set.ext fun z => ?_)).mp (h.isCompact_time (-(b + r)) (b + r))
    simp
  · obtain ⟨z, hz, h4⟩ := h.exists_mem_connectedComponent x b
    refine ⟨z, hz, ?_⟩
    rcases lt_abs.1 h4 with h4 | h4
    · exact .inr (mem_iUnion.1 (hA'.ge h4))
    · exact .inl (mem_iUnion.1 (hA.ge (lt_neg_of_lt_neg h4)))

end FurtherProofs.InstantonKnot
