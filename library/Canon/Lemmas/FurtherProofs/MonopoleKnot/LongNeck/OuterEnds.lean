/-
The outer ends of a four-manifold with a long neck and a spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FreeEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic

/-!
# Outer ends

Some of the ends of two four-manifolds are joined in a long neck.  The others are the ends of the
whole manifold.

## Main result

* `FurtherProofs.MonopoleKnot.IsNeckOf.exists_hasOuterEnds`: the ends of the whole manifold.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [BoundarylessManifold I' L] [T2Space L]
  {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] [BoundarylessManifold I'' R]
  [T2Space R] {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

omit [BoundarylessManifold I' L] [T2Space L] in
/-- The ends of a half, the outer ones first. -/
private theorem isEndSystem_elim (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) :
    IsEndSystem W'.time (Sum.elim (fun k => (W'.toEnd (.inr k)).toMetricEnd)
      fun k => (W'.toEnd (.inl k)).toMetricEnd) := by
  convert W'.isEndSystem.comp (Equiv.sumComm κ K).bijective using 2 with k
  rcases k with k | k <;> rfl

omit [BoundarylessManifold I' L] [T2Space L] in
/-- Outer ends are not in the neck. -/
private theorem target_subset {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
    (h : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (hr : 0 < r) (k : κ) :
    (W'.map (.inr k)).target ⊆ {x | s x < 2 * r} := fun x hx => by
  have h1 : s x = -1 := h.eq_neg_one x fun h1 => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    exact disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl j) (j := .inr k) (by simp)) hj hx
  exact h1.trans_lt (by linarith)

/-- **The ends of a manifold with a long neck** which do not run through the neck. -/
theorem IsNeckOf.exists_hasOuterEnds {X : LongNeck T' s T'' s' T r}
    {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
    (hX : IsNeckOf X S W' W'') :
    ∃ W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂), HasOuterEnds X W' W'' W := by
  have h1 (k : κ) : (W'.map (.inr k)).target ⊆ X.left.source :=
    X.isNeckHalf_left.source_eq ▸ target_subset hX.isEndTime_left X.pos k
  have h2 (k : κ') : (W''.map (.inr k)).target ⊆ X.right.source :=
    X.isNeckHalf_right.source_eq ▸ target_subset hX.isEndTime_right X.pos k
  obtain ⟨σ, hσ⟩ := X.exists_isEndSystem (isEndSystem_elim W') (isEndSystem_elim W'')
    hX.isEndTime_left hX.isEndTime_right h1 h2
  exact ⟨{
    sign_mul_self
      | .inl k => W'.sign_mul_self (.inr k)
      | .inr k => W''.sign_mul_self (.inr k)
    map
      | .inl k => (W'.map (.inr k)).trans X.left
      | .inr k => (W''.map (.inr k)).trans X.right
    mem_source_map
      | .inl k => fun p => (and_iff_left_of_imp fun hp =>
          h1 k ((W'.map (.inr k)).map_source hp)).trans (W'.mem_source_map (.inr k) p)
      | .inr k => fun p => (and_iff_left_of_imp fun hp =>
          h2 k ((W''.map (.inr k)).map_source hp)).trans (W''.mem_source_map (.inr k) p)
    isIdentification
      | .inl k => ((W'.isIdentification_plus (.inr k)).trans
          hX.isIdentification_plus_left).toIsIdentification
      | .inr k => ((W''.isIdentification_plus (.inr k)).trans
          hX.isIdentification_plus_right).toIsIdentification
    time := σ
    isEndSystem := by
      convert hσ using 2 with k
      rcases k with k | k <;> rfl
    isIdentification_plus
      | .inl k => (W'.isIdentification_plus (.inr k)).trans hX.isIdentification_plus_left
      | .inr k => (W''.isIdentification_plus (.inr k)).trans hX.isIdentification_plus_right
    isIdentification_minus
      | .inl k => (W'.isIdentification_minus (.inr k)).trans hX.isIdentification_minus_left
      | .inr k => (W''.isIdentification_minus (.inr k)).trans hX.isIdentification_minus_right },
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end FurtherProofs.MonopoleKnot
