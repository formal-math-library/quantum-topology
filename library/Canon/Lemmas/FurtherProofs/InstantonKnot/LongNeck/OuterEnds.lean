/-
The outer ends of a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Before
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FreeEnds

/-!
# Outer ends

Some of the ends of two four-manifolds are joined in a long neck.  The others are the ends of the
whole manifold.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_hasOuterEnds`: the ends of the whole
  manifold.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [BoundarylessManifold I₁ L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [BoundarylessManifold I₂ R] [T2Space R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

omit [FiniteDimensional ℝ E₁] [BoundarylessManifold I₁ L] [T2Space L] in
/-- Outer ends are not in the neck. -/
private theorem target_subset {δ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    (h : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (hr : 0 < r) (k : κ) :
    (W'.endAt (.inr k)).map.target ⊆ {x | s x < 2 * r} := fun x hx => by
  have h1 : s x = -1 := h.eq_neg_one x fun h1 => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    exact disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl j) (j := .inr k) (by simp)) hj hx
  exact h1.trans_lt (by linarith)

omit [FiniteDimensional ℝ E₁] [BoundarylessManifold I₁ L] [T2Space L] in
/-- The outer ends first. -/
private theorem isEndSystem_elim {δ : η → ℝ} (W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)) :
    IsEndSystem W'.time (Sum.elim (fun k => (W'.toEnd (.inr k)).toEnd)
      fun k => (W'.toEnd (.inl k)).toEnd) := by
  refine Eq.mp (congrArg _ (funext ?_)) W'.swap.isEndSystem
  rintro (k | k) <;> rfl

/-- **The ends of a manifold with a long neck** which do not run through the neck. -/
theorem JoinsEnds.exists_hasOuterEnds (hX : X.JoinsEnds F W' W'') :
    ∃ W : F.Ends (Sum.elim N N') (Sum.elim ε ε'), X.HasOuterEnds W' W'' W := by
  have h1 (k : κ) : (W'.endAt (.inr k)).map.target ⊆ X.left.source :=
    X.isNeckHalf_left.source_eq ▸ target_subset hX.isEndTime_left X.pos k
  have h2 (k : κ') : (W''.endAt (.inr k)).map.target ⊆ X.right.source :=
    X.isNeckHalf_right.source_eq ▸ target_subset hX.isEndTime_right X.pos k
  obtain ⟨σ, hσ⟩ := X.exists_isEndSystem (isEndSystem_elim W') (isEndSystem_elim W'')
    hX.isEndTime_left hX.isEndTime_right h1 h2
  exact ⟨{
    endAt := Sum.rec (fun k =>
      { map := (W'.endAt (.inr k)).map.trans X.left
        mem_source_map := fun p => (and_iff_left_of_imp fun hp =>
          h1 k ((W'.endAt (.inr k)).map.map_source hp)).trans ((W'.endAt (.inr k)).mem_source_map p)
        isIdentification := (W'.endAt (.inr k)).isIdentification.trans hX.isIdentification_left })
      fun k =>
      { map := (W''.endAt (.inr k)).map.trans X.right
        mem_source_map := fun p => (and_iff_left_of_imp fun hp => h2 k
          ((W''.endAt (.inr k)).map.map_source hp)).trans ((W''.endAt (.inr k)).mem_source_map p)
        isIdentification := (W''.endAt (.inr k)).isIdentification.trans hX.isIdentification_right }
    sign_mul_self :=
      Sum.rec (fun k => W'.sign_mul_self (.inr k)) fun k => W''.sign_mul_self (.inr k)
    time := σ
    isEndSystem := Eq.mp (congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) hσ },
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end FurtherProofs.InstantonKnot.LongNeck
