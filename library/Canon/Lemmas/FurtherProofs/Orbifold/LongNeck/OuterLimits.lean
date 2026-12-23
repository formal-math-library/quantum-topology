/-
Limits at the outer ends of a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Limits at the outer ends

Connections near one which is glued from connections on the halves of a long neck have the limits of
these at the outer ends.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.outerLimits B B'`: the limits at the outer ends.

## Main result

* `FurtherProofs.Orbifold.LongNeck.HasOuterEnds.mem_near`: connections near a glued one.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}

section Near

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a a₁ : L → V} {b b₁ : R → V}

omit [I₂.Boundaryless] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] in
/-- The part of a glued section on the left half. -/
private theorem memLp_weight_smul [T2Space M]
    (X : LongNeck T' s T'' s' T r) {p : ℝ≥0∞} {f : L → V} (hf : MemLp f p T'.volume) :
    MemLp (fun y => X.weight y • f (X.left.symm y)) p T.volume := by
  have h1 := X.isNeckHalf_left.toIsIdentification.symm.memLp_indicator_comp hf
  have h2 : (fun y => X.weight y • f (X.left.symm y)) =
      fun y => X.weight y • X.left.symm.source.indicator (f ∘ X.left.symm) y := funext fun y => by
    by_cases hy : y ∈ X.left.target
    · rw [indicator_of_mem (show y ∈ X.left.symm.source from hy), Function.comp_apply]
    · rw [X.isNeckHalf_left.target_eq, mem_ofPred_eq, not_lt] at hy
      rw [X.weight_eq_zero (by linarith [X.pos]), zero_smul, zero_smul]
  rw [h2]
  refine h1.of_le (X.contMDiff_weight.continuous.aestronglyMeasurable.smul h1.1)
    (ae_of_all _ fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (X.weight_nonneg y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (X.weight_le_one y)

/-- **Sections glued from near sections** are near. -/
theorem isNear_glue [T2Space M]
    (X : LongNeck T' s T'' s' T r) (ha : T'.IsNear a a₁) (hb : T''.IsNear b b₁) :
    T.IsNear (X.glue a b) (X.glue a₁ b₁) := by
  have h1 (y : M) : X.glue a b y - X.glue a₁ b₁ y = X.weight y • (a - a₁) (X.left.symm y) +
      X.swap.weight y • (b - b₁) (X.right.symm y) := by
    simp only [glue, Pi.sub_apply]
    module
  obtain ⟨C, hC⟩ := ha.exists_norm_le
  obtain ⟨D, hD⟩ := hb.exists_norm_le
  refine ⟨?_, C + D, fun y => ?_⟩
  · simp only [h1]
    exact (X.memLp_weight_smul ha.memLp_two).add (X.swap.memLp_weight_smul hb.memLp_two)
  · rw [h1]
    refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _ y)]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (X.weight_le_one y)).trans (hC _)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (X.swap.weight_le_one y)).trans (hD _)

end Near

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {A : M → FormSpace} {a : L → FormSpace}
  {b : R → FormSpace}

/-- The limits `B` of a connection on the left half and `B'` of one on the right half, as limits at
the outer ends of the whole. -/
def outerLimits (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
    (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}) :
    ∀ k, {B // (Sum.elim N N' k).term.IsCritical B}
  | .inl k => B (.inr k)
  | .inr k => B' (.inr k)

omit [I₁.Boundaryless] [J.Boundaryless] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] in
/-- The time of the neck on the outer ends. -/
theorem neckTime_outer {δ : η → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) {k : κ} {t : ℝ} {y : (N k).Slice}
    (ht : 0 < ε k * t) : s ((W'.endAt (.inr k)).map (t, y)) = -1 := hs.eq_neg_one _ fun h1 => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  exact disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl j) (j := .inr k) (by simp)) hj
    ((W'.endAt (.inr k)).map.map_source (((W'.endAt (.inr k)).mem_source_map (t, y)).2 ht))

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] in
/-- The glued section on the outer ends of the left half. -/
private theorem glue_left {V : Type*} [AddCommGroup V] [Module ℝ V] (X : LongNeck T' s T'' s' T r)
    {δ : η → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (f : L → V) (g : R → V) {k : κ} {t : ℝ}
    {y : (N k).Slice} (ht : 0 < ε k * t) :
    X.glue f g (X.left ((W'.endAt (.inr k)).map (t, y))) = f ((W'.endAt (.inr k)).map (t, y)) := by
  have h1 := neckTime_outer hs (y := y) ht
  have h2 : s ((W'.endAt (.inr k)).map (t, y)) < 2 * r := h1.trans_lt (by linarith [X.pos])
  rw [X.glue_eq f g (by rw [X.isNeckHalf_left.apply_eq _ h2, h1]; linarith [X.pos]),
    X.left.left_inv (by rw [X.isNeckHalf_left.source_eq]; exact h2)]

omit [J.Boundaryless] in
/-- **Connections near a glued connection** have the same limits at the outer ends. -/
theorem HasOuterEnds.mem_near [T2Space M]
    (hW : X.HasOuterEnds W' W'' W) (hX : X.JoinsEnds F W' W'')
    {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (ha : a ∈ W'.near B)
    (hb : b ∈ W''.near B') (hA : T.IsNear A (X.glue a b)) : A ∈ W.near (outerLimits B B') := by
  obtain ⟨a₁, c, ha₁, h1, h2⟩ := ha
  obtain ⟨b₁, d, hb₁, h3, h4⟩ := hb
  refine ⟨X.glue a₁ b₁, max 0 (max c d), X.isConnection_glue hX.isIdentification_left
    hX.isIdentification_right ha₁ hb₁, hA.trans (X.isNear_glue h1 h3), ?_⟩
  rintro (k | k) t y ht <;> simp only [max_lt_iff] at ht
  · exact (congrArg _ (hW.apply_left k (t, y) ht.1)).trans
      ((glue_left X hX.isEndTime_left a₁ b₁ ht.1).trans (h2 (.inr k) t y ht.2.1))
  · refine (congrArg _ (hW.apply_right k (t, y) ht.1)).trans ?_
    rw [← X.swap_glue]
    exact (glue_left X.swap hX.isEndTime_right b₁ a₁ ht.1).trans (h4 (.inr k) t y ht.2.2)

end FurtherProofs.Orbifold.LongNeck
