/-
Connections which are glued from connections without time on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedJets
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting

/-!
# Gluing of connections which are constant far out

Let connections on the two halves of a four-orbifold with a long neck be constant and equal on the
neck.  The glued connection is equal to them on the halves, and it is constant far out on the outer
ends.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.glue_constant_left`,
  `FurtherProofs.Orbifold.LongNeck.JoinsEnds.glue_constant_right`: the glued connection on
  the halves.
* `FurtherProofs.Orbifold.LongNeck.HasOuterEnds.glue_mem_constant`: the outer ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L]
  [I₁.Boundaryless] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {a : L → FormSpace} {b : R → FormSpace}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} {C : ℝ}

section Constant

variable (hX : X.JoinsEnds F W' W'') (hC : 4 * C ≤ r)
  (ha : ∀ k t y, C < t → a ((W'.endAt (.inl k)).map (t, y)) = liftForm ((B (.inl k)).1 y))
  (hb : ∀ k t y, C < -t → b ((W''.endAt (.inl k)).map (t, y)) = liftForm ((B' (.inl k)).1 y))
  (hB : ∀ k, B (.inl k) = B' (.inl k))
include hX hC ha hb hB

omit [I.Boundaryless] [I₂.Boundaryless] in
/-- Connections which are constant on the neck agree there. -/
private theorem JoinsEnds.apply_eq {p : L} (h0 : r / 4 < s p) (hp : s p < 7 / 4 * r) :
    b (X.right.symm (X.left p)) = a p := by
  have hr := X.pos
  obtain ⟨k, t, z, ht, rfl, h1, h2⟩ := hX.exists_map_eq (x := p) (by linarith) (by linarith)
  rw [h2]
  refine (hb k (t - (2 * r + 6)) z (by linarith)).trans (Eq.trans ?_ (ha k t z (by linarith)).symm)
  exact congrArg (fun c : {B // (K k).term.IsCritical B} => liftForm (c.1 z)) (hB k).symm

omit [I.Boundaryless] [I₂.Boundaryless] in
/-- **Connections which are constant on the neck** are glued without a change on the left half. -/
theorem JoinsEnds.glue_constant_left {p : L} (hp : s p < 7 / 4 * r) :
    X.glue a b (X.left p) = a p := by
  have hr := X.pos
  have h1 := X.left_symm_left (x := p) (by linarith)
  rcases le_or_gt (s p) (r / 2) with h0 | h0
  · rw [X.glue_eq a b, h1]
    rw [X.isNeckHalf_left.apply_eq p (by linarith)]
    linarith
  · have h2 := X.glue_sub a b (X.left p)
    rwa [h1, hX.apply_eq hC ha hb hB (by linarith) hp, sub_self, smul_zero, sub_eq_zero] at h2

omit [I.Boundaryless] [I₂.Boundaryless] in
/-- **Connections which are constant on the neck** are glued without a change on the right half. -/
theorem JoinsEnds.glue_constant_right {p : R} (hp : s' p < 7 / 4 * r) :
    X.glue a b (X.right p) = b p := by
  have hr := X.pos
  have h1 : -X.time (X.right p) = s' p - r := X.isNeckHalf_right.apply_eq p (by linarith)
  have h2 : X.right.symm (X.right p) = p := X.swap.left_symm_left (by linarith)
  rcases le_or_gt (s' p) (r / 2) with h0 | h0
  · rw [← X.swap_glue, X.swap.glue_eq b a (show -X.time (X.right p) ≤ _ by linarith)]
    exact congrArg b h2
  · obtain ⟨h3, h4⟩ := X.apply_left_symm (y := X.right p) (by linarith)
    have h5 := hX.glue_constant_left hC ha hb hB (p := X.left.symm (X.right p)) (by linarith)
    rwa [← hX.apply_eq hC ha hb hB (by linarith) (by linarith), X.left.right_inv h3, h2] at h5

end Constant

/-- **The glued connection** is constant far out on the outer ends. -/
theorem HasOuterEnds.glue_mem_constant (hW : X.HasOuterEnds W' W'' W)
    (hX : X.JoinsEnds F W' W'') (ha : a ∈ W'.constant B) (hb : b ∈ W''.constant B') :
    X.glue a b ∈ W.constant (outerLimits B B') := by
  have hr := X.pos
  obtain ⟨ha, c, hc⟩ := ha
  obtain ⟨hb, d, hd⟩ := hb
  refine ⟨X.isConnection_glue hX.isIdentification_left hX.isIdentification_right ha hb,
    max 0 (max c d), ?_⟩
  rintro (k | k) t y ht <;> simp only [max_lt_iff] at ht
  · have h1 : s ((W'.endAt (.inr k)).map (t, y)) = -1 := hX.isEndTime_left.apply_inr k ht.1
    have h2 : s ((W'.endAt (.inr k)).map (t, y)) < 2 * r := h1.trans_lt (by linarith)
    refine (congrArg _ (hW.apply_left k (t, y) ht.1)).trans ((X.glue_eq a b ?_).trans
      ((congrArg a (X.left_symm_left h2)).trans (hc (.inr k) t y ht.2.1)))
    exact (X.isNeckHalf_left.apply_eq _ h2).trans_le
      ((sub_le_sub_right h1.le r).trans (by linarith))
  · have h1 : s' ((W''.endAt (.inr k)).map (t, y)) = -1 := hX.isEndTime_right.apply_inr k ht.1
    have h2 : s' ((W''.endAt (.inr k)).map (t, y)) < 2 * r := h1.trans_lt (by linarith)
    refine (congrArg _ (hW.apply_right k (t, y) ht.1)).trans
      ((congrFun (X.swap_glue a b) _).symm.trans ((X.swap.glue_eq b a ?_).trans
        ((congrArg b (X.swap.left_symm_left h2)).trans (hd (.inr k) t y ht.2.2))))
    exact (X.isNeckHalf_right.apply_eq _ h2).trans_le
      ((sub_le_sub_right h1.le r).trans (by linarith))

end FurtherProofs.Orbifold.LongNeck
