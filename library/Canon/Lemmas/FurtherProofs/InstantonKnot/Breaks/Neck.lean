/-
Connections on the halves of a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined

/-!
# Solutions on the halves of a long neck

Some of the ends of two four-manifolds are joined in a long neck.  A solution of the glued problem
is on each half a connection which solves the equation there until the end of the neck.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds X F W' W''`: the ends `.inl k` of `W'` and `W''`
  are joined in the neck.
* `FurtherProofs.InstantonKnot.LongNeck.HasOuterEnds X W' W'' W`: the other ends are the ends `W`.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.exists_isConnection_left`: a connection on the left half.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfProblem.equation_eq`: its equation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} (X : LongNeck T' s T'' s' T r)
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The outgoing ends `.inl k` of `W'` are joined to the incoming ends `.inl k` of `W''` in the neck
`X` of a manifold with the bundle `F`. -/
structure JoinsEnds (F : QuaternionBundle T) (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) : Prop where
  isIdentification_left : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left
  isIdentification_right : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right
  isEndTime_left : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s
  isEndTime_right : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s'
  apply_neck (k : η) (t : ℝ) (y : (K k).Slice) : t ∈ Ioo 3 (2 * r + 3) →
    X.left ((W'.endAt (.inl k)).map (t, y)) =
      X.right ((W''.endAt (.inl k)).map (t - (2 * r + 6), y))

/-- The ends `W` of a manifold with the neck `X` are the ends `.inr k` of its halves. -/
structure HasOuterEnds (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) : Prop where
  apply_left (k : κ) (p : ℝ × (N k).Slice) : 0 < ε k * p.1 →
    (W.endAt (.inl k)).map p = X.left ((W'.endAt (.inr k)).map p)
  apply_right (k : κ') (p : ℝ × (N' k).Slice) : 0 < ε' k * p.1 →
    (W.endAt (.inr k)).map p = X.right ((W''.endAt (.inr k)).map p)

end Ends

variable {X} {A : M → FormSpace}

/-- **The part of a connection on the left half**, up to the end of the neck. -/
theorem exists_isConnection_left [CompleteSpace E] [FiniteDimensional ℝ E₁] [T2Space L]
    [SigmaCompactSpace L] (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hA : F.IsConnection A) {b : ℝ} (hb : b < 2 * r) :
    ∃ B, F'.IsConnection B ∧ ∀ x, s x ≤ b → B =ᶠ[𝓝 x] A ∘ X.left :=
  QuaternionBundle.exists_isConnection_comp hX hA
    (isClosed_le X.isNeckTime_left.contMDiff.continuous continuous_const) fun x hx => by
      rw [X.isNeckHalf_left.source_eq]
      exact (show s x ≤ b from hx).trans_lt hb

variable {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
  [BoundarylessManifold I M] [BoundarylessManifold I₁ L] {P : Problem F.theory Λ Φ}
  {P' : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}

/-- **The equation on the left half.** -/
theorem IsHalfProblem.equation_eq (h : X.IsHalfProblem P P' π ϖ) (l : Λ) (hA : F.IsConnection A)
    {B : L → FormSpace} (hB : F'.IsConnection B) {b : ℝ} (h0 : 0 < b) (hb : b ≤ 2 * r)
    (hAB : ∀ x, s x < b → B x = A (X.left x)) {x : L} (hx : s x < b) :
    P'.equation (π l, B) x = P.equation (l, A) (X.left x) := by
  have hs : Continuous s := X.isNeckTime_left.contMDiff.continuous
  have hj (y : L) : y ∈ X.left.source ↔ s y < 2 * r := by rw [X.isNeckHalf_left.source_eq]; rfl
  refine congrArg₂ (· + ·) ?_ ?_
  · refine QuaternionBundle.equation_comp h.isIdentification (fun y hy => ?_)
      ((hj x).2 (hx.trans_le hb)) (hA.1.isSmoothAt _) ?_
    · exact h.metric_eq l ((hj y).1 hy)
    · filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hx] with y hy using (hAB y hy).symm
  · refine (h.term_eq l hA hB (hx.trans_le hb) fun y hy => (hAB y ?_).symm).symm
    exact (le_max_right 0 (s y)).trans_lt (hy.trans_lt (max_lt h0 hx))

end FurtherProofs.InstantonKnot.LongNeck
