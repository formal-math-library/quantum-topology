/-
Joined data on a neck which becomes longer.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Along
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LengthenedData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NestedNecks

/-!
# Joined data on longer necks

A metric and a perturbation on a four-orbifold are joined from those on the halves of a neck, except
that the metric makes the neck longer. Then they are joined in the longer neck.

## Main result

* `FurtherProofs.Orbifold.LongNeck.IsJoinedTimes.isJoinedAt_lengthened`: the joined data.
-/

open FurtherProofs.InstantonKnot (Slab)

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L]
  [MeasurableSpace L] [BorelSpace L] [T2Space L] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I R] [MeasurableSpace R] [BorelSpace R] [T2Space R] {T : MetricFrame I M 4}
  {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s : L → ℝ} {s' : R → ℝ} {r a c : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {η κ κ' : Type} [Finite η] [Finite κ] [Finite κ'] {K : η → SliceDatum J}
  [∀ k, ConnectedSpace (K k).Slice] {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {hX : X.JoinsEnds F W' W''}
  {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] {P : Family F Λ} {l : Λ} {P' : Family F' Λ'} {l' : Λ'} {P'' : Family F'' Λ''}
  {l'' : Λ''}

/-- **Data on a longer neck.**  If data are joined in a neck and then the neck becomes longer, they
are joined in the longer neck. -/
theorem IsJoinedTimes.isJoinedAt_lengthened (ha : 0 ≤ a)
    (h : X.IsJoinedTimes (X.longer S a) P l P' l' P'' l'') (hc : 0 < c) (hr : c + 2 ≤ r)
    (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r) (hP' : P'.IsCylindricalAfter W' c)
    (hP'' : P''.IsCylindricalAfter W'' c) :
    (hX.lengthened S ha).IsJoinedAt (hX.longerFrames hW S ha P) l P' l' P'' l'' := by
  obtain ⟨q, hq, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hq.isHalfAt hX hW hP' hP'' hc hr
  have h5 (y : M) : (P.metric l).toFun y = (X.longer S a).toFun y * (q.metric ()).toFun y :=
    congrArg (fun G => G.toFun y) h1
  exact ⟨c, hc.le, by linarith,
    h3.lengthened_left hX S ha hc.le hS (by linarith) h5 h2 _ _
      (fun x hx => hP'.metric_eq_one (not_le.1 fun h => (hX.isEndTime_left.lt_of_lt (hc.trans hx)
        (by linarith)).false))
      fun k A hA t y ht => hP'.term_map hA hc.le ht y,
    h4.lengthened_right hX S ha hc.le hS (by linarith) h5 h2 _ _
      (fun x hx => hP''.metric_eq_one (not_le.1 fun h => (hX.isEndTime_right.lt_of_lt
        (hc.trans hx) (by linarith)).false))
      fun k A hA t y ht => hP''.term_map hA hc.le ht y⟩

end FurtherProofs.Orbifold.LongNeck
