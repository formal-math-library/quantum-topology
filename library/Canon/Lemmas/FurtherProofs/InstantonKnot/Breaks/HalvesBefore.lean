/-
The halves of solutions on a four-manifold with a long neck up to given times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Partial
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedData

/-!
# Halves up to given times

A four-manifold with a long neck is cut at a time on the neck.  Before given times on the other ends
the charge of a connection is the sum of those of its halves, and so are the energies on these ends.
If the connection solves the equations there, so do the halves up to the cut.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.equation_eq`: the equation on a half.
* `FurtherProofs.InstantonKnot.LongNeck.equation_left_eq_zero`: solutions.
* `FurtherProofs.InstantonKnot.LongNeck.lintegral_before_le`: the energy on the other ends.
* `FurtherProofs.InstantonKnot.LongNeck.chargeBefore_eq_add`: the charge.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {A : M → FormSpace} {B : L → FormSpace}

namespace LongNeck

section Half

variable {σ σ' : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => σ') ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
  (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s')
  (hW : ∀ (k : κ) (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
    (W.endAt (.inl k)).map p = X.left ((W'.endAt (.inr k)).map p))
  (hW' : ∀ (k : κ') (p : ℝ × (N' k).Slice), 0 < ε' k * p.1 →
    (W.endAt (.inr k)).map p = X.right ((W''.endAt (.inr k)).map p))
  {a : η → ℝ} {t : κ → ℝ} {t' : κ' → ℝ} (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, 0 ≤ t' k)

include hs hs' hW hW' ht ht' in
/-- The part of the left half before given times. -/
private theorem left_mem_before_of_mem {c : ℝ} (hc : 0 ≤ c) (hr : c < 2 * r) (ha : ∀ k, 0 ≤ a k)
    (ha' : ∀ k, a k < 2 * r - c + 3) {x : L} (hx : x ∈ W'.before (Sum.elim a t)) :
    s x < 2 * r - c ∧ X.left x ∈ W.before (Sum.elim t t') := by
  have h0 : ∀ k, 0 ≤ Sum.elim a t k := Sum.forall.2 ⟨ha, ht⟩
  have h1 := lt_of_mem_before hs (r := r - c / 2) (by linarith) (fun k => by linarith [ha' k]) h0 hx
  exact ⟨by linarith, (left_mem_before hs hs' hW hW' ht ht' (by linarith)).2
    (Sum.forall.1 (Ends.mem_before.1 hx)).2⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I L] (hI : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
  (hA : F.IsConnection A) (hAB : ∀ x, s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left)

include hI in
/-- **The equation on the left half**, where the data are those of this half. -/
theorem IsHalfAt.equation_eq {c : ℝ} {P : Family F Unit} {P' : Family F' Unit}
    (h : X.IsHalfAt c P () P' ()) (hA : F.IsConnection A) (hB : F'.IsConnection B)
    (hAB : ∀ x, s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left) (hc : 1 ≤ c) (hr : c < r) {x : L}
    (hx : s x < 2 * r - c) : (P'.problem fun _ _ => ()).equation ((), B) x =
      (P.problem fun _ _ => ()).equation ((), A) (X.left x) := by
  have h1 : IsOpen {x | s x < 2 * r - c} :=
    isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const
  refine congrArg₂ (· + ·) ?_ (h.term_eq hA hB hx fun y hy => ?_).symm
  · exact equation_comp (j := X.left.restrOpen _ h1) (hI.restrOpen h1)
      (fun y hy => h.metric_eq hy.2) ⟨X.isNeckHalf_left.source_eq.ge (hx.trans (by linarith)), hx⟩
        (hA.1.isSmoothAt _) (hAB x (by linarith)).symm
  · refine (hAB y ?_).eq_of_nhds.symm
    exact (le_max_right c _).trans (hy.trans_le (max_le (by linarith) (by linarith)))

include hI hs hs' hW hW' hA hAB ht ht' in
/-- **Solutions before given times** give solutions on the left half. -/
theorem equation_left_eq_zero {c : ℝ} {P : Family F Unit} {P' : Family F' Unit}
    (h : X.IsHalfAt c P () P' ()) (hB : F'.IsConnection B) (hc : 1 ≤ c) (hr : c < r)
    (h0 : ∀ y ∈ W.before (Sum.elim t t'), (P.problem fun _ _ => ()).equation ((), A) y = 0)
    (ha : ∀ k, 0 ≤ a k) (ha' : ∀ k, a k < 2 * r - c + 3) {x : L}
    (hx : x ∈ W'.before (Sum.elim a t)) : (P'.problem fun _ _ => ()).equation ((), B) x = 0 := by
  obtain ⟨h1, h2⟩ := left_mem_before_of_mem hs hs' hW hW' ht ht' (by linarith) (by linarith) ha ha'
    hx
  exact (h.equation_eq hI hA hB hAB hc hr h1).trans (h0 _ h2)

include hI hs hs' hW hW' hA hAB ht ht' in
/-- The energy on the other ends of the left half. -/
private theorem lintegral_left_le [SigmaCompactSpace L] (hr : 1 < r) (ha : ∀ k, 0 ≤ a k) :
    ∫⁻ y in X.left.target, (W.before (Sum.elim t t') ∩ {y | 0 < W.time y}).indicator
        (F.endDensity W.time A) y ∂T.volume ≤
      ∫⁻ x in W'.before (Sum.elim a t) ∩ {x | 0 < W'.time x}, F'.endDensity W'.time B x
        ∂T'.volume := by
  have h0 : ∀ k, 0 ≤ Sum.elim a t k := Sum.forall.2 ⟨ha, ht⟩
  have h0' : ∀ k, 0 ≤ Sum.elim t t' k := Sum.forall.2 ⟨ht, ht'⟩
  have hτ := W.isEndSystem.contMDiff.continuous
  have hτ' := W'.isEndSystem.contMDiff.continuous
  have hU : MeasurableSet (W.before (Sum.elim t t') ∩ {y | 0 < W.time y}) :=
    (W.isClosed_before h0').measurableSet.inter (isOpen_lt continuous_const hτ).measurableSet
  have hS : MeasurableSet (W'.before (Sum.elim a t) ∩ {x | 0 < W'.time x}) :=
    (W'.isClosed_before h0).measurableSet.inter (isOpen_lt continuous_const hτ').measurableSet
  rw [← hI.toIsIdentification.lintegral_comp
    ((measurable_endDensity hA hτ.measurable).indicator hU).aemeasurable, ← lintegral_indicator hS]
  refine (setLIntegral_mono' X.left.open_source.measurableSet fun x hx => ?_).trans
    (setLIntegral_le_lintegral _ _)
  by_cases hy : X.left x ∈ W.before (Sum.elim t t') ∩ {y | 0 < W.time y}
  · rw [indicator_of_mem hy]
    obtain ⟨k | k, p, hp, hpx⟩ := W.isEndSystem.exists_map_eq hy.2
    · have h1 : 0 < ε k * p.1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
      have h2 := hs.apply_inr k h1
      obtain rfl : (W'.endAt (.inr k)).map p = x := X.left.injOn
        (X.isNeckHalf_left.source_eq.ge (h2.trans_lt (by linarith))) hx ((hW k p h1).symm.trans hpx)
      have h3 : 0 < W'.time ((W'.endAt (.inr k)).map p) :=
        h1.trans_eq (W'.time_map (.inr k) h1).symm
      rw [← hpx] at hy
      rw [indicator_of_mem (show _ ∈ W'.before (Sum.elim a t) ∩ {x | 0 < W'.time x} from
        ⟨(Ends.map_mem_before (k := .inr k) h0 h1).2
          ((Ends.map_mem_before (k := .inl k) h0' h1).1 hy.1), h3⟩), endDensity,
        endDensity, if_pos h3, if_pos (hpx ▸ hy.2)]
      simp only [curvature_congr (hAB _ (h2.trans_le (by linarith))), curvature_comp hI hx
        (hA.1.isDiffAt _)]
      exact le_rfl
    · have h1 : 0 < ε' k * p.1 := ((W.endAt (.inr k)).mem_source_map p).1 hp
      have h2 := hs'.apply_inr k h1
      have h3 := X.isNeckHalf_right.apply_eq _ (h2.trans_lt (by linarith))
      have h4 := X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le hx)
      have h5 : s x < 2 * r := X.isNeckHalf_left.source_eq.le hx
      rw [← hW' k p h1, h2] at h3
      rw [← hpx] at h4
      have h6 : -X.time ((W.endAt (.inr k)).map p) = -1 - r := h3
      have h7 : X.time ((W.endAt (.inr k)).map p) = s x - r := h4
      linarith
  · rw [indicator_of_notMem hy]
    exact zero_le

end Half

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {B' : R → FormSpace} (hX : X.JoinsEnds F W' W'')
  (hW : X.HasOuterEnds W' W'' W) (hA : F.IsConnection A) (hB : X.HasHalves F' F'' A B B')
  {a b : η → ℝ} {t : κ → ℝ} {t' : κ' → ℝ} (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, 0 ≤ t' k) (hr : 1 < r)
include hX hW hA hB ht ht' hr

/-- **The energy on the other ends** is that of the halves. -/
theorem lintegral_before_le (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∫⁻ y in W.before (Sum.elim t t') ∩ {y | 0 < W.time y}, F.endDensity W.time A y ∂T.volume ≤
      ∫⁻ x in W'.before (Sum.elim a t) ∩ {x | 0 < W'.time x}, F'.endDensity W'.time B x ∂T'.volume +
      ∫⁻ x in W''.before (Sum.elim b t') ∩ {x | 0 < W''.time x}, F''.endDensity W''.time B' x
        ∂T''.volume := by
  have h1 := lintegral_left_le (W := W) hX.isEndTime_left hX.isEndTime_right hW.apply_left
    hW.apply_right ht ht' hX.isIdentification_left hA hB.eventuallyEq_left hr ha
  have h2 := lintegral_left_le (X := X.swap) (W := W.swap) hX.isEndTime_right hX.isEndTime_left
    hW.apply_right hW.apply_left ht' ht hX.isIdentification_right hA hB.eventuallyEq_right hr hb
  rw [Ends.before_swap] at h2
  have hU : MeasurableSet (W.before (Sum.elim t t') ∩ {y | 0 < W.time y}) :=
    (W.isClosed_before (Sum.forall.2 ⟨ht, ht'⟩)).measurableSet.inter
      (isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).measurableSet
  rw [← lintegral_indicator hU, ← setLIntegral_univ]
  refine (lintegral_mono_set fun y _ => ?_).trans ((lintegral_union_le _ _ _).trans
    (add_le_add h1 h2))
  rw [X.isNeckHalf_left.target_eq, swap_left, X.isNeckHalf_right.target_eq]
  rcases lt_or_ge (X.time y) r with h3 | h3
  · exact .inl h3
  · exact .inr (show -X.time y < r by linarith)

/-- **The charge before given times** is the sum of those of the halves. -/
theorem chargeBefore_eq_add [J.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Finite η] [Finite κ]
    [Finite κ'] (ha : ∀ k, 4 < a k) (hb : ∀ k, 4 < b k) (hab : ∀ k, a k + b k = 2 * r + 6) :
    W.chargeBefore A (Sum.elim t t') =
      W'.chargeBefore B (Sum.elim a t) + W''.chargeBefore B' (Sum.elim b t') := by
  have hi := W.integrableOn_before (continuous_chargeDensity hA) (Sum.elim t t')
  have h1 (k : η) : ∫ p in {p : ℝ × (K k).Slice | a k < p.1 ∧ p.1 ≤ 2 * r + 6 - b k},
      F.chargeDensity A (X.left ((W'.endAt (.inl k)).map p)) ∂(K k).frame.cylinder.volume = 0 := by
    have h1 : {p : ℝ × (K k).Slice | a k < p.1 ∧ p.1 ≤ 2 * r + 6 - b k} = ∅ :=
      eq_empty_of_forall_notMem fun p hp => by linarith [hp.1, hp.2, hab k]
    rw [h1, setIntegral_empty]
  rw [Ends.chargeBefore, X.setIntegral_before hX hW (fun k => by linarith [ha k])
    (fun k => by linarith [hb k]) (fun k => (hab k).le) ht ht' hi, finsum_congr h1, finsum_zero,
    add_zero, mul_add]
  have h2 (k : η) : 0 ≤ a k := by linarith [ha k]
  have h3 (k : η) : 0 ≤ b k := by linarith [hb k]
  refine congrArg₂ (· + ·) (congrArg _ (setIntegral_congr_fun (W'.isClosed_before
    (Sum.forall.2 ⟨h2, ht⟩)).measurableSet fun x hx => ?_)) (congrArg _ (setIntegral_congr_fun
      (W''.isClosed_before (Sum.forall.2 ⟨h3, ht'⟩)).measurableSet fun x hx => ?_))
  · obtain ⟨h4, -⟩ := left_mem_before_of_mem (W := W) hX.isEndTime_left hX.isEndTime_right
      hW.apply_left hW.apply_right ht ht' zero_le_one (by linarith) h2
      (fun k => by linarith [hab k, hb k]) hx
    rw [chargeDensity_congr (hB.eventuallyEq_left x h4.le), chargeDensity_comp
      hX.isIdentification_left (X.isNeckHalf_left.source_eq.ge (h4.trans (sub_one_lt _)))
        (hA.1.isDiffAt _)]
  · obtain ⟨h4, -⟩ := left_mem_before_of_mem (X := X.swap) (W := W.swap) hX.isEndTime_right
      hX.isEndTime_left hW.apply_right hW.apply_left ht' ht zero_le_one (by linarith) h3
      (fun k => by linarith [hab k, ha k]) hx
    rw [chargeDensity_congr (hB.eventuallyEq_right x h4.le), chargeDensity_comp
      hX.isIdentification_right (X.isNeckHalf_right.source_eq.ge (h4.trans (sub_one_lt _)))
        (hA.1.isDiffAt _)]

end LongNeck

end FurtherProofs.InstantonKnot
