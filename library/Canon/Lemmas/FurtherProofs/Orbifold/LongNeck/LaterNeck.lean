/-
Long necks between ends which begin later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Later
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Later
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Later ends in long necks

Ends of two four-manifolds are joined in a long neck.  If they begin later, the neck is shorter.

## Main results

* `FurtherProofs.Orbifold.IsEndTime.isLaterTime`: the time on the later ends.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.later`: the shorter neck joins the later ends.
* `FurtherProofs.Orbifold.LongNeck.HasOuterEnds.later`: the other ends begin later, too.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (lateTime lateTime_of_ge lateTime_nonpos lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsLaterTime)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {s₀ s : L → ℝ}
  {s₀' s' : R → ℝ} {r a : ℝ}

omit [I₁.Boundaryless] [J.Boundaryless] in
/-- The time on an end. -/
theorem IsEndTime.eq_of_mem {W : F'.Ends N ε} {f : η → κ}
    (h : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {k : η} {x : L}
    (hx : x ∈ (W.endAt (f k)).map.target) : s x = lateTime (W.time x - 1) := by
  have h1 := (W.endAt (f k)).map.map_target hx
  rw [← (W.endAt (f k)).map.right_inv hx]
  exact (h.apply_map k _ h1).trans
    (congrArg (fun t => lateTime (t - 1)) (W.isEndSystem.apply_map (f k) _ h1).symm)

/-- **The time on later ends** starts later. -/
theorem IsEndTime.isLaterTime {W : F'.Ends N ε} {f : η → κ} (ha : 0 < a)
    (h₀ : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s₀)
    (h : IsEndTime (fun k => ((W.late ha.le).toEnd (f k)).toEnd) s) : IsLaterTime a s₀ s := by
  have h1 (x : L) (hx : a ≤ s₀ x) : s x = s₀ x - a := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (by_contra fun h1 => by linarith [h₀.eq_neg_one x h1])
    have h2 := h₀.eq_of_mem hk
    have h3 : 2 < W.time x - 1 := lateTime_pos_iff.1 (h2 ▸ ha.trans_le hx)
    rw [lateTime_of_ge h3.le] at h2
    rw [h.eq_of_mem ((W.mem_target_late ha.le (f k)).2 ⟨hk, by linarith⟩), W.time_late,
      lateTime_of_ge (by linarith), h2]
    ring
  refine ⟨h1, fun x hx => ?_⟩
  by_cases h2 : x ∈ ⋃ k, ((W.late ha.le).toEnd (f k)).toEnd.map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h2
    rw [h.eq_of_mem hk, W.time_late]
    refine lateTime_nonpos (not_lt.1 fun h3 => hx.not_gt ?_)
    rw [h₀.eq_of_mem ((W.mem_target_late ha.le (f k)).1 hk).1, lateTime_of_ge (by linarith)]
    linarith
  · exact (h.eq_neg_one x h2).trans_le (by norm_num)

namespace LongNeck

open FurtherProofs.InstantonKnot (IsLaterTime)

variable {X : LongNeck T' s₀ T'' s₀' T (r + a)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

omit [I.Boundaryless] in
/-- **The shorter neck joins the later ends.** -/
theorem JoinsEnds.later (h : X.JoinsEnds F W' W'') (hr : 0 < r) (ha : 0 < a)
    (hs : IsEndTime (fun k => ((W'.late ha.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late ha.le).toEnd (.inl k)).toEnd) s') :
    (X.later hr ha.le (h.isEndTime_left.isLaterTime ha hs) (h.isEndTime_right.isLaterTime ha hs')
      hs.toIsNeckTime hs'.toIsNeckTime).JoinsEnds F (W'.late ha.le) (W''.late ha.le) where
  isIdentification_left := h.isIdentification_left.restrOpen
    (isOpen_lt hs.contMDiff.continuous continuous_const)
  isIdentification_right := h.isIdentification_right.restrOpen
    (isOpen_lt hs'.contMDiff.continuous continuous_const)
  isEndTime_left := hs
  isEndTime_right := hs'
  apply_neck k t y ht := by
    have h1 := h.apply_neck k (t + a) y ⟨lt_add_of_lt_of_nonneg ht.1 ha.le, by linarith [ht.2]⟩
    have h2 : t + a - (2 * (r + a) + 6) = t - (2 * r + 6) + -1 * a := by ring
    rw [h2] at h1
    refine Eq.trans ?_ h1
    exact congrArg (fun c => X.left ((W'.endAt (.inl k)).map (t + c, y))) (one_mul a)

/-- **The other ends** begin later, too. -/
theorem HasOuterEnds.later (h : X.HasOuterEnds W' W'' W) (hr : 0 < r) (ha : 0 ≤ a)
    (hs : IsLaterTime a s₀ s) (hs' : IsLaterTime a s₀' s') (ht : T'.IsNeckTime s)
    (ht' : T''.IsNeckTime s') :
    (X.later hr ha hs hs' ht ht').HasOuterEnds (W'.late ha) (W''.late ha) (W.late ha) where
  apply_left k p hp := by
    have h1 : ε k * ε k = 1 := W.sign_mul_self (.inl k)
    exact h.apply_left k (p.1 + ε k * a, p.2) (by
      show 0 < ε k * (p.1 + ε k * a)
      rw [mul_add, ← mul_assoc, h1]
      linarith)
  apply_right k p hp := by
    have h1 : ε' k * ε' k = 1 := W.sign_mul_self (.inr k)
    exact h.apply_right k (p.1 + ε' k * a, p.2) (by
      show 0 < ε' k * (p.1 + ε' k * a)
      rw [mul_add, ← mul_assoc, h1]
      linarith)

end LongNeck

end FurtherProofs.Orbifold
