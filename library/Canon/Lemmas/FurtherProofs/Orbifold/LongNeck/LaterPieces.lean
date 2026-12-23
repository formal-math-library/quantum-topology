/-
The cuts of a long neck of an orbifold whose time starts later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterPieces
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CloseCuts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Later

/-!
# The cuts of shorter necks

If the times on the halves of a long neck start later, the neck is shorter.  Both necks are cut at
nearly the same place.

## Main result

* `FurtherProofs.Orbifold.LongNeck.isClose_pieces_of_isLaterTime`
-/

open scoped Manifold
open FurtherProofs.InstantonKnot (abs_neckLeft_div_sub_le neckSlope neckSlope_nonneg)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s s₀ : L → ℝ}
  {s' s₀' : R → ℝ} {r a : ℝ}

namespace LongNeck

section Half

variable {X : LongNeck T' s₀ T'' s₀' T (r + a)} {Y : LongNeck T' s T'' s' T r}
  (h : IsLaterTime a s₀ s)
include h

/-- The left half of the shorter neck. -/
private theorem mem_source_left (ha : 0 ≤ a) {x : L} (hx : x ∈ Y.left.source) :
    x ∈ X.left.source := by
  have h1 : s x < 2 * r := Y.isNeckHalf_left.source_eq.subset hx
  refine X.isNeckHalf_left.source_eq.superset (lt_of_not_ge fun h2 : 2 * (r + a) ≤ s₀ x => ?_)
  have h3 := Y.pos
  linarith [h.eq_sub x (by linarith)]

/-- The times on the left half. -/
private theorem time_of_nonpos (ha : 0 ≤ a) (hl : ∀ x ∈ Y.left.source, Y.left x = X.left x) {y : M}
    (hy : Y.time y ≤ 0) :
    (Y.time y = X.time y ∧ |Y.time y| ≤ r) ∨ (Y.time y ≤ -r ∧ X.time y ≤ -r) := by
  have h1 := Y.pos
  have h2 : y ∈ Y.left.target := Y.isNeckHalf_left.target_eq.superset (hy.trans_lt h1)
  have h3 := Y.left.map_target h2
  have h4 := Y.isNeckHalf_left.apply_eq _ (Y.isNeckHalf_left.source_eq.subset h3)
  have h5 := X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.subset
    (mem_source_left (X := X) h ha h3))
  rw [← hl _ h3, Y.left.right_inv h2] at h5
  rw [Y.left.right_inv h2] at h4
  rcases le_total a (s₀ (Y.left.symm y)) with h6 | h6
  · have h7 := h.eq_sub _ h6
    exact .inl ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact .inr ⟨by linarith [h.nonpos _ h6], by linarith⟩

end Half

variable [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace L] [BorelSpace L] [T2Space L] [MeasurableSpace E''] [BorelSpace E'']
  [MeasurableSpace R] [BorelSpace R] [T2Space R] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

/-- **The cuts of a shorter neck** are close to those of the whole one. -/
theorem isClose_pieces_of_isLaterTime {b : ℝ} {X : LongNeck T' s₀ T'' s₀' T b}
    {Y : LongNeck T' s T'' s' T r} (ha : 0 ≤ a) (har : a ≤ r) (hb : r + a = b)
    (h : IsLaterTime a s₀ s) (h' : IsLaterTime a s₀' s')
    (hl : ∀ x ∈ Y.left.source, Y.left x = X.left x)
    (hr : ∀ x ∈ Y.right.source, Y.right x = X.right x) {hF' : F'.IsIdentification F X.left}
    {hF'' : F''.IsIdentification F X.right} {hY' : F'.IsIdentification F Y.left}
    {hY'' : F''.IsIdentification F Y.right} : (X.pieces W hF' hF'').IsClose (Y.pieces W hY' hY'')
      (2 * (2 * (neckSlope * (a / r)) + neckSlope / b + neckSlope / r)) := by
  subst hb
  have h1 (y : M) : (Y.time y = X.time y ∧ |Y.time y| ≤ r) ∨ (Y.time y ≤ -r ∧ X.time y ≤ -r) ∨
      (r ≤ Y.time y ∧ r ≤ X.time y) := by
    rcases le_total (Y.time y) 0 with hy | hy
    · exact (time_of_nonpos h ha hl hy).imp_right .inl
    · have h2 := time_of_nonpos (X := X.swap) (Y := Y.swap) h' ha hr (y := y) (neg_nonpos.2 hy)
      rw [swap_time, swap_time, abs_neg, neg_inj] at h2
      exact h2.imp_right fun h3 => .inr ⟨neg_le_neg_iff.1 h3.1, neg_le_neg_iff.1 h3.2⟩
  refine isClose_pieces (fun x hx => ⟨mem_source_left h ha hx, hl x hx⟩)
    (fun x hx => ⟨mem_source_left (X := X.swap) (Y := Y.swap) h' ha hx, hr x hx⟩)
    (mul_nonneg neckSlope_nonneg (div_nonneg ha Y.pos.le))
    (fun y => abs_neckLeft_div_sub_le Y.pos ha har (h1 y))
    fun y => abs_neckLeft_div_sub_le Y.pos ha har ?_
  rw [neg_inj, abs_neg]
  rcases h1 y with h2 | h2 | h2
  exacts [.inl h2, .inr (.inr ⟨le_neg_of_le_neg h2.1, le_neg_of_le_neg h2.2⟩),
    .inr (.inl ⟨neg_le_neg h2.1, neg_le_neg h2.2⟩)]

end LongNeck

end FurtherProofs.Orbifold
