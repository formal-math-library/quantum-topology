/-
The cuts of a long neck whose time starts later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CloseCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Later

/-!
# The cuts of shorter necks

If the times on the halves of a long neck start later, the neck is shorter.  Both necks are cut at
nearly the same place.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.isClose_pieces_of_isLaterTime`
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one neckLeft_eq_zero contDiff_neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The cut-off of a neck varies slowly. -/
private theorem abs_neckLeft_sub_le (x y : ℝ) :
    |neckLeft x - neckLeft y| ≤ neckSlope * |x - y| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => (contDiff_neckLeft.differentiable
    (by simp)) z) (fun z _ => abs_deriv_neckLeft_le z) (mem_univ y) (mem_univ x)

/-- The cut-offs of two necks at times which only differ where both are constant. -/
theorem abs_neckLeft_div_sub_le {r a t u : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (har : a ≤ r)
    (h : (t = u ∧ |t| ≤ r) ∨ (t ≤ -r ∧ u ≤ -r) ∨ (r ≤ t ∧ r ≤ u)) :
    |neckLeft (t / r) - neckLeft (u / (r + a))| ≤ neckSlope * (a / r) := by
  have h0 : 0 ≤ neckSlope * (a / r) := mul_nonneg neckSlope_nonneg (by positivity)
  have hra : 0 < r + a := by positivity
  rcases h with ⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine (abs_neckLeft_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ neckSlope_nonneg)
    have h1 : t / r - t / (r + a) = t * (a / (r * (r + a))) := by
      field_simp
      ring
    rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / (r * (r + a)))]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_div_mul_left _ _ hr.ne']
    exact div_le_div_of_nonneg_left ha hr (by linarith)
  · rw [neckLeft_eq_one ((div_le_iff₀ hr).2 (by linarith)),
      neckLeft_eq_one ((div_le_iff₀ hra).2 (by linarith))]
    simpa using h0
  · rw [neckLeft_eq_zero ((le_div_iff₀ hr).2 (by linarith)),
      neckLeft_eq_zero ((le_div_iff₀ hra).2 (by linarith))]
    simpa using h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s s₀ : L → ℝ} {s' s₀' : R → ℝ} {r a : ℝ}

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

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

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

end FurtherProofs.InstantonKnot
