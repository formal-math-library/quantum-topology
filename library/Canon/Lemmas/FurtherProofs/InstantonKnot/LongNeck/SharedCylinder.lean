/-
A cylinder which belongs to the ends on both sides of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TwoNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Earlier cuts of a long neck

Two manifolds `L` and `R` are joined in a long neck, which is cut in the middle.  One may also cut
one component of it at an early place, which belongs to a fixed place on the end of `L`.  The
cylinder between the two places is a part of the cylinder over the end of `L`.  It is also a part of
the cylinder over the end of `R`, moved in time.  So the three pieces, `L`, the cylinder and `R`,
are the same in both cases.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsShared`: the cylinder belongs to both ends.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.areJoined`: cuts at both places.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {C : Type*} [TopologicalSpace C] [ChartedSpace H₀ C]
  [IsManifold I₀ ∞ C] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
  {T₂ : MetricFrame I₂ R n} {T₀ : MetricFrame I₀ C n} {s t : L → ℝ} {s' t' : R → ℝ} {h h' : C → ℝ}
  {a r : ℝ}

namespace LongNeck

/-- The cylinder `C` is joined to an end of `L` in the neck `Y` and to an end of `R` in the neck
`Z`.  Both ends are the two sides of one component of the neck `X` of a manifold.  There the points
`p` and `j p` of the cylinders agree. -/
structure IsShared (X : LongNeck T₁ s T₂ s' T r) (Y : LongNeck T₁ t T₀ h T₁ a)
    (Z : LongNeck T₂ t' T₀ h' T₂ r) (j : C → C) : Prop where
  isSelf_left : Y.IsSelf
  isSelf_right : Z.IsSelf
  three_mul_le : 3 * a ≤ r
  time_left (x : L) : Y.time x = t x - a
  time_right (x : R) : Z.time x = t' x - r
  eq_left (x : L) : 0 < t x → s x = t x
  eq_right (x : R) : 0 < t' x → s' x = t' x
  add_eq (p : C) : h p + h' (j p) = 2 * a
  apply_eq (p : C) : p ∈ Y.right.source → j p ∈ Z.right.source →
    X.left (Y.right p) = X.right (Z.right (j p))

namespace IsShared

variable {X : LongNeck T₁ s T₂ s' T r} {Y : LongNeck T₁ t T₀ h T₁ a} {Z : LongNeck T₂ t' T₀ h' T₂ r}
  {j : C → C} (e : IsShared X Y Z j) {p : C}
include e

private theorem left (hp : 0 < h' (j p)) :
    p ∈ Y.right.source ∧ t (Y.right p) = h' (j p) ∧ s (Y.right p) = h' (j p) := by
  have h1 := e.add_eq p
  have h2 := Y.isNeckHalf_right.apply_eq p (by linarith)
  rw [e.time_left] at h2
  have h3 : t (Y.right p) = h' (j p) := by linarith
  refine ⟨Y.isNeckHalf_right.source_eq.superset (show h p < 2 * a from
      (lt_add_of_pos_right _ hp).trans_eq h1), h3, ?_⟩
  rw [e.eq_left _ (by rwa [h3]), h3]

private theorem right (hp : h' (j p) < 2 * r) :
    j p ∈ Z.right.source ∧ t' (Z.right (j p)) = 2 * r - h' (j p) ∧
      s' (Z.right (j p)) = 2 * r - h' (j p) := by
  have h2 := Z.isNeckHalf_right.apply_eq (j p) hp
  rw [e.time_right] at h2
  have h3 : t' (Z.right (j p)) = 2 * r - h' (j p) := by linarith
  refine ⟨Z.isNeckHalf_right.source_eq.superset hp, h3, ?_⟩
  rw [e.eq_right _ (by rw [h3]; exact sub_pos.2 hp), h3]

/-- The cut-offs before the middle of the neck. -/
private theorem early (hp : h' (j p) ≤ r / 2) : neckLeft (h' (j p) / r - 1) = 1 ∧
    j p ∈ Z.right.source ∧ neckLeft (Z.time (Z.right (j p)) / r) = 0 ∧
      neckLeft (Z.swap.time (Z.right (j p)) / r) = 1 ∧
        neckLeft (s' (Z.right (j p)) / r - 1) = 0 ∧ neckLeft (t' (Z.right (j p)) / r - 1) = 0 := by
  have hr := X.pos
  obtain ⟨h1, h2, h3⟩ := e.right (p := p) (by linarith)
  have h4 (q : ℝ) : q / r - 1 = (q - r) / r := by rw [sub_div, div_self hr.ne']
  refine ⟨neckLeft_eq_one ?_, h1, neckLeft_eq_zero ?_, neckLeft_eq_one ?_, neckLeft_eq_zero ?_,
    neckLeft_eq_zero ?_⟩
  · rw [h4, div_le_iff₀ hr]
    linarith
  · rw [le_div_iff₀ hr, e.time_right, h2]
    linarith
  · rw [swap_time, div_le_iff₀ hr, e.time_right, h2]
    linarith
  · rw [h4, le_div_iff₀ hr, h3]
    linarith
  · rw [h4, le_div_iff₀ hr, h2]
    linarith

/-- The cut-offs in the middle of the neck. -/
private theorem middle (hp : r / 2 < h' (j p)) (hp' : h' (j p) < 2 * r) :
    (p ∈ Y.right.source ∧ j p ∈ Z.right.source ∧ Y.right p ∈ X.left.source ∧
      Z.right (j p) ∈ X.right.source ∧ X.left (Y.right p) = X.right (Z.right (j p))) ∧
    (neckLeft (h p / a - 1) = 1 ∧ neckLeft (Y.time (Y.right p) / a) = 0 ∧
      neckLeft (Y.swap.time (Y.right p) / a) = 1) ∧
    ∃ c d : ℝ, c ^ 2 + d ^ 2 = 1 ∧ neckLeft (h' (j p) / r - 1) = c ∧
      neckLeft (s (Y.right p) / r - 1) = c ∧ neckLeft (Z.swap.time (Z.right (j p)) / r) = c ∧
      neckLeft (X.time (X.right (Z.right (j p))) / r) = c ∧
      neckLeft (t' (Z.right (j p)) / r - 1) = d ∧ neckLeft (s' (Z.right (j p)) / r - 1) = d ∧
      neckLeft (Z.time (Z.right (j p)) / r) = d ∧
      neckLeft (X.swap.time (X.right (Z.right (j p))) / r) = d := by
  have hr := X.pos
  have ha := Y.pos
  have h0 := e.three_mul_le
  obtain ⟨h1, h2, h3⟩ := e.left (p := p) (by linarith)
  obtain ⟨h4, h5, h6⟩ := e.right hp'
  have h7 := e.add_eq p
  have h8 {b : ℝ} (hb : 0 < b) (q : ℝ) : q / b - 1 = (q - b) / b := by rw [sub_div, div_self hb.ne']
  have h9 : Y.right p ∈ X.left.source :=
    X.isNeckHalf_left.source_eq.superset (show s (Y.right p) < 2 * r by rwa [h3])
  have h10 : Z.right (j p) ∈ X.right.source :=
    X.isNeckHalf_right.source_eq.superset (show s' (Z.right (j p)) < 2 * r by linarith)
  have h11 : X.time (X.right (Z.right (j p))) = h' (j p) - r := by
    have := X.isNeckHalf_right.apply_eq _ (show s' (Z.right (j p)) < 2 * r by linarith)
    linarith
  refine ⟨⟨h1, h4, h9, h10, e.apply_eq p h1 h4⟩, ⟨neckLeft_eq_one ?_, neckLeft_eq_zero ?_,
    neckLeft_eq_one ?_⟩, neckLeft ((h' (j p) - r) / r), neckLeft ((r - h' (j p)) / r), ?_, ?_⟩
  · rw [h8 ha, div_le_iff₀ ha]
    linarith
  · rw [le_div_iff₀ ha, e.time_left, h2]
    linarith
  · rw [swap_time, div_le_iff₀ ha, e.time_left, h2]
    linarith
  · have h12 := X.neckLeft_sq_add (X.right (Z.right (j p)))
    rwa [swap_time, h11, neg_sub] at h12
  · have h12 : 2 * r - h' (j p) - r = r - h' (j p) := by ring
    simp only [h8 hr, h3, h5, h6, h11, swap_time, e.time_right, h12, neg_sub, true_and]

/-- The cut-offs behind the neck. -/
private theorem late (hp : 2 * r ≤ h' (j p)) : neckLeft (h' (j p) / r - 1) = 0 ∧
    neckLeft (s (Y.right p) / r - 1) = 0 := by
  have hr := X.pos
  have h1 : 1 / 2 ≤ h' (j p) / r - 1 := by
    have := (le_div_iff₀ hr).2 hp
    linarith
  refine ⟨neckLeft_eq_zero h1, ?_⟩
  rw [(e.left (p := p) ((mul_pos zero_lt_two hr).trans_le hp)).2.2]
  exact neckLeft_eq_zero h1

/-- The cut-offs on the right half before the neck. -/
private theorem before {z : R} (hz : t' z ≤ r / 2) : neckLeft (t' z / r - 1) = 1 ∧
    neckLeft (Z.time z / r) = 1 ∧ neckLeft (Z.swap.time z / r) = 0 := by
  have hr := X.pos
  have h4 : t' z / r - 1 = (t' z - r) / r := by rw [sub_div, div_self hr.ne']
  have h5 : (t' z - r) / r ≤ -1 / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  rw [swap_time, e.time_right, h4, neg_div, neckLeft_eq_one h5]
  exact ⟨rfl, rfl, neckLeft_eq_zero (by linarith)⟩

private theorem exists_eq {j' : C → C} (hj' : ∀ q, j (j' q) = q) {z : R} (hz : 0 < t' z) :
    ∃ p, j p = Z.right.symm z ∧ Z.right (j p) = z ∧ h' (j p) = 2 * r - t' z := by
  have h1 : z ∈ Z.right.target :=
    Z.isNeckHalf_right.target_eq.superset (show -Z.time z < r by rw [e.time_right]; linarith)
  refine ⟨j' (Z.right.symm z), hj' _, (hj' _).symm ▸ Z.right.right_inv h1, ?_⟩
  have h2 := Z.right.map_target h1
  have h3 := Z.isNeckHalf_right.apply_eq _ (Z.isNeckHalf_right.source_eq.subset h2)
  rw [Z.right.right_inv h1, e.time_right] at h3
  rw [hj']
  linarith

section Functions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit e in
/-- A function on the manifold, cut to a function on the cylinder. -/
private def toCylinder (X : LongNeck T₁ s T₂ s' T r) (Y : LongNeck T₁ t T₀ h T₁ a) (f : M → V)
    (p : C) : V :=
  neckLeft (h p / a - 1) • neckLeft (s (Y.right p) / r - 1) • f (X.left (Y.right p))

omit e in
/-- Functions on the right half and on the cylinder, glued to a function on the right half. -/
private def joined (Z : LongNeck T₂ t' T₀ h' T₂ r) (j' : C → C) (f₃ : R → V) (f₂ : C → V) (z : R) :
    V := neckLeft (Z.time z / r) • f₃ z + neckLeft (Z.swap.time z / r) • f₂ (j' (Z.right.symm z))

variable {j' : C → C} (hj : ∀ p, j' (j p) = p) (hj' : ∀ q, j (j' q) = q)
include hj

private theorem smul_joined_apply (f : M → V) (p : C) : neckLeft (h' (j p) / r - 1) •
    joined Z j' (fun z => neckLeft (s' z / r - 1) • f (X.right z)) (toCylinder X Y f)
      (Z.right (j p)) = toCylinder X Y f p := by
  rcases le_or_gt (h' (j p)) (r / 2) with hp | hp
  · obtain ⟨h1, h2, h3, h4, -⟩ := e.early hp
    rw [joined, h1, h3, h4, Z.right.left_inv h2, hj, zero_smul, zero_add, one_smul, one_smul]
  rcases le_or_gt (2 * r) (h' (j p)) with hp' | hp'
  · obtain ⟨h1, h2⟩ := e.late hp'
    rw [toCylinder, h1, h2, zero_smul, zero_smul, smul_zero]
  by_contra hG
  obtain ⟨⟨-, h2, -, -, h3⟩, ⟨h4, -, -⟩, c, d, hcd, c1, c2, c3, -, -, d2, d3, -⟩ := e.middle hp hp'
  have h5 : toCylinder X Y f p = c • f (X.right (Z.right (j p))) := by
    rw [toCylinder, h4, c2, h3, one_smul]
  refine hG ?_
  rw [joined, Z.right.left_inv h2, hj, h5, c1, c3, d2, d3]
  linear_combination (norm := module) (c * hcd) • f (X.right (Z.right (j p)))

include hj'

private theorem smul_joined (f : M → V) (z : R) : neckLeft (t' z / r - 1) • joined Z j'
    (fun z => neckLeft (s' z / r - 1) • f (X.right z)) (toCylinder X Y f) z =
      neckLeft (s' z / r - 1) • f (X.right z) := by
  rcases le_or_gt (t' z) (r / 2) with hz | hz
  · obtain ⟨h1, h2, h3⟩ := e.before hz
    rw [joined, h1, h2, h3, zero_smul, add_zero, one_smul, one_smul]
  have hr := X.pos
  obtain ⟨p, -, rfl, h1⟩ := e.exists_eq hj' (z := z) ((div_nonneg hr.le zero_le_two).trans_lt hz)
  rcases le_or_gt (h' (j p)) (r / 2) with hp | hp
  · obtain ⟨-, -, -, -, h2, h3⟩ := e.early hp
    rw [h2, h3, zero_smul, zero_smul]
  by_contra hG
  obtain ⟨⟨-, h2, -, -, h3⟩, ⟨h4, -, -⟩, c, d, hcd, c1, c2, c3, -, d1, d2, d3, -⟩ :=
    e.middle hp (by linarith)
  have h5 : toCylinder X Y f p = c • f (X.right (Z.right (j p))) := by
    rw [toCylinder, h4, c2, h3, one_smul]
  refine hG ?_
  rw [joined, Z.right.left_inv h2, hj, h5, c3, d1, d2, d3]
  linear_combination (norm := module) (d * hcd) • f (X.right (Z.right (j p)))

/-- To glue functions over the right half and the cylinder and to cut them again does not change the
function on the manifold. -/
private theorem smul_add_smul (f₂ : C → V) (f₃ : R → V) (y : M) :
    neckLeft (X.time y / r) • neckLeft (Y.swap.time (X.left.symm y) / a) •
      neckLeft (h' (j (Y.right.symm (X.left.symm y))) / r - 1) •
        joined Z j' f₃ f₂ (Z.right (j (Y.right.symm (X.left.symm y)))) +
      neckLeft (X.swap.time y / r) • neckLeft (t' (X.right.symm y) / r - 1) •
        joined Z j' f₃ f₂ (X.right.symm y) =
    neckLeft (X.time y / r) • neckLeft (Y.swap.time (X.left.symm y) / a) •
        f₂ (Y.right.symm (X.left.symm y)) +
      neckLeft (X.swap.time y / r) • f₃ (X.right.symm y) := by
  have hr := X.pos
  have ha := Y.pos
  -- the second half before the neck
  have h1 {z : R} (hz : t' z ≤ r / 2) : neckLeft (t' z / r - 1) • joined Z j' f₃ f₂ z = f₃ z := by
    obtain ⟨h1, h2, h3⟩ := e.before hz
    rw [joined, h1, h2, h3, zero_smul, add_zero, one_smul, one_smul]
  -- the points of the cylinder
  have h2 {x : L} (hx : neckLeft (Y.swap.time x / a) ≠ 0) : 0 < t x ∧
      ∃ p, Y.right.symm x = p ∧ Y.right p = x ∧ h' (j p) = t x := by
    have h3 : x ∈ Y.right.target := not_not.1 fun h3 => hx (Y.swap.isSharedCutoff.symm.eq_zero h3)
    have h4 := Y.right.map_target h3
    have h5 := Y.isNeckHalf_right.apply_eq _ (Y.isNeckHalf_right.source_eq.subset h4)
    have h6 := e.add_eq (Y.right.symm x)
    rw [Y.right.right_inv h3, e.time_left] at h5
    refine ⟨?_, _, rfl, Y.right.right_inv h3, by linarith⟩
    have h7 : -Y.time x < a := Y.isNeckHalf_right.target_eq.subset h3
    rw [e.time_left] at h7
    linarith
  rcases le_or_gt (X.time y) (-r / 2) with hy | hy
  · have h3 : neckLeft (X.swap.time y / r) = 0 := neckLeft_eq_zero (by
      rw [swap_time, le_div_iff₀ hr]
      linarith)
    rw [h3, zero_smul, zero_smul]
    by_cases h4 : neckLeft (Y.swap.time (X.left.symm y) / a) = 0
    · rw [h4, zero_smul, zero_smul]
    obtain ⟨h5, p, h6, -, h8⟩ := h2 h4
    have h9 := (X.apply_left_symm (y := y) (by linarith)).2
    rw [e.eq_left _ h5] at h9
    obtain ⟨g1, g2, g3, g4, -⟩ := e.early (p := p) (by linarith)
    rw [h6, joined, g1, g3, g4, Z.right.left_inv g2, hj, zero_smul, zero_add, one_smul, one_smul]
  have h3 := X.swap.apply_left_symm (y := y) (show -X.time y < r by linarith)
  have h4 : s' (X.right.symm y) = -X.time y + r := h3.2
  rcases le_or_gt (r / 2) (X.time y) with hy' | hy'
  · have h5 : neckLeft (X.time y / r) = 0 := neckLeft_eq_zero (by
      rw [le_div_iff₀ hr]
      linarith)
    rw [h5, zero_smul, zero_smul, h1]
    rcases le_or_gt (t' (X.right.symm y)) 0 with h6 | h6
    · linarith
    · rw [← e.eq_right _ h6]
      linarith
  have h5 := X.apply_left_symm (y := y) (hy'.trans_le (half_le_self hr.le))
  rcases le_or_gt (t' (X.right.symm y)) 0 with h6 | h6
  · rw [h1 (h6.trans (div_nonneg hr.le zero_le_two))]
    by_cases h7 : neckLeft (Y.swap.time (X.left.symm y) / a) = 0
    · rw [h7, zero_smul, zero_smul]
    by_contra hG
    obtain ⟨h8, p, -, h9, h10⟩ := h2 h7
    have h11 := e.eq_left _ h8
    obtain ⟨⟨-, g2, -, g4, g5⟩, -⟩ := e.middle (p := p) (by linarith) (by linarith)
    rw [h9, X.left.right_inv h5.1] at g5
    rw [g5, X.right.left_inv g4, (e.right (p := p) (by linarith)).2.1] at h6
    refine hG ?_
    linarith
  · have h7 := e.eq_right _ h6
    by_contra hG
    obtain ⟨p, h8, h9, h10⟩ := e.exists_eq hj' h6
    obtain ⟨⟨g1, g2, g3, g4, g5⟩, ⟨-, -, g6⟩, c, d, hcd, c1, -, c3, c4, d1, -, d3, d4⟩ :=
      e.middle (p := p) (by linarith) (h10.trans_lt (sub_lt_self _ h6))
    rw [h9] at c3 c4 d1 d3 d4 g5
    rw [X.right.right_inv h3.1] at g5 c4 d4
    have h11 : Y.right p = X.left.symm y := by rw [← g5, X.left.left_inv g3]
    have h12 : Y.right.symm (X.left.symm y) = p := by rw [← h11, Y.right.left_inv g1]
    rw [h11] at g6
    refine hG ?_
    rw [h12, h9, c1, c4, d1, d4, g6, joined, c3, d3, ← h8, hj, one_smul, one_smul]
    linear_combination (norm := module) (c * hcd) • f₂ p + (d * hcd) • f₃ (X.right.symm y)

omit e hj hj' in
/-- Functions on the left half and on the right half, glued to a function on the left half. -/
private def onLeft (Y : LongNeck T₁ t T₀ h T₁ a) (Z : LongNeck T₂ t' T₀ h' T₂ r) (j : C → C)
    (v₁ : L → V) (v : R → V) (x : L) : V :=
  neckLeft (Y.time x / a) • v₁ x + neckLeft (Y.swap.time x / a) •
    neckLeft (h' (j (Y.right.symm x)) / r - 1) • v (Z.right (j (Y.right.symm x)))

omit e hj hj' in
/-- Functions on the left half and on the right half, glued to a function on the manifold. -/
private def onWhole (X : LongNeck T₁ s T₂ s' T r) (Y : LongNeck T₁ t T₀ h T₁ a)
    (Z : LongNeck T₂ t' T₀ h' T₂ r) (j : C → C) (v₁ : L → V) (v : R → V) (y : M) : V :=
  neckLeft (X.time y / r) • onLeft Y Z j v₁ v (X.left.symm y) +
    neckLeft (X.swap.time y / r) • neckLeft (t' (X.right.symm y) / r - 1) • v (X.right.symm y)

omit hj hj' in
/-- In the middle of the neck the glued function is the function on the right half. -/
private theorem onWhole_eq (v₁ : L → V) (v : R → V) (hp : r / 2 < h' (j p))
    (hp' : h' (j p) < 2 * r) :
    onLeft Y Z j v₁ v (Y.right p) = neckLeft (h' (j p) / r - 1) • v (Z.right (j p)) ∧
      onWhole X Y Z j v₁ v (X.right (Z.right (j p))) = v (Z.right (j p)) := by
  by_contra hG
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, ⟨-, g6, g7⟩, c, d, hcd, c1, -, -, c4, d1, -, -, d4⟩ :=
    e.middle hp hp'
  have h1 : onLeft Y Z j v₁ v (Y.right p) = neckLeft (h' (j p) / r - 1) • v (Z.right (j p)) := by
    rw [onLeft, g6, g7, Y.right.left_inv g1, zero_smul, zero_add, one_smul]
  refine hG ⟨h1, ?_⟩
  rw [onWhole, X.right.left_inv g4, ← g5, X.left.left_inv g3, h1, g5, c1, c4, d1, d4]
  linear_combination (norm := module) hcd • v (Z.right (j p))

omit hj hj' in
/-- To cut the glued function to the cylinder is the same as to cut its part on the left half. -/
private theorem toCylinder_onWhole (v₁ : L → V) (v : R → V) (p : C) :
    toCylinder X Y (onWhole X Y Z j v₁ v) p =
      neckLeft (h p / a - 1) • onLeft Y Z j v₁ v (Y.right p) := by
  have hr := X.pos
  have ha := Y.pos
  have h1 := e.add_eq p
  rcases le_or_gt (h' (j p)) (a / 2) with hp | hp
  · have h2 : neckLeft (h p / a - 1) = 0 := neckLeft_eq_zero (by
      rw [le_sub_iff_add_le, le_div_iff₀ ha]
      linarith)
    rw [toCylinder, h2, zero_smul, zero_smul]
  rcases le_or_gt (h' (j p)) (r / 2) with hp' | hp'
  · obtain ⟨-, -, h3⟩ := e.left (p := p) ((div_nonneg ha.le zero_le_two).trans_lt hp)
    have h4 : Y.right p ∈ X.left.source :=
      X.isNeckHalf_left.source_eq.superset (show s (Y.right p) < 2 * r by linarith)
    have h5 := X.isNeckHalf_left.apply_eq (Y.right p) (show s (Y.right p) < 2 * r by linarith)
    have h6 : (s (Y.right p) - r) / r ≤ -1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith
    have h7 : s (Y.right p) / r - 1 = (s (Y.right p) - r) / r := by rw [sub_div, div_self hr.ne']
    have h8 : neckLeft (-((s (Y.right p) - r) / r)) = 0 := neckLeft_eq_zero (by linarith)
    rw [toCylinder, onWhole, X.left.left_inv h4, swap_time, h5, h7, neg_div, h8, neckLeft_eq_one h6,
      zero_smul, add_zero, one_smul, one_smul]
  rcases le_or_gt (2 * r) (h' (j p)) with hp'' | hp''
  · have h0 := e.three_mul_le
    obtain ⟨h2, h3⟩ := e.late hp''
    obtain ⟨h4, h5, -⟩ := e.left (p := p) (by linarith)
    have h6 : neckLeft (Y.time (Y.right p) / a) = 0 := neckLeft_eq_zero (by
      rw [le_div_iff₀ ha, e.time_left]
      linarith)
    rw [toCylinder, onLeft, h3, h6, Y.right.left_inv h4, h2, zero_smul, zero_smul, zero_smul,
      smul_zero, smul_zero, add_zero, smul_zero]
  · obtain ⟨⟨-, -, -, -, h3⟩, -, c, d, -, c1, c2, -⟩ := e.middle hp' hp''
    obtain ⟨h4, h5⟩ := e.onWhole_eq v₁ v hp' hp''
    rw [toCylinder, h3, h5, h4, c1, c2]

omit hj hj' in
/-- The glued function on the right half. -/
private theorem smul_onWhole (hj' : ∀ q, j (j' q) = q) (v₁ : L → V) (v : R → V) {z : R}
    (hz : 0 < t' z) : neckLeft (s' z / r - 1) • onWhole X Y Z j v₁ v (X.right z) =
      neckLeft (t' z / r - 1) • v z := by
  have hr := X.pos
  obtain ⟨p, -, rfl, h1⟩ := e.exists_eq hj' hz
  rcases le_or_gt (h' (j p)) (r / 2) with hp | hp
  · obtain ⟨-, -, -, -, h2, h3⟩ := e.early hp
    rw [h2, h3, zero_smul, zero_smul]
  · rw [(e.onWhole_eq v₁ v hp (h1.trans_lt (sub_lt_self _ hz))).2, e.eq_right _ hz]

end Functions

end IsShared

section Values

variable {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ G G₁₂ G₂₃ G₁ G₂ G₃ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁₂]
  [NormedSpace ℝ E₁₂] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃]
  [NormedSpace ℝ E₂₃] [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃]
  [NormedSpace ℝ E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup G₁₂] [NormedSpace ℝ G₁₂] [NormedAddCommGroup G₂₃]
  [NormedSpace ℝ G₂₃] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
  [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]

/-- Sections are cut and glued like their values. -/
private structure HasValues (P : Pieces E F (E₁ × E₂) (F₁ × F₂))
    (P' : Pieces E G (E₁ × E₂) (G₁ × G₂)) (v : E →L[ℝ] G) (v₁ : E₁ →L[ℝ] G₁)
    (v₂ : E₂ →L[ℝ] G₂) : Prop where
  cut x : (v₁ (P.cut x).1, v₂ (P.cut x).2) = P'.cutF (v x)
  glue x : v (P.glue x) = P'.glueF (v₁ x.1, v₂ x.2)

variable {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}
  {A' : Pieces E G (E₁₂ × E₃) (G₁₂ × G₃)} {B' : Pieces E₁₂ G₁₂ (E₁ × E₂) (G₁ × G₂)}
  {D' : Pieces E₂₃ G₂₃ (E₂ × E₃) (G₂ × G₃)} {v : E →L[ℝ] G} {v₁₂ : E₁₂ →L[ℝ] G₁₂}
  {v₂₃ : E₂₃ →L[ℝ] G₂₃} {v₁ : E₁ →L[ℝ] G₁} {v₂ : E₂ →L[ℝ] G₂} {v₃ : E₃ →L[ℝ] G₃}

private theorem HasValues.cut_glue (hA : HasValues A A' v v₁₂ v₃) (hB : HasValues B B' v₁₂ v₁ v₂)
    (hD : HasValues D D' v₂₃ v₂ v₃) (h₂ : Function.Injective v₂) (h₃ : Function.Injective v₃)
    (h : ∀ y, D'.cutF (D'.glueF ((B'.cutF (A'.cutF y).1).2, (A'.cutF y).2)) =
      ((B'.cutF (A'.cutF y).1).2, (A'.cutF y).2)) (x : E) :
    D.cut (D.glue ((B.cut (A.cut x).1).2, (A.cut x).2)) = ((B.cut (A.cut x).1).2, (A.cut x).2) := by
  have h1 := h (v x)
  rw [← hA.cut, ← hB.cut, ← hD.glue ((B.cut (A.cut x).1).2, (A.cut x).2), ← hD.cut] at h1
  exact Prod.ext (h₂ (congrArg Prod.fst h1)) (h₃ (congrArg Prod.snd h1))

/-- The last pieces of a section which is glued and cut again. -/
private theorem HasValues.cut_mixing (hA : HasValues A A' v v₁₂ v₃) (hB : HasValues B B' v₁₂ v₁ v₂)
    (hD : HasValues D D' v₂₃ v₂ v₃) (hC : Pieces.IsRecut A B C D) (x : E₁ × E₂₃) :
    v₂ (D.cut (C.mixing x)).1 = (B'.cutF (A'.cutF (A'.glueF (B'.glueF (v₁ x.1,
      (D'.cutF (v₂₃ x.2)).1), (D'.cutF (v₂₃ x.2)).2))).1).2 - (D'.cutF (v₂₃ x.2)).1 ∧
    v₂ (B.mixing (x.1, (D.cut x.2).1)) = (B'.cutF (B'.glueF (v₁ x.1, (D'.cutF (v₂₃ x.2)).1))).2 -
      (D'.cutF (v₂₃ x.2)).1 ∧
    v₃ (D.cut (C.mixing x)).2 = (A'.cutF (A'.glueF (B'.glueF (v₁ x.1, (D'.cutF (v₂₃ x.2)).1),
      (D'.cutF (v₂₃ x.2)).2))).2 - (D'.cutF (v₂₃ x.2)).2 := by
  rw [hC.cut_mixing, hC.glue_eq, ← hD.cut]
  have h1 := hB.glue (x.1, (D.cut x.2).1)
  have h2 := hA.glue (B.glue (x.1, (D.cut x.2).1), (D.cut x.2).2)
  rw [h1] at h2
  rw [← h2, ← h1, ← hA.cut, ← hB.cut, ← hB.cut]
  exact ⟨map_sub v₂ _ _, map_sub v₂ _ _, map_sub v₃ _ _⟩

end Values

section Lp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace C] [BorelSpace C]
  [BoundarylessManifold I₀ C] [SigmaCompactSpace C] [T2Space C] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The values of functions which are cut off. -/
private theorem ae_cut {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
    (h : T₁.IsSharedCutoff T j δ χ χ') {f : Lp W 2 T.volume} {g : M → W} (hf : f =ᵐ[T.volume] g) :
    h.cutLp W f =ᵐ[T₁.volume] fun x => χ x • g (j x) := by
  filter_upwards [h.coeFn_cutLp f, h.toIsIdentification.ae_comp hf] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ j.source
  · rw [h2 hx]
  · rw [h.eq_zero hx, zero_smul, zero_smul]

omit [T2Space C] in
/-- The values of functions on the cylinder which are translated twice. -/
private theorem ae_moved {i : OpenPartialHomeomorph C C} (hi : T₀.IsIdentification T₀ i)
    (hs : i.source = univ) (ht : i.target = univ) {f : Lp W 2 T₀.volume} {g : C → W}
    (hf : f =ᵐ[T₀.volume] g) : hi.lpEquiv W hs ht (hi.lpEquiv W hs ht f) =ᵐ[T₀.volume]
      fun p => g (i (i p)) := by
  have h1 {f : Lp W 2 T₀.volume} {g : C → W} (hf : f =ᵐ[T₀.volume] g) :
      hi.lpEquiv W hs ht f =ᵐ[T₀.volume] fun p => g (i p) := by
    filter_upwards [hi.coeFn_lpEquiv hs ht f, hi.ae_comp hf] with p h2 h3
    exact h2.trans (h3 (hs ▸ mem_univ p))
  exact h1 (g := fun p => g (i p)) (h1 hf)

omit [T2Space C] in
/-- The values of functions on the cylinder which are translated back twice. -/
private theorem ae_moved_symm {i : OpenPartialHomeomorph C C} (hi : T₀.IsIdentification T₀ i)
    (hs : i.source = univ) (ht : i.target = univ) {f : Lp W 2 T₀.volume} {g : C → W}
    (hf : f =ᵐ[T₀.volume] g) : (hi.lpEquiv W hs ht).symm ((hi.lpEquiv W hs ht).symm f)
      =ᵐ[T₀.volume] fun p => g (i.symm (i.symm p)) :=
  ae_moved hi.symm ht hs hf

variable {X : LongNeck T₁ s T₂ s' T r} {Y : LongNeck T₁ t T₀ h T₁ a} {Z : LongNeck T₂ t' T₀ h' T₂ r}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V} {F₀ : MetricBundle T₀ V}
  [T2Space M] [T2Space L] [T2Space R]
  (hA : F₁.IsIdentification F X.left) (hA' : F₂.IsIdentification F X.right)
  (hB : F₁.IsIdentification F₁ Y.left) (hB' : F₀.IsIdentification F₁ Y.right)
  (hD : F₂.IsIdentification F₂ Z.left) (hD' : F₀.IsIdentification F₂ Z.right)
  {i : OpenPartialHomeomorph C C} (hi : F₀.IsIdentification F₀ i) (hs : i.source = univ)
  (ht : i.target = univ)

variable (Z W) in
/-- The right half is cut into the cylinder, which is translated, and the right half. -/
private def movedPieces : Pieces F₂.jets (Lp W 2 T₂.volume) (F₀.jets × F₂.jets)
    (Lp W 2 T₀.volume × Lp W 2 T₂.volume) :=
  ((Z.pieces W hD hD').carry ((hi.jetEquiv hs ht).trans (hi.jetEquiv hs ht))
    ((hi.toIsIdentification.lpEquiv W hs ht).trans (hi.toIsIdentification.lpEquiv W hs ht))).swap

private theorem hasValues : HasValues (X.pieces W hA hA') (X.pieces V hA hA') F.jetValue F₁.jetValue
    F₂.jetValue where
  cut u := Prod.ext (X.isSharedCutoff.jetValue_cutJets hA u)
    (X.swap.isSharedCutoff.jetValue_cutJets hA' u)
  glue v := (map_add F.jetValue _ _).trans (congrArg₂ (· + ·)
    (X.isSharedCutoff.symm.jetValue_cutJets hA.symm v.1)
      (X.swap.isSharedCutoff.symm.jetValue_cutJets hA'.symm v.2))

private theorem hasValues_moved : HasValues (movedPieces W Z hD hD' hi hs ht)
    (movedPieces V Z hD hD' hi hs ht) F₂.jetValue F₀.jetValue F₂.jetValue where
  cut u := by
    have h1 := (hasValues (W := W) hD hD').cut u
    refine Prod.ext ?_ (congrArg Prod.fst h1)
    exact (hi.jetValue_jetEquiv hs ht _).trans (congrArg _ ((hi.jetValue_jetEquiv hs ht _).trans
      (congrArg _ (congrArg Prod.snd h1))))
  glue v := by
    refine ((hasValues (W := W) hD hD').glue _).trans (congrArg _ (Prod.ext rfl ?_))
    exact (hi.symm.jetValue_jetEquiv ht hs _).trans (congrArg _ (hi.symm.jetValue_jetEquiv ht hs _))

namespace IsShared

variable (e : IsShared X Y Z fun p => i (i p))
include e

/-- To glue and to cut the last two pieces of a function changes nothing. -/
private theorem cutF_glueF (f : Lp W 2 T.volume) :
    (movedPieces W Z hD hD' hi hs ht).cutF ((movedPieces W Z hD hD' hi hs ht).glueF
      (((Y.pieces W hB hB').cutF ((X.pieces W hA hA').cutF f).1).2,
        ((X.pieces W hA hA').cutF f).2)) =
        (((Y.pieces W hB hB').cutF ((X.pieces W hA hA').cutF f).1).2,
          ((X.pieces W hA hA').cutF f).2) := by
  have hj p : i.symm (i.symm (i (i p))) = p := by
    rw [i.left_inv (hs ▸ mem_univ _), i.left_inv (hs ▸ mem_univ _)]
  have hj' p : i (i (i.symm (i.symm p))) = p := by
    rw [i.right_inv (ht ▸ mem_univ _), i.right_inv (ht ▸ mem_univ _)]
  have r1 := ae_cut Y.swap.isSharedCutoff (ae_cut X.isSharedCutoff (ae_eq_refl f))
  have r2 := ae_cut X.swap.isSharedCutoff (ae_eq_refl f)
  have r3 := ((Lp.coeFn_add _ _).trans ((ae_cut Z.isSharedCutoff.symm r2).add
    (ae_cut Z.swap.isSharedCutoff.symm (ae_moved_symm hi.toIsIdentification hs ht r1)))).trans
      (.of_eq (g := joined Z (fun p => i.symm (i.symm p)) (fun z => neckLeft (s' z / r - 1) •
        f (X.right z)) (toCylinder X Y f)) (funext fun z => by
          rw [Pi.add_apply, e.isSelf_right.left_symm_apply]
          rfl))
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · exact (ae_moved hi.toIsIdentification hs ht (ae_cut Z.swap.isSharedCutoff r3)).trans
      (EventuallyEq.trans (.of_eq (funext (e.smul_joined_apply hj f))) r1.symm)
  · refine (ae_cut Z.isSharedCutoff r3).trans
      (EventuallyEq.trans (.of_eq (funext fun z => ?_)) r2.symm)
    rw [e.isSelf_right.left_apply]
    exact e.smul_joined hj hj' f z

/-- To glue and to cut the last two pieces does not change the glued function. -/
private theorem glueF_cutF (f₁ : Lp W 2 T₁.volume) (f : Lp W 2 T₀.volume × Lp W 2 T₂.volume) :
    (X.pieces W hA hA').glueF ((Y.pieces W hB hB').glueF (f₁,
      ((movedPieces W Z hD hD' hi hs ht).cutF ((movedPieces W Z hD hD' hi hs ht).glueF f)).1),
        ((movedPieces W Z hD hD' hi hs ht).cutF
        ((movedPieces W Z hD hD' hi hs ht).glueF f)).2) =
      (X.pieces W hA hA').glueF ((Y.pieces W hB hB').glueF (f₁, f.1), f.2) := by
  have hj p : i.symm (i.symm (i (i p))) = p := by
    rw [i.left_inv (hs ▸ mem_univ _), i.left_inv (hs ▸ mem_univ _)]
  have hj' p : i (i (i.symm (i.symm p))) = p := by
    rw [i.right_inv (ht ▸ mem_univ _), i.right_inv (ht ▸ mem_univ _)]
  have r1 := ((Lp.coeFn_add _ _).trans ((ae_cut Z.isSharedCutoff.symm (ae_eq_refl f.2)).add
    (ae_cut Z.swap.isSharedCutoff.symm (ae_moved_symm hi.toIsIdentification hs ht
      (ae_eq_refl f.1))))).trans (.of_eq (g := joined Z (fun p => i.symm (i.symm p)) f.2 f.1)
        (funext fun z => by
          rw [Pi.add_apply, e.isSelf_right.left_symm_apply]
          rfl))
  have r2 := ae_moved hi.toIsIdentification hs ht (ae_cut Z.swap.isSharedCutoff r1)
  have r3 := ae_cut Z.isSharedCutoff r1
  have r4 {w : Lp W 2 T₀.volume} {g : C → W} (hw : w =ᵐ[T₀.volume] g) {w' : Lp W 2 T₂.volume}
      {g' : R → W} (hw' : w' =ᵐ[T₂.volume] g') :
      (X.pieces W hA hA').glueF ((Y.pieces W hB hB').glueF (f₁, w), w') =ᵐ[T.volume] fun y =>
        neckLeft (X.time y / r) • neckLeft (Y.time (X.left.symm y) / a) • f₁ (X.left.symm y) +
          (neckLeft (X.time y / r) • neckLeft (Y.swap.time (X.left.symm y) / a) •
            g (Y.right.symm (X.left.symm y)) +
          neckLeft (X.swap.time y / r) • g' (X.right.symm y)) := by
    refine ((Lp.coeFn_add _ _).trans ((ae_cut X.isSharedCutoff.symm ((Lp.coeFn_add _ _).trans
      ((ae_cut Y.isSharedCutoff.symm (ae_eq_refl f₁)).add
        (ae_cut Y.swap.isSharedCutoff.symm hw)))).add
          (ae_cut X.swap.isSharedCutoff.symm hw'))).trans (.of_eq (funext fun y => ?_))
    rw [Pi.add_apply, Pi.add_apply, smul_add, add_assoc, e.isSelf_left.left_symm_apply]
    rfl
  refine Lp.ext ((r4 r2 r3).trans (EventuallyEq.trans (.of_eq (funext fun y => ?_))
    (r4 (ae_eq_refl f.1) (ae_eq_refl f.2)).symm))
  rw [e.isSelf_right.left_apply]
  exact congrArg _ (e.smul_add_smul hj hj' f.1 f.2 y)

/-- Functions on the left half and on the right half are glued to a function on the manifold. -/
private theorem cutF_glueF_cutF (f₁ : Lp W 2 T₁.volume) (f : Lp W 2 T₂.volume) :
    ((Y.pieces W hB hB').cutF ((X.pieces W hA hA').cutF ((X.pieces W hA hA').glueF
      ((Y.pieces W hB hB').glueF (f₁, ((movedPieces W Z hD hD' hi hs ht).cutF f).1),
        ((movedPieces W Z hD hD' hi hs ht).cutF f).2))).1).2 =
      ((Y.pieces W hB hB').cutF ((Y.pieces W hB hB').glueF
        (f₁, ((movedPieces W Z hD hD' hi hs ht).cutF f).1))).2 ∧
    ∀ᵐ z ∂T₂.volume, 0 < t' z → ((X.pieces W hA hA').cutF ((X.pieces W hA hA').glueF
      ((Y.pieces W hB hB').glueF (f₁, ((movedPieces W Z hD hD' hi hs ht).cutF f).1),
        ((movedPieces W Z hD hD' hi hs ht).cutF f).2))).2 z =
      ((movedPieces W Z hD hD' hi hs ht).cutF f).2 z := by
  have hj' p : i (i (i.symm (i.symm p))) = p := by
    rw [i.right_inv (ht ▸ mem_univ _), i.right_inv (ht ▸ mem_univ _)]
  have r1 := ae_moved hi.toIsIdentification hs ht (ae_cut Z.swap.isSharedCutoff (ae_eq_refl f))
  have r2 := ae_cut Z.isSharedCutoff (ae_eq_refl f)
  have r3 := ((Lp.coeFn_add _ _).trans ((ae_cut Y.isSharedCutoff.symm (ae_eq_refl f₁)).add
    (ae_cut Y.swap.isSharedCutoff.symm r1))).trans (.of_eq (g := onLeft Y Z (fun p => i (i p)) f₁ f)
      (funext fun x => by
        rw [Pi.add_apply, e.isSelf_left.left_symm_apply]
        rfl))
  have r4 := ((Lp.coeFn_add _ _).trans ((ae_cut X.isSharedCutoff.symm r3).add
    (ae_cut X.swap.isSharedCutoff.symm r2))).trans
      (.of_eq (g := onWhole X Y Z (fun p => i (i p)) f₁ f) (funext fun x => by
        rw [Pi.add_apply, e.isSelf_right.left_apply]
        rfl))
  refine ⟨Lp.ext ?_, ?_⟩
  · exact (ae_cut Y.swap.isSharedCutoff (ae_cut X.isSharedCutoff r4)).trans
      (EventuallyEq.trans (.of_eq (funext (e.toCylinder_onWhole f₁ f)))
        (ae_cut Y.swap.isSharedCutoff r3).symm)
  · filter_upwards [ae_cut X.swap.isSharedCutoff r4, r2] with z h1 h2 hz
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [e.isSelf_right.left_apply]
    exact e.smul_onWhole hj' f₁ f hz

/-- **The first half may be cut off with a part of the cylinder.** -/
theorem exists_isRecut (hr : neckSlope ≤ r) (ha : neckSlope ≤ a) :
    ∃ C, Pieces.IsRecut (X.pieces W hA hA') (Y.pieces W hB hB') C
      (movedPieces W Z hD hD' hi hs ht) ∧ C.IsBoundedBy (4 ^ 3) := by
  have h1 := Pieces.exists_isRecut (c := 4) (HasValues.cut_glue (hasValues (W := W) hA hA')
    (hasValues hB hB') (hasValues_moved hD hD' hi hs ht) F₀.injective_jetValue F₂.injective_jetValue
      (e.cutF_glueF hA hA' hB hB' hD hD' hi hs ht))
  exact h1 (e.cutF_glueF hA hA' hB hB' hD hD' hi hs ht)
    (e.glueF_cutF hA hA' hB hB' hD hD' hi hs ht) (isBoundedBy_pieces hr) (isBoundedBy_pieces ha)
      (isBoundedBy_pieces hr).carry.swap (by norm_num)

/-- The sections which are cut live near the place on the cylinder and not on the end. -/
theorem cut_mixing {C : Pieces F.jets (Lp W 2 T.volume) (F₁.jets × F₂.jets)
      (Lp W 2 T₁.volume × Lp W 2 T₂.volume)} (hC : Pieces.IsRecut (X.pieces W hA hA')
        (Y.pieces W hB hB') C (movedPieces W Z hD hD' hi hs ht)) (v : F₁.jets × F₂.jets) :
    ((movedPieces W Z hD hD' hi hs ht).cut (C.mixing v)).1 = (Y.pieces W hB hB').mixing
      (v.1, ((movedPieces W Z hD hD' hi hs ht).cut v.2).1) ∧ ∀ᵐ z ∂T₂.volume, 0 < t' z →
        F₂.jetValue ((movedPieces W Z hD hD' hi hs ht).cut (C.mixing v)).2 z = 0 := by
  have h1 := HasValues.cut_mixing (hasValues hA hA') (hasValues hB hB')
    (hasValues_moved hD hD' hi hs ht) hC v
  have h2 := e.cutF_glueF_cutF hA hA' hB hB' hD hD' hi hs ht (F₁.jetValue v.1) (F₂.jetValue v.2)
  by_contra hG
  obtain ⟨g1, g2, g3⟩ := h1
  obtain ⟨k1, k2⟩ := h2
  refine hG ⟨F₀.injective_jetValue (g1.trans ((congrArg (· - _) k1).trans g2.symm)), ?_⟩
  rw [g3]
  filter_upwards [Lp.coeFn_sub (((X.pieces V hA hA').cutF _).2)
    ((movedPieces V Z hD hD' hi hs ht).cutF (F₂.jetValue v.2)).2, k2] with z k3 k4 hz
  rw [k3, Pi.sub_apply, k4 hz, sub_self]

end IsShared

omit hA hA' hB hB' hi hs ht in
/-- A section which vanishes on an end has no part on the cylinder. -/
private theorem snd_cut_eq_zero (hZ : ∀ z, Z.time z = t' z - r) {J : F₂.jets}
    (hJ : ∀ᵐ z ∂T₂.volume, 0 < t' z → F₂.jetValue J z = 0) : ((Z.pieces W hD hD').cut J).2 = 0 := by
  refine (injective_iff_map_eq_zero _).1 F₀.injective_jetValue _ (Lp.ext ?_)
  refine (ae_cut Z.swap.isSharedCutoff (ae_eq_refl (F₂.jetValue J))).trans
    (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  filter_upwards [Z.isNeckHalf_right.toIsIdentification.ae_comp hJ] with p h1
  by_cases hp : p ∈ Z.right.source
  · have h2 : -Z.time (Z.right p) < r := Z.isNeckHalf_right.target_eq.subset (Z.right.map_source hp)
    rw [hZ] at h2
    exact (congrArg _ (h1 hp (by linarith))).trans (smul_zero _)
  · rw [Z.swap.isSharedCutoff.eq_zero hp, zero_smul, Pi.zero_apply]

end Lp

section Families

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) n} {r : ι → ℝ}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [∀ i, BoundarylessManifold I (M i)]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace C] [BorelSpace C]
  [BoundarylessManifold I₀ C] [SigmaCompactSpace C] [T2Space C] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : ∀ i, MetricBundle (T i) V} {F₁ : MetricBundle T₁ V}
  {F₂ : MetricBundle T₂ V} {F₀ : MetricBundle T₀ V} {X : ∀ i, LongNeck T₁ s T₂ s' (T i) (r i)}
  {Y : ∀ a : Ioi (0 : ℝ), LongNeck T₁ t T₀ h T₁ a}
  {Z : ∀ a : Ioi (0 : ℝ), LongNeck T₂ t' T₀ h' T₂ a} {j : Ioi (0 : ℝ) → OpenPartialHomeomorph C C}

/-- **Two ends which are joined in longer and longer necks.** -/
theorem areJoined (hA : ∀ i, F₁.IsIdentification (F i) (X i).left)
    (hA' : ∀ i, F₂.IsIdentification (F i) (X i).right) (hB : ∀ a, F₁.IsIdentification F₁ (Y a).left)
    (hB' : ∀ a, F₀.IsIdentification F₁ (Y a).right) (hD : ∀ a, F₂.IsIdentification F₂ (Z a).left)
    (hD' : ∀ a, F₀.IsIdentification F₂ (Z a).right) (hZ : ∀ a z, (Z a).time z = t' z - a)
    (hj : ∀ a, F₀.IsIdentification F₀ (j a)) (hs : ∀ a, (j a).source = univ)
    (ht : ∀ a, (j a).target = univ) (hr : Tendsto r l atTop)
    (e : ∀ a, ∀ᶠ i in l, IsShared (X i) (Y a) (Z ⟨r i, (X i).pos⟩) fun p => j a (j a p)) :
    AreJoined l atTop (fun i => (X i).pieces W (hA i) (hA' i))
      (fun a => (Y a).pieces W (hB a) (hB' a)) (fun a => (Z a).pieces W (hD a) (hD' a)) fun a i =>
        ((Z ⟨r i, (X i).pos⟩).pieces W (hD _) (hD' _)).carry
          (((hj a).jetEquiv (hs a) (ht a)).trans ((hj a).jetEquiv (hs a) (ht a)))
          (((hj a).toIsIdentification.lpEquiv W (hs a) (ht a)).trans
            ((hj a).toIsIdentification.lpEquiv W (hs a) (ht a))) := by
  refine ⟨4 ^ 3, ?_⟩
  filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope] with a ha
  filter_upwards [e a, hr.eventually_ge_atTop neckSlope] with i hi hri
  have h1 := hi.exists_isRecut (W := W) (hA i) (hA' i) (hB a) (hB' a) (hD _) (hD' _) (hj a) (hs a)
    (ht a) hri ha
  obtain ⟨C, hC, hC'⟩ := h1
  refine ⟨C, hC', hC, fun v => ?_⟩
  have h2 := hi.cut_mixing (hA i) (hA' i) (hB a) (hB' a) (hD _) (hD' _) (hj a) (hs a) (ht a) hC v
  exact ⟨h2.1, fun b => snd_cut_eq_zero (hD b) (hD' b) (hZ b) h2.2⟩

end Families

end LongNeck

end FurtherProofs.InstantonKnot
