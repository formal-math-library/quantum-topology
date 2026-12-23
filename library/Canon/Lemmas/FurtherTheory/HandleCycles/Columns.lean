import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Rows of columns

The part of the plane between two graphs `edge ≤ top` and their mirror images is a row of vertical
columns, two over each abscissa.  An increasing bijection of the line extends to a homeomorphism of
two such rows which is affine on every column, if it matches the zeros of the lower graphs.

## Main results

* `FurtherTheory.HandleCycles.exists_orderIso`: increasing bijections of the line with prescribed
  values at finitely many points.
* `FurtherTheory.HandleCycles.IsStretch.exists_homeomorph`: the homeomorphism.
-/

open Set Filter Topology

noncomputable section

namespace FurtherTheory.HandleCycles

/-- An increasing bijection of the line, changed beyond a point, takes a prescribed value there. -/
theorem exists_orderIso_eqOn (X : ℝ ≃o ℝ) {m p q : ℝ} (hp : m < p) (hq : X m < q) :
    ∃ Y : ℝ ≃o ℝ, (∀ x ≤ m, Y x = X x) ∧ Y p = q := by
  have hp' : 0 < X p - X m := sub_pos.2 (X.strictMono hp)
  obtain ⟨s, hs, hsq⟩ : ∃ s, 0 < s ∧ s * (X p - X m) = q - X m :=
    ⟨_, div_pos (sub_pos.2 hq) hp', div_mul_cancel₀ _ hp'.ne'⟩
  have hf : StrictMono fun y => min y (X m) + s * max (y - X m) 0 := fun y z h => by
    rcases le_or_gt (X m) y with h1 | h1
    · have h2 : X m ≤ z := h1.trans h.le
      simp only [min_eq_right, max_eq_left, h1, h2, sub_nonneg]
      gcongr
    · exact add_lt_add_of_lt_of_le (by simp [h1, h])
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith)) hs.le)
  refine ⟨X.trans (hf.orderIsoOfRightInverse _ (fun y => min y (X m) + s⁻¹ * max (y - X m) 0)
    fun y => ?_), fun x hx => ?_, ?_⟩
  · rcases le_total (X m) y with h | h
    · have : 0 ≤ s⁻¹ * (y - X m) := mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 h)
      simp [h, this, hs.ne']
    · simp [h]
  · simp [hx]
  · simp [hp'.le, hp.le, hsq]

/-- An increasing bijection of the line takes prescribed increasing values at finitely many
points. -/
theorem exists_orderIso {ι : Type*} [LinearOrder ι] [Fintype ι] {p q : ι → ℝ} (hp : StrictMono p)
    (hq : StrictMono q) : ∃ X : ℝ ≃o ℝ, ∀ i, X (p i) = q i := by
  suffices h : ∀ s : Finset ι, ∃ X : ℝ ≃o ℝ, ∀ i ∈ s, X (p i) = q i by
    obtain ⟨X, hX⟩ := h Finset.univ
    exact ⟨X, fun i => hX i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact ⟨OrderIso.refl ℝ, by simp⟩
  | insert i s hi ih =>
    obtain ⟨X, hX⟩ := ih
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨OrderIso.addRight (q i - p i), by simp⟩
    · obtain ⟨Y, hY, hYi⟩ := exists_orderIso_eqOn X (hp (hi _ (s.max'_mem hs)))
        (hX _ (s.max'_mem hs) ▸ hq (hi _ (s.max'_mem hs)))
      refine ⟨Y, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hYi
      · rw [hY _ (hp.monotone (s.le_max' _ hj)), hX j hj]

/-- The columns between the graphs of `edge` and `top` over `[l, r]` shrink to points at both ends,
and only there. -/
structure IsRow (l r : ℝ) (edge top : ℝ → ℝ) : Prop where
  continuous_edge : Continuous edge
  continuous_top : Continuous top
  edge_nonneg : ∀ x, 0 ≤ edge x
  edge_lt_top : ∀ x ∈ Ioo l r, edge x < top x
  left : edge l = 0 ∧ top l = 0
  right : edge r = 0 ∧ top r = 0

/-- The part of the plane between two graphs over `[l, r]` and their mirror images. -/
def row (l r : ℝ) (edge top : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 ∈ Icc l r ∧ edge (w 0) ≤ |w 1| ∧ |w 1| ≤ top (w 0)}

/-- The increasing bijection `X` of the line matches two rows. -/
structure IsStretch (l r : ℝ) (edge top : ℝ → ℝ) (l' r' : ℝ) (edge' top' : ℝ → ℝ) (X : ℝ ≃o ℝ) :
    Prop where
  source : IsRow l r edge top
  target : IsRow l' r' edge' top'
  map_left : X l = l'
  map_right : X r = r'
  edge_iff : ∀ x, edge x = 0 ↔ edge' (X x) = 0

/-- The affine map of the columns, on distances from the axis. -/
def columnMap (edge top edge' top' : ℝ → ℝ) (X : ℝ ≃o ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  edge' (X (w 0)) +
    (|w 1| - edge (w 0)) * ((top' (X (w 0)) - edge' (X (w 0))) / (top (w 0) - edge (w 0)))

/-- The map of the plane which is affine on the columns. -/
def stretch (edge top edge' top' : ℝ → ℝ) (X : ℝ ≃o ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[X (w 0), SignType.sign (w 1) * columnMap edge top edge' top' X w]

variable {l r l' r' : ℝ} {edge top edge' top' : ℝ → ℝ} {X : ℝ ≃o ℝ}
  {w : EuclideanSpace ℝ (Fin 2)}

/-- The lower graph vanishes under a point of the axis. -/
theorem IsRow.edge_eq_zero (h : IsRow l r edge top) (hw : w ∈ row l r edge top) (h1 : w 1 = 0) :
    edge (w 0) = 0 :=
  (hw.2.1.trans_eq (by rw [h1, abs_zero])).antisymm (h.edge_nonneg _)

namespace IsStretch

variable (h : IsStretch l r edge top l' r' edge' top' X)
include h

/-- The inverse bijection. -/
theorem symm : IsStretch l' r' edge' top' l r edge top X.symm where
  source := h.target
  target := h.source
  map_left := by rw [← h.map_left, X.symm_apply_apply]
  map_right := by rw [← h.map_right, X.symm_apply_apply]
  edge_iff x := by rw [h.edge_iff, X.apply_symm_apply]

/-- Columns are proper on both sides or points on both sides. -/
theorem proper_or_point {x : ℝ} (hx : x ∈ Icc l r) :
    x ∈ Ioo l r ∧ 0 < top x - edge x ∧ 0 < top' (X x) - edge' (X x) ∨
      edge x = 0 ∧ top x = 0 ∧ edge' (X x) = 0 ∧ top' (X x) = 0 := by
  rcases hx.1.eq_or_lt with rfl | h0
  · exact .inr ⟨h.source.left.1, h.source.left.2, h.map_left ▸ h.target.left⟩
  rcases hx.2.eq_or_lt with rfl | h1
  · exact .inr ⟨h.source.right.1, h.source.right.2, h.map_right ▸ h.target.right⟩
  · exact .inl ⟨⟨h0, h1⟩, sub_pos.2 (h.source.edge_lt_top _ ⟨h0, h1⟩), sub_pos.2
      (h.target.edge_lt_top _ ⟨h.map_left ▸ X.strictMono h0, h.map_right ▸ X.strictMono h1⟩)⟩

/-- Off the axis columns are proper. -/
theorem proper (hw : w ∈ row l r edge top) (h1 : w 1 ≠ 0) :
    w 0 ∈ Ioo l r ∧ 0 < top (w 0) - edge (w 0) ∧ 0 < top' (X (w 0)) - edge' (X (w 0)) :=
  (h.proper_or_point hw.1).resolve_right fun h0 =>
    (abs_pos.2 h1).not_ge (hw.2.2.trans_eq h0.2.1)

/-- The affine map goes into the column. -/
theorem columnMap_mem (hw : w ∈ row l r edge top) :
    columnMap edge top edge' top' X w ∈ Icc (edge' (X (w 0))) (top' (X (w 0))) := by
  rcases h.proper_or_point hw.1 with ⟨-, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.2 hw.2.1) (div_nonneg h2.le h1.le)), ?_⟩
    rw [columnMap, ← le_sub_iff_add_le', mul_div_assoc', div_le_iff₀ h1, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hw.2.2]) h2.le
  · simp [columnMap, h1, h2, h3, h4]

/-- The affine map is positive off the axis. -/
theorem columnMap_pos (hw : w ∈ row l r edge top) (h1 : w 1 ≠ 0) :
    0 < columnMap edge top edge' top' X w := by
  obtain ⟨-, h2, h3⟩ := h.proper hw h1
  rcases (h.target.edge_nonneg (X (w 0))).eq_or_lt with he | he
  · rw [columnMap, ← he, (h.edge_iff _).2 he.symm, sub_zero, zero_add]
    rw [(h.edge_iff _).2 he.symm] at h2
    rw [← he] at h3
    exact mul_pos (abs_pos.2 h1) (div_pos h3 h2)
  · exact he.trans_le (h.columnMap_mem hw).1

/-- The affine map vanishes on the axis. -/
theorem columnMap_eq_zero (hw : w ∈ row l r edge top) (h1 : w 1 = 0) :
    columnMap edge top edge' top' X w = 0 := by
  have he := h.source.edge_eq_zero hw h1
  rw [columnMap, h1, he, (h.edge_iff _).1 he, abs_zero, sub_zero, zero_mul, add_zero]

/-- The affine maps of proper columns vary continuously. -/
theorem continuousAt_columnMap (hw : w 0 ∈ Ioo l r) :
    ContinuousAt (columnMap edge top edge' top' X) w := by
  have h0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 0 := by fun_prop
  have h1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => |w 1| := by fun_prop
  have hX := X.continuous.comp h0
  exact (h.target.continuous_edge.comp hX).continuousAt.add
    ((h1.sub (h.source.continuous_edge.comp h0)).continuousAt.mul
      (((h.target.continuous_top.comp hX).sub (h.target.continuous_edge.comp hX)).continuousAt.div
        ((h.source.continuous_top.comp h0).sub (h.source.continuous_edge.comp h0)).continuousAt
        (sub_pos.2 (h.source.edge_lt_top _ hw)).ne'))

/-- Near the axis the affine maps are small. -/
theorem tendsto_columnMap (hw : w ∈ row l r edge top) (h1 : w 1 = 0) :
    Tendsto (columnMap edge top edge' top' X) (𝓝[row l r edge top] w) (𝓝 0) := by
  rcases h.proper_or_point hw.1 with ⟨h0, -, -⟩ | ⟨-, -, -, h4⟩
  · rw [← h.columnMap_eq_zero hw h1]
    exact (h.continuousAt_columnMap h0).tendsto.mono_left nhdsWithin_le_nhds
  · have hc : Continuous fun w : EuclideanSpace ℝ (Fin 2) => top' (X (w 0)) :=
      h.target.continuous_top.comp (X.continuous.comp (by fun_prop))
    refine squeeze_zero' ?_ ?_ (h4 ▸ (hc.tendsto w).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (h.target.edge_nonneg _).trans (h.columnMap_mem hv).1
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (h.columnMap_mem hv).2

/-- The map of the row is continuous. -/
theorem continuousOn_stretch :
    ContinuousOn (stretch edge top edge' top' X) (row l r edge top) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact (X.continuous.comp (by fun_prop)).continuousOn
  intro w hw
  change ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) =>
    (SignType.sign (w 1) : ℝ) * columnMap edge top edge' top' X w) _ w
  by_cases h1 : w 1 = 0
  · rw [ContinuousWithinAt, h.columnMap_eq_zero hw h1, mul_zero]
    refine squeeze_zero_norm (fun v => ?_) (by simpa using (h.tendsto_columnMap hw h1).norm)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rcases lt_trichotomy (v 1) 0 with h | h | h <;> simp [h]
  · have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) => (SignType.sign (w 1) : ℝ)) w :=
      (continuous_of_discreteTopology (f := fun s : SignType => (s : ℝ))).continuousAt.comp
        ((continuousAt_sign_of_ne_zero h1).comp
          (f := fun w : EuclideanSpace ℝ (Fin 2) => w 1) (by fun_prop))
    exact (hc.mul (h.continuousAt_columnMap (h.proper hw h1).1)).continuousWithinAt

/-- The map keeps the sides of the axis. -/
theorem sign_stretch (hw : w ∈ row l r edge top) :
    SignType.sign (stretch edge top edge' top' X w 1) = SignType.sign (w 1) := by
  change SignType.sign ((SignType.sign (w 1) : ℝ) * columnMap edge top edge' top' X w) = _
  by_cases h1 : w 1 = 0
  · simp [h1]
  · rw [sign_mul, sign_pos (h.columnMap_pos hw h1), mul_one]
    rcases lt_or_gt_of_ne h1 with h | h <;> simp [h]

/-- The distance of the image from the axis. -/
theorem abs_stretch (hw : w ∈ row l r edge top) :
    |stretch edge top edge' top' X w 1| = columnMap edge top edge' top' X w := by
  change |(SignType.sign (w 1) : ℝ) * columnMap edge top edge' top' X w| = _
  by_cases h1 : w 1 = 0
  · rw [h.columnMap_eq_zero hw h1, mul_zero, abs_zero]
  · have := h.columnMap_pos hw h1
    rcases lt_or_gt_of_ne h1 with h | h <;> simp [h, this.le]

/-- The map sends row to row. -/
theorem stretch_mem (hw : w ∈ row l r edge top) :
    stretch edge top edge' top' X w ∈ row l' r' edge' top' :=
  ⟨⟨h.map_left ▸ X.monotone hw.1.1, h.map_right ▸ X.monotone hw.1.2⟩, by
    rw [h.abs_stretch hw]
    exact h.columnMap_mem hw⟩

/-- The inverse map. -/
theorem stretch_stretch (hw : w ∈ row l r edge top) :
    stretch edge' top' edge top X.symm (stretch edge top edge' top' X w) = w := by
  ext i
  fin_cases i
  · exact X.symm_apply_apply (w 0)
  change (SignType.sign (stretch edge top edge' top' X w 1) : ℝ) *
    columnMap edge' top' edge top X.symm (stretch edge top edge' top' X w) = w 1
  rw [h.sign_stretch hw]
  by_cases h1 : w 1 = 0
  · simp [h1]
  obtain ⟨-, h2, h3⟩ := h.proper hw h1
  have h0 : stretch edge top edge' top' X w 0 = X (w 0) := rfl
  rw [columnMap, h.abs_stretch hw, h0, X.symm_apply_apply, columnMap, add_sub_cancel_left,
    mul_assoc, div_mul_div_cancel₀ h2.ne', div_self h3.ne', mul_one, add_sub_cancel, sign_mul_abs]

/-- Points on the lower graph go to such. -/
theorem columnMap_eq_edge_iff (hw : w ∈ row l r edge top) :
    columnMap edge top edge' top' X w = edge' (X (w 0)) ↔ |w 1| = edge (w 0) := by
  rcases h.proper_or_point hw.1 with ⟨-, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · rw [columnMap, add_eq_left, mul_eq_zero, or_iff_left (div_ne_zero h3.ne' h2.ne'), sub_eq_zero]
  · have : |w 1| = 0 := (hw.2.2.trans_eq h2).antisymm (abs_nonneg _)
    simp [columnMap, h1, h2, h3, h4, this]

/-- Points on the upper graph go to such. -/
theorem columnMap_eq_top_iff (hw : w ∈ row l r edge top) :
    columnMap edge top edge' top' X w = top' (X (w 0)) ↔ |w 1| = top (w 0) := by
  rcases h.proper_or_point hw.1 with ⟨-, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · rw [columnMap, ← eq_sub_iff_add_eq', mul_div_assoc', div_eq_iff h2.ne', mul_comm,
      mul_right_inj' h3.ne', sub_left_inj]
  · have : |w 1| = 0 := (hw.2.2.trans_eq h2).antisymm (abs_nonneg _)
    simp [columnMap, h1, h2, h3, h4, this]

/-- **Rows of columns are homeomorphic**, by a map over the bijection of the line which keeps the
sides of the axis and both graphs. -/
theorem exists_homeomorph :
    ∃ e : row l r edge top ≃ₜ row l' r' edge' top', ∀ w,
      (e w : EuclideanSpace ℝ (Fin 2)) 0 = X ((w : EuclideanSpace ℝ (Fin 2)) 0) ∧
      SignType.sign ((e w : EuclideanSpace ℝ (Fin 2)) 1) =
        SignType.sign ((w : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (|(e w : EuclideanSpace ℝ (Fin 2)) 1| = edge' (X ((w : EuclideanSpace ℝ (Fin 2)) 0)) ↔
        |(w : EuclideanSpace ℝ (Fin 2)) 1| = edge ((w : EuclideanSpace ℝ (Fin 2)) 0)) ∧
      (|(e w : EuclideanSpace ℝ (Fin 2)) 1| = top' (X ((w : EuclideanSpace ℝ (Fin 2)) 0)) ↔
        |(w : EuclideanSpace ℝ (Fin 2)) 1| = top ((w : EuclideanSpace ℝ (Fin 2)) 0)) :=
  ⟨⟨⟨fun w => ⟨_, h.stretch_mem w.2⟩, fun w => ⟨_, h.symm.stretch_mem w.2⟩,
    fun w => Subtype.ext (h.stretch_stretch w.2),
    fun w => Subtype.ext (h.symm.stretch_stretch w.2)⟩,
    h.continuousOn_stretch.domRestrict.subtype_mk _,
    h.symm.continuousOn_stretch.domRestrict.subtype_mk _⟩, fun w => ⟨rfl, h.sign_stretch w.2, by
      rw [← h.columnMap_eq_edge_iff w.2, ← h.abs_stretch w.2]
      rfl, by
      rw [← h.columnMap_eq_top_iff w.2, ← h.abs_stretch w.2]
      rfl⟩⟩

end IsStretch

end FurtherTheory.HandleCycles

end
