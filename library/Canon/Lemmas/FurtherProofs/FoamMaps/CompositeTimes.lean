/-
Times and sections on the neck of a composite of foams.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.FoamMaps.Joined
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange

/-!
# Times and sections on the neck of a composite

Let a cobordism consist of two others, with a neck between them.  On its ends the times are those of
the two parts, and a section of a joined bundle is the same on the neck and on the ends of the parts
which make it up.

## Main results

* `FurtherProofs.FoamMaps.Composite.chart_early`, `chart_late`: the neck and the ends of the two
  parts.
* `FurtherProofs.FoamMaps.Composite.early_eq_self`, `late_eq_self`: times on the ends.
* `FurtherProofs.FoamMaps.Composite.IsJoined.apply_early`, `apply_late`: sections on the neck.
-/

open scoped Manifold ContDiff
open Set Function InstantonWeb
open FurtherProofs.Orbifold.Official (IsFrameChange timeEquiv)

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)

/-- The first part lies before the middle of the neck. -/
theorem early_lt_middle (t : ℝ) : h.early t < h.middle 0 :=
  h.range_early.subset (mem_range_self t)

/-- The second part lies after the middle of the neck. -/
theorem middle_lt_late (t : ℝ) : h.middle 0 < h.late t :=
  h.range_late.subset (mem_range_self t)

/-- Times of the neck before the middle are times of the first part. -/
theorem early_sub_inv {s : ℝ} (hs : s ∈ Ioo (-1) 0) :
    2 < 1 - s⁻¹ ∧ h.early (1 - s⁻¹) = h.middle s := by
  have h1 : 1 < (-s)⁻¹ := (one_lt_inv₀ (neg_pos.2 hs.2)).2 (neg_lt.1 hs.1)
  have h2 : 2 < 1 - s⁻¹ := by
    rw [inv_neg] at h1
    linarith
  refine ⟨h2, (h.early_eq h2).trans (congrArg h.middle ?_)⟩
  simp

/-- Times of the neck after the middle are times of the second part. -/
theorem late_neg_inv {s : ℝ} (hs : s ∈ Ioo 0 1) : -s⁻¹ < -1 ∧ h.late (-s⁻¹) = h.middle s := by
  have h2 : -s⁻¹ < -1 := neg_lt_neg ((one_lt_inv₀ hs.1).2 hs.2)
  refine ⟨h2, (h.late_eq h2).trans (congrArg h.middle ?_)⟩
  simp

/-- The neck before the middle is the later end of the first part. -/
theorem chart_early (i : A'.Index) {s : ℝ} {x : Coord 3} (hs : s ∈ Ioo (-1) 0)
    (hx : x ∈ A'.domain i) :
    timeCons (1 - s⁻¹) x ∈ Z.atlas.domain (h.index (.inl (X.right.index i))) ∧
      Z.atlas.chart (h.index (.inl (X.right.index i))) (timeCons (1 - s⁻¹) x) =
        (h.middle s, A'.chart i x) := by
  obtain ⟨h2, h3⟩ := h.early_sub_inv hs
  have h4 : timeCons (1 - s⁻¹) x ∈ X.atlas.domain (X.right.index i) :=
    X.right.domain_index i ▸ ⟨one_lt_two.trans h2, hx⟩
  refine ⟨h.isPart_early.domain_eq _ ▸ h4, (h.isPart_early.chart_eq _ h4).trans ?_⟩
  rw [X.right.chart_index i _ (one_lt_two.trans h2) _ hx]
  exact Prod.ext h3 rfl

/-- The neck after the middle is the earlier end of the second part. -/
theorem chart_late (i : A'.Index) {s : ℝ} {x : Coord 3} (hs : s ∈ Ioo 0 1) (hx : x ∈ A'.domain i) :
    timeCons (-s⁻¹) x ∈ Z.atlas.domain (h.index (.inr (.inl (Y.left.index i)))) ∧
      Z.atlas.chart (h.index (.inr (.inl (Y.left.index i)))) (timeCons (-s⁻¹) x) =
        (h.middle s, A'.chart i x) := by
  obtain ⟨h2, h3⟩ := h.late_neg_inv hs
  have h4 : timeCons (-s⁻¹) x ∈ Y.atlas.domain (Y.left.index i) :=
    Y.left.domain_index i ▸ ⟨h2.trans neg_one_lt_zero, hx⟩
  refine ⟨h.isPart_late.domain_eq _ ▸ h4, (h.isPart_late.chart_eq _ h4).trans ?_⟩
  rw [Y.left.chart_index i _ (h2.trans neg_one_lt_zero) _ hx]
  exact Prod.ext h3 rfl

/-- Times of the neck before the middle. -/
theorem middle_lt_iff {s : ℝ} (hs : s ∈ Ioo (-1) 1) : h.middle s < h.middle 0 ↔ s < 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · by_contra! h1
    obtain rfl | h1 := h1.eq_or_lt
    · exact h0.false
    · exact h0.not_gt ((h.late_neg_inv ⟨h1, hs.2⟩).2 ▸ h.middle_lt_late _)
  · exact (h.early_sub_inv ⟨hs.1, h0⟩).2 ▸ h.early_lt_middle _

/-- Times of the neck after the middle. -/
theorem lt_middle_iff {s : ℝ} (hs : s ∈ Ioo (-1) 1) : h.middle 0 < h.middle s ↔ 0 < s := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · by_contra! h1
    obtain rfl | h1 := h1.eq_or_lt
    · exact h0.false
    · exact h0.not_gt ((h.middle_lt_iff hs).2 h1)
  · exact (h.late_neg_inv ⟨h0, hs.2⟩).2 ▸ h.middle_lt_late _

variable [Nonempty M] {t : ℝ}

/-- On the first end the times are the same. -/
theorem early_eq_self (ht : t < 0) : h.early t = t := by
  obtain ⟨i, x, hx, -⟩ := A.exists_chart (Classical.arbitrary M)
  have h1 := h.isPart_early.chart_eq (X.left.index i) (x := timeCons t x)
    (X.left.domain_index i ▸ ⟨ht, hx⟩)
  rw [← h.index_left, Z.left.chart_index i t ht x hx, X.left.chart_index i t ht x hx] at h1
  exact (congrArg Prod.fst h1).symm

/-- On the second end the times are the same. -/
theorem late_eq_self (ht : 1 < t) : h.late t = t := by
  obtain ⟨i, x, hx, -⟩ := A''.exists_chart (Classical.arbitrary M)
  have h1 := h.isPart_late.chart_eq (Y.right.index i) (x := timeCons t x)
    (Y.right.domain_index i ▸ ⟨ht, hx⟩)
  rw [← h.index_right, Z.right.chart_index i t ht x hx, Y.right.chart_index i t ht x hx] at h1
  exact (congrArg Prod.fst h1).symm

/-- The first part does not meet the second end. -/
theorem early_le_one (t : ℝ) : h.early t ≤ 1 := not_lt.1 fun ht =>
  (h.late_eq_self ht ▸ h.middle_lt_late (h.early t)).not_gt (h.early_lt_middle t)

/-- The second part does not meet the first end. -/
theorem zero_le_late (t : ℝ) : 0 ≤ h.late t := not_lt.1 fun ht =>
  (h.early_eq_self ht ▸ h.early_lt_middle (h.late t)).not_gt (h.middle_lt_late t)

/-- Only times on the first end become times on it. -/
theorem early_eq_of_neg (ht : h.early t < 0) : h.early t = t :=
  congrArg Prod.fst (h.isPart_early.injective (a₁ := (h.early t, Classical.arbitrary M))
    (a₂ := (t, Classical.arbitrary M)) (congrArg (·, Classical.arbitrary M) (h.early_eq_self ht)))

/-- Only times on the second end become times on it. -/
theorem late_eq_of_lt (ht : 1 < h.late t) : h.late t = t :=
  congrArg Prod.fst (h.isPart_late.injective (a₁ := (h.late t, Classical.arbitrary M))
    (a₂ := (t, Classical.arbitrary M)) (congrArg (·, Classical.arbitrary M) (h.late_eq_self ht)))

namespace IsJoined

variable {h} {c₁ : MarkedConnection X.atlas U₁ w₁} {β : MarkedConnection A' U' w'}
  {c₂ : MarkedConnection Y.atlas U₂ w₂} {c : MarkedConnection Z.atlas U₃ w₃}
  (hj : h.IsJoined c₁ β c₂ c) {σ : FrameZeroForm Z.atlas} (hσ : c.bundle.IsZeroForm σ)
  (i : A'.Index) {s : ℝ} {x : Coord 3}
omit [Nonempty M]
include hσ

/-- A section on the neck and in a chart whose frames are those on the neck, in other times. -/
private theorem apply_eq {l : Z.atlas.Index} {T : Set ℝ} (hT : IsOpen T) (hT' : T ⊆ Ioo (-1) 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f T) (hl : ∀ s ∈ T, ∀ x ∈ A'.domain i,
      timeCons (f s) x ∈ Z.atlas.domain l ∧
        Z.atlas.chart l (timeCons (f s) x) = (h.middle s, A'.chart i x))
    (h1 : ∀ s ∈ T, ∀ x, A'.IsRegularPoint i x → c.bundle.transition (h.index (.inr (.inr i))) l
      (timeCons s x) (timeCons (f s) x) = 1) (hs : s ∈ T) (hx : x ∈ A'.domain i) :
    σ (h.index (.inr (.inr i))) (timeCons s x) = σ l (timeCons (f s) x) := by
  have h2 : ContDiff ℝ ∞ fun z : Coord 4 => (z 0, spacePart z) := timeEquiv.symm.contDiff
  have h3 : IsFrameChange c.bundle (h.index (.inr (.inr i))) l
      {z | z 0 ∈ T ∧ spacePart z ∈ A'.domain i} (fun z => timeCons (f (z 0)) (spacePart z))
      fun _ => 1 := by
    refine ⟨⟨(hT.prod (A'.isOpen_domain i)).preimage h2.continuous, fun z hz => ?_,
      fun z hz => (hl _ hz.1 _ hz.2).1, ?_, fun z hz => ?_⟩, contDiffOn_const, fun {z} hz hf => ?_⟩
    · rw [h.isPiece_middle.domain_eq]
      exact ⟨hT' hz.1, hz.2⟩
    · exact timeEquiv.contDiff.comp_contDiffOn ((hf.comp (contDiff_fst.comp h2).contDiffOn
        fun z hz => hz.1).prodMk (contDiff_snd.comp h2).contDiffOn)
    · rw [(hl _ hz.1 _ hz.2).2]
      refine (h.isPiece_middle.chart_timeCons i (hT' hz.1) hz.2).symm.trans ?_
      exact congrArg (Z.atlas.chart _) (timeEquiv.apply_symm_apply z)
    · refine (h1 _ hz.1 _ ⟨hz.2, ?_⟩).symm.trans ?_
      · rw [h.isPiece_middle.axes_eq] at hf
        exact GaugeAnalysis.WebProductCylinder.isFree_map.1 hf
      · exact congrArg (fun y => c.bundle.transition _ _ y _) (timeEquiv.apply_symm_apply z)
  have h4 := h3.mul_zeroForm hσ (r := timeCons s x) ⟨hs, hx⟩
  rw [mul_one, one_mul] at h4
  exact h4.symm

include hj

/-- **Sections on the neck** before the middle. -/
theorem apply_early (hs : s ∈ Ioo (-1) 0) (hx : x ∈ A'.domain i) :
    σ (h.index (.inr (.inr i))) (timeCons s x) =
      σ (h.index (.inl (X.right.index i))) (timeCons (1 - s⁻¹) x) := by
  refine apply_eq hσ i isOpen_Ioo (Ioo_subset_Ioo_right zero_le_one)
    (f := fun s => 1 - s⁻¹) (contDiffOn_const.sub (contDiffOn_id.inv fun s hs => hs.2.ne))
    (fun s hs x hx => h.chart_early i hs hx) (fun s hs x => hj.transition_early i hs) hs hx

/-- **Sections on the neck** after the middle. -/
theorem apply_late (hs : s ∈ Ioo 0 1) (hx : x ∈ A'.domain i) :
    σ (h.index (.inr (.inr i))) (timeCons s x) =
      σ (h.index (.inr (.inl (Y.left.index i)))) (timeCons (-s⁻¹) x) := by
  refine apply_eq hσ i isOpen_Ioo (Ioo_subset_Ioo_left (by norm_num))
    (f := fun s => -s⁻¹) (contDiffOn_id.inv fun s hs => hs.1.ne').neg
    (fun s hs x hx => h.chart_late i hs hx) (fun s hs x => hj.transition_late i hs) hs hx

end IsJoined

end FurtherProofs.FoamMaps.Composite
