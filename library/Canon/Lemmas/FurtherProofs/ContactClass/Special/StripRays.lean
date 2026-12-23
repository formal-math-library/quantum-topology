/-
Strips in thin tubes about the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TubePage

/-!
# Strips in thin tubes

In a thin tube about the binding a strip consists of rays of the tube, one for each height.  Towards
larger angles the height grows at the end `1` of the strip and falls at the end `0`.

## Main results

* `FurtherProofs.ContactClass.exists_forall_ray`: the rays.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {κ : Type*} [Finite κ] {δ : ℝ}
  {F : κ → ℝ × ℝ → M}

/-- **The rays of strips.**  In a thin tube each point of a strip lies in an end of the strip that
consists of rays of the tube: `e y` is the first coordinate at the distance `y` from the binding,
and `m` the speed of the angle when the height grows. -/
theorem exists_forall_ray (hF : IsStripSystem π T δ F) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∃ r > 0, r < 1 ∧ ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ j t, ∀ x ∈ Icc 0 r,
      F i p = T j (t, ((-x : ℝ) : ℂ)) → ∃ (m : ℝ) (e : ℝ → ℝ), Continuous e ∧ e x = p.1 ∧
        (0 < m ∧ (∀ y ∈ Icc 0 r, e y ∈ Icc 0 1 ∩ Ici (1 - m₀)) ∨
          m < 0 ∧ ∀ y ∈ Icc 0 r, e y ∈ Icc 0 1 ∩ Iic m₀) ∧
        ∀ y ∈ Icc 0 r, ∀ u ∈ Icc (-1 : ℝ) 1,
          F i (e y, u) = T j (t + m * (u - p.2), ((-y : ℝ) : ℂ)) := by
  have hδ := hF.pos
  have hδ4 := hF.le_quarter
  choose j₁ t₁ c₁ k₁ hc₁ hk₁ _ h₁ using hF.exists_end_one
  choose j₀ t₀ c₀ k₀ hc₀ hk₀ _ h₀ using hF.exists_end_zero
  have hK : IsCompact (⋃ i, F i '' (Icc δ (1 - δ) ×ˢ Icc (-1) 1)) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hF.continuousOn i).mono (prod_mono_left (Icc_subset_Icc hδ.le (by linarith))))
  obtain ⟨r₁, hr₁, hd⟩ := exists_disjoint_thickLink (T := T) hK (by
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (hF.mem_page i p ⟨⟨hδ.trans_le hp.1.1, hp.1.2.trans_lt (by linarith)⟩, hp.2⟩).2)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < k₀ i * min δ m₀ ∧ r < k₁ i * min δ m₀ :=
    eventually_all.2 fun i => nhdsWithin_le_nhds ((gt_mem_nhds (mul_pos (hk₀ i)
      (lt_min hδ hm₀))).and (gt_mem_nhds (mul_pos (hk₁ i) (lt_min hδ hm₀))))
  obtain ⟨r, hrk, hr0, hr1⟩ := (hsmall.and (Ioo_mem_nhdsGT (lt_min hr₁ one_pos))).exists
  refine ⟨r, hr0, hr1.trans_le (min_le_right _ _), ?_⟩
  rintro i ⟨s, v⟩ hp j t x hx he
  rcases le_or_gt s δ with h | h
  · have hy : ∀ y ∈ Icc 0 r, 0 ≤ y / k₀ i ∧ y / k₀ i ≤ δ ∧ y / k₀ i ≤ m₀ := fun y hy =>
      ⟨div_nonneg hy.1 (hk₀ i).le,
        le_min_iff.1 ((div_le_iff₀' (hk₀ i)).2 (hy.2.trans (hrk i).1.le))⟩
    have he' := he
    rw [h₀ i s ⟨hp.1.1, h⟩ v hp.2, T.apply_eq_iff, Complex.ofReal_inj, neg_inj] at he'
    obtain ⟨hj, hxs, l, hl⟩ := he'
    refine ⟨-c₀ i, fun y => y / k₀ i, by fun_prop, ?_, Or.inr ⟨neg_lt_zero.2 (hc₀ i), fun y h' =>
      ⟨⟨(hy y h').1, (hy y h').2.1.trans (by linarith)⟩, (hy y h').2.2⟩⟩, fun y h' u hu => ?_⟩
    · rw [← hxs]
      exact mul_div_cancel_left₀ _ (hk₀ i).ne'
    · rw [h₀ i _ ⟨(hy y h').1, (hy y h').2.1⟩ u hu, mul_div_cancel₀ _ (hk₀ i).ne', T.apply_eq_iff]
      exact ⟨hj, rfl, l, by linarith⟩
  rcases le_or_gt (1 - δ) s with h' | h'
  · have hy : ∀ y ∈ Icc 0 r, 0 ≤ y / k₁ i ∧ y / k₁ i ≤ δ ∧ y / k₁ i ≤ m₀ := fun y hy =>
      ⟨div_nonneg hy.1 (hk₁ i).le,
        le_min_iff.1 ((div_le_iff₀' (hk₁ i)).2 (hy.2.trans (hrk i).2.le))⟩
    have he' := he
    rw [h₁ i s ⟨h', hp.1.2⟩ v hp.2, T.apply_eq_iff, Complex.ofReal_inj, neg_inj] at he'
    obtain ⟨hj, hxs, l, hl⟩ := he'
    refine ⟨c₁ i, fun y => 1 - y / k₁ i, by fun_prop, ?_, Or.inl ⟨hc₁ i, fun y h'' =>
      ⟨⟨by linarith [(hy y h'').2.1], by linarith [(hy y h'').1]⟩,
        sub_le_sub_left (hy y h'').2.2 1⟩⟩, fun y h'' u hu => ?_⟩
    · show 1 - x / k₁ i = s
      rw [← hxs, mul_div_cancel_left₀ _ (hk₁ i).ne', sub_sub_cancel]
    · rw [h₁ i _ ⟨by linarith [(hy y h'').2.1], by linarith [(hy y h'').1]⟩ u hu, sub_sub_cancel,
        mul_div_cancel₀ _ (hk₁ i).ne', T.apply_eq_iff]
      exact ⟨hj, rfl, l, by linarith⟩
  · refine (disjoint_left.1 hd (mem_iUnion.2 ⟨i, (s, v), ⟨⟨h.le, h'.le⟩, hp.2⟩, rfl⟩) ?_).elim
    rw [he, apply_mem_thickLink, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx.1]
    exact hx.2.trans (hr1.le.trans (min_le_left _ _))

end FurtherProofs.ContactClass

end
