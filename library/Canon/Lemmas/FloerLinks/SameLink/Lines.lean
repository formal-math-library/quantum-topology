/-
Straight segments on drawn diagrams.
-/
import Canon.Lemmas.FloerLinks.SameLink.CutDraws
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Match

/-!
# Straight segments on a diagram

A straight segment on a diagram with no corner inside lies in one segment of it.  If it is a
segment of a second diagram drawn by the same placement on the same link, it runs the same way.

## Main results

* `FloerLinks.SameLink.exists_segment_subset`: one segment holds it.
* `FloerLinks.SameLink.exists_pos_smul_of_draws`: it runs the same way.
-/

open Set Filter Topology AffineMap GlFoam FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

/-- **One segment.**  A straight segment on the diagram with no corner inside lies in one of its
segments. -/
theorem exists_segment_subset (D : DrawnDiagram) {x y : ℝ × ℝ} (hxy : x ≠ y)
    (hsub : segment ℝ x y ⊆ diagramSupport D) (hfree : ∀ a, D.tail a ∉ openSegment ℝ x y) :
    ∃ a, segment ℝ x y ⊆ segment ℝ (D.tail a) (D.head a) := by
  have hcov : ∀ u : Ioo (0 : ℝ) 1, ∃ a, ∃ s ∈ Icc (0 : ℝ) 1, point D a s = lineMap x y u.1 := by
    intro u
    have hu : lineMap x y u.1 ∈ segment ℝ x y := by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self u.2)
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hsub hu)
    exact ⟨a, mem_segment_iff.1 ha⟩
  choose f g hg hfg using hcov
  have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
  obtain ⟨u, v, hne, huv⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hgne : g u ≠ g v := fun h => hne (Subtype.ext (lineMap_injective ℝ hxy
    (by rw [← hfg u, ← hfg v, huv, h])))
  set d : ℝ := (v.1 - u.1) / (g v - g u) with hd
  have hd0 : d ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 fun h => hne (Subtype.ext h.symm)) (sub_ne_zero.2 hgne.symm)
  -- the parameter along the given segment of the points of that of the diagram
  have hline : ∀ s : ℝ, point D (f u) s = lineMap x y (u.1 + (s - g u) * d) := by
    have e₁ := hfg u
    have e₂ := hfg v
    rw [← huv, point_eq, lineMap_apply_module'] at e₂
    rw [point_eq, lineMap_apply_module'] at e₁
    intro s
    rw [point_eq, lineMap_apply_module']
    have e : (g v - g u) • (D.head (f u) - D.tail (f u)) = (v.1 - u.1) • (y - x) := by
      linear_combination (norm := module) e₂ - e₁
    have e' : D.head (f u) - D.tail (f u) = d • (y - x) := by
      rw [hd, div_eq_inv_mul, ← smul_smul, ← e, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.2 hgne.symm), one_smul]
    linear_combination (norm := module) e₁ + (s - g u) • e'
  set α := u.1 + (0 - g u) * d with hα
  set β := u.1 + (1 - g u) * d with hβ
  have hout : ∀ {a : Fin D.numEdges} {γ : ℝ}, lineMap x y γ = D.tail a → γ ≤ 0 ∨ 1 ≤ γ := by
    intro a γ h
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    refine hfree a ?_
    rw [openSegment_eq_image_lineMap, ← h]
    exact mem_image_of_mem _ hcon
  have hα' : α ≤ 0 ∨ 1 ≤ α := hout ((hline 0).symm.trans (point_zero _))
  have hβ' : β ≤ 0 ∨ 1 ≤ β :=
    hout ((hline 1).symm.trans ((point_one _).trans (D.tail_succEdge _).symm))
  have h01 : (α ≤ 0 ∧ 1 ≤ β) ∨ (β ≤ 0 ∧ 1 ≤ α) := by
    have hu := u.2
    have hgu := hg u
    rcases hd0.lt_or_gt with hd' | hd'
    · right
      constructor
      · refine hβ'.resolve_right (not_le.2 ?_)
        nlinarith [hu.2, hgu.2]
      · refine hα'.resolve_left (not_le.2 ?_)
        nlinarith [hu.1, hgu.1]
    · left
      constructor
      · refine hα'.resolve_right (not_le.2 ?_)
        nlinarith [hu.2, hgu.1]
      · refine hβ'.resolve_left (not_le.2 ?_)
        nlinarith [hu.1, hgu.2]
  refine ⟨f u, fun z hz => ?_⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine mem_segment_iff.2 ⟨g u + (w - u.1) / d, ?_, ?_⟩
  · rcases hd0.lt_or_gt with hd' | hd' <;> rcases h01 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · nlinarith [hw.1, hw.2, h₁, h₂]
    · constructor
      · have : (w - u.1) / d ≥ -g u := by
          rw [ge_iff_le, le_div_iff_of_neg hd']
          linarith [hw.2]
        linarith
      · have : (w - u.1) / d ≤ 1 - g u := by
          rw [div_le_iff_of_neg hd']
          linarith [hw.1]
        linarith
    · constructor
      · have : -g u ≤ (w - u.1) / d := by
          rw [le_div_iff₀ hd']
          linarith [hw.1]
        linarith
      · have : (w - u.1) / d ≤ 1 - g u := by
          rw [div_le_iff₀ hd']
          linarith [hw.2]
        linarith
    · nlinarith [hw.1, hw.2, h₁, h₂]
  · rw [hline]
    congr 1
    field_simp
    ring

/-- **The same way.**  Of two diagrams drawn by one placement on one link, a segment of the first
inside one of the second runs the same way. -/
theorem exists_pos_smul_of_draws {E : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hE : Draws E L h) (hD : Draws D L h) {q : Fin E.numEdges}
    {a : Fin D.numEdges}
    (hsub : segment ℝ (E.tail q) (E.head q) ⊆ segment ℝ (D.tail a) (D.head a)) :
    ∃ t : ℝ, 0 < t ∧ E.head q - E.tail q = t • (D.head a - D.tail a) := by
  obtain ⟨s, hs, es⟩ := mem_segment_iff.1 (hsub (left_mem_segment ℝ _ _))
  obtain ⟨t, ht, et⟩ := mem_segment_iff.1 (hsub (right_mem_segment ℝ _ _))
  have hne : t ≠ s := fun h => E.tail_ne_head q (es.symm.trans (h ▸ et))
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, lineMap s t u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    simp only [lineMap_apply_module, smul_eq_mul]
    rcases hne.lt_or_gt with h' | h' <;> constructor <;> nlinarith [hu.1, hu.2, hs.1, hs.2,
      ht.1, ht.2]
  have hgood : ∃ u ∈ Ioo (0 : ℝ) 1, ∀ c, (D.overEdge c = a → lineMap s t u ≠ overParam D c) ∧
      (D.underEdge c = a → lineMap s t u ≠ underParam D c) := by
    by_contra hcon
    push Not at hcon
    have bad : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ x, Sum.elim D.overEdge D.underEdge x = a ∧
        lineMap s t u = Sum.elim (overParam D) (underParam D) x := fun u hu => by
      obtain ⟨c, hc⟩ := hcon u hu
      by_cases h : D.overEdge c = a ∧ lineMap s t u = overParam D c
      · exact ⟨.inl c, h⟩
      · exact ⟨.inr c, hc fun ho hp => h ⟨ho, hp⟩⟩
    obtain ⟨x, hx, hx'⟩ := bad (1 / 3) ⟨by norm_num, by norm_num⟩
    obtain ⟨y, hy, hy'⟩ := bad (2 / 3) ⟨by norm_num, by norm_num⟩
    obtain rfl := D.crossing_injective (hx.trans hy.symm)
    have := lineMap_injective ℝ hne.symm (hx'.trans hy'.symm)
    norm_num at this
  obtain ⟨u, hu, hoff⟩ := hgood
  set x := lineMap s t u with hx
  obtain ⟨comp, w, H⟩ := DrawingCode.exists_isTracing hE
  obtain ⟨comp', w', H'⟩ := DrawingCode.exists_isTracing hD
  have hpt : ∀ b : ℝ, point E q (u + b) = point D a (x + b * (t - s)) := fun b => by
    rw [point, ← es, ← et, lineMap_point, hx]
    simp only [lineMap_apply_module, smul_eq_mul]
    congr 1
    ring
  have heq : L (comp q) (w q u) = L (comp' a) (w' a x) := by
    by_contra hcon
    have hproj : planeProj (L (comp q) (w q u)) = planeProj (L (comp' a) (w' a x)) := by
      rw [H.proj q u (Ioo_subset_Icc_self hu), H'.proj a x (Ioo_subset_Icc_self (hin u hu))]
      have := hpt 0
      rw [add_zero, zero_mul, add_zero] at this
      exact congrArg h this
    obtain ⟨c, hc, -, hX⟩ := H'.exists_crossing_of_isDouble (Ioo_subset_Icc_self (hin u hu))
      ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩, hcon, hproj⟩
    obtain ⟨r, -, hr⟩ := mem_segment_iff.1 hX.1
    obtain ⟨r', -, hr'⟩ := mem_segment_iff.1 hX.2
    obtain ⟨e₁, e₂⟩ := eq_params_of_crossesAt (c := c) (hr.trans hr'.symm)
    rcases hc with rfl | rfl
    · exact (hoff c).1 rfl ((point_injective _ hr).symm.trans e₁)
    · exact (hoff c).2 rfl ((point_injective _ hr').symm.trans e₂)
  obtain ⟨b, ⟨d, hbd, hsign⟩, hb⟩ := (((DrawingCode.eventually_partner H H' hu (hin u hu)
    heq).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
  have hd : d = b * (t - s) := by
    have := point_injective a ((hpt b).symm.trans (h.injective hbd))
    linarith
  subst hd
  refine ⟨t - s, lt_of_le_of_ne ?_ (sub_ne_zero.2 hne).symm, ?_⟩
  · have hb2 : 0 < b * b := mul_self_pos.2 hb
    nlinarith
  · rw [← et, ← es, point_eq, point_eq, add_sub_add_left_eq_sub, ← sub_smul]

end FloerLinks.SameLink
