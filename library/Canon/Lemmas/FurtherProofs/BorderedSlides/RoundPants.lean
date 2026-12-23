/-
The inside and the rims of round pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc

/-!
# Round pants

The inner points of round pants are those off the three circles, and each circle is a limit of
points on both of its sides.

## Main definitions

* `FurtherProofs.BorderedSlides.openPants`: the inside of round pants.

## Main results

* `FurtherProofs.BorderedSlides.mem_closure_sides`: the sides of a round circle.
* `FurtherProofs.BorderedSlides.interior_pants_subset`: the inner points.
* `FurtherProofs.BorderedSlides.mem_pants_of_mem_old`,
  `FurtherProofs.BorderedSlides.mem_pants_of_mem_kept`,
  `FurtherProofs.BorderedSlides.mem_pants_of_mem_outer`: the rims.
* `FurtherProofs.BorderedSlides.isPreconnected_openPants`: the inside is connected.
* `FurtherProofs.BorderedSlides.subset_closure_openPants`: the rims of the holes are limits of it.
-/

open Filter Set Metric Topology
open FloerAnalysis.HS

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- A round circle is in the closures of both of its sides. -/
theorem mem_closure_sides {a b : ℝ} (hab : a < b) {z : ℂ} (hz : z ∈ roundCircle a b) :
    z ∈ closure {w | roundForm a b w < 0} ∧ z ∈ closure {w | 0 < roundForm a b w} := by
  have hr : 0 < (b - a) / 2 := by linarith
  have hs := (roundForm_eq_zero_iff hab.le z).1 hz
  have h1 : {w | roundForm a b w < 0} = ball ((((a + b) / 2 : ℝ) : ℂ)) ((b - a) / 2) :=
    Set.ext fun w => by
      rw [mem_ofPred_eq, roundForm_eq_norm, sub_neg, mem_ball_iff_norm,
        sq_lt_sq₀ (norm_nonneg _) hr.le]
  have h2 : {w | 0 < roundForm a b w} = (closedBall ((((a + b) / 2 : ℝ) : ℂ)) ((b - a) / 2))ᶜ :=
    Set.ext fun w => by
      rw [mem_ofPred_eq, roundForm_eq_norm, sub_pos, mem_compl_iff, mem_closedBall_iff_norm,
        not_le, sq_lt_sq₀ hr.le (norm_nonneg _)]
  rw [h1, h2, closure_ball _ hr.ne', closure_compl, interior_closedBall _ hr.ne']
  exact ⟨sphere_subset_closedBall hs, fun h => (mem_ball.1 h).ne (mem_sphere.1 hs)⟩

/-- A circle is inside one whose diameter contains its diameter. -/
theorem roundForm_neg_of_inner {a b c d : ℝ} (hca : c < a) (hab : a < b) (hbd : b < d) {z : ℂ}
    (hz : roundForm a b z ≤ 0) : roundForm c d z < 0 := by
  rw [roundForm_eq] at hz ⊢
  have h6 : a ≤ z.re := by nlinarith [sq_nonneg z.im]
  have h7 : z.re ≤ b := by nlinarith [sq_nonneg z.im]
  nlinarith

/-- A circle is outside one whose diameter is inside its diameter. -/
theorem roundForm_pos_of_outer {a b c d : ℝ} (hca : c < a) (hab : a < b) (hbd : b < d) {z : ℂ}
    (hz : z ∈ roundCircle c d) : 0 < roundForm a b z := by
  by_contra! h
  exact (roundForm_neg_of_inner hca hab hbd h).ne hz

/-- Circles with separated diameters are outside each other. -/
theorem roundForm_pos_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) {z : ℂ} :
    (z ∈ roundCircle a b → 0 < roundForm c d z) ∧ (z ∈ roundCircle c d → 0 < roundForm a b z) := by
  constructor <;> intro hz <;>
    rw [roundCircle, mem_ofPred_eq, roundForm_eq] at hz <;> rw [roundForm_eq]
  · have h7 : z.re ≤ b := by nlinarith [sq_nonneg z.im]
    nlinarith [sq_nonneg z.im]
  · have h7 : c ≤ z.re := by nlinarith [sq_nonneg z.im]
    nlinarith [sq_nonneg z.im]

/-- The inside of round pants. -/
def openPants (p : PantsShape) : Set ℂ :=
  {z | roundForm p.outLeft p.outRight z < 0 ∧ 0 < roundForm p.oldLeft p.oldRight z ∧
    0 < roundForm p.keptLeft p.keptRight z}

variable (p : PantsShape)

/-- The inside is open. -/
theorem isOpen_openPants : IsOpen (openPants p) := by
  have hc : ∀ a b, Continuous (roundForm a b) := fun a b => by
    unfold roundForm; fun_prop
  exact (isOpen_lt (hc _ _) continuous_const).inter
    ((isOpen_lt continuous_const (hc _ _)).inter (isOpen_lt continuous_const (hc _ _)))

/-- The inside is in the pants. -/
theorem openPants_subset : openPants p ⊆ p.pants := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- The pants have no other inner points. -/
theorem interior_pants_subset : interior p.pants ⊆ openPants p := by
  have h1 := p.outLeft_lt
  have h2 := p.old_lt
  have h3 := p.oldRight_lt
  have h4 := p.kept_lt
  have h5 := p.keptRight_lt
  intro z hz
  have hz' := interior_subset hz
  have key : ∀ {s : Set ℂ}, Disjoint s p.pants → z ∉ closure s := fun {s} hs hc => by
    obtain ⟨w, hw, hws⟩ := mem_closure_iff.1 hc _ isOpen_interior hz
    exact Set.disjoint_left.1 hs hws (interior_subset hw)
  refine ⟨hz'.1.lt_of_ne fun h => ?_, hz'.2.1.lt_of_ne fun h => ?_, hz'.2.2.lt_of_ne fun h => ?_⟩
  · exact key (Set.disjoint_left.2 fun w hw hwp => not_le.2 hw hwp.1)
      (mem_closure_sides (by linarith) h).2
  · exact key (Set.disjoint_left.2 fun w hw hwp => not_le.2 hw hwp.2.1)
      (mem_closure_sides h2 h.symm).1
  · exact key (Set.disjoint_left.2 fun w hw hwp => not_le.2 hw hwp.2.2)
      (mem_closure_sides h4 h.symm).1

variable {p} {z : ℂ}

/-- The first rim is in the pants, inside the outer circle. -/
theorem mem_pants_of_mem_old (hz : z ∈ roundCircle p.oldLeft p.oldRight) :
    z ∈ p.pants ∧ roundForm p.outLeft p.outRight z < 0 := by
  have h := roundForm_neg_of_inner p.outLeft_lt p.old_lt (p.oldRight_lt.trans
    (p.kept_lt.trans p.keptRight_lt)) (show roundForm _ _ z = 0 from hz).le
  exact ⟨⟨h.le, (show roundForm _ _ z = 0 from hz).ge,
    ((roundForm_pos_of_lt p.old_lt p.oldRight_lt p.kept_lt).1 hz).le⟩, h⟩

/-- The second rim is in the pants, inside the outer circle. -/
theorem mem_pants_of_mem_kept (hz : z ∈ roundCircle p.keptLeft p.keptRight) :
    z ∈ p.pants ∧ roundForm p.outLeft p.outRight z < 0 := by
  have h := roundForm_neg_of_inner (p.outLeft_lt.trans (p.old_lt.trans p.oldRight_lt)) p.kept_lt
    p.keptRight_lt (show roundForm _ _ z = 0 from hz).le
  exact ⟨⟨h.le, ((roundForm_pos_of_lt p.old_lt p.oldRight_lt p.kept_lt).2 hz).le,
    (show roundForm _ _ z = 0 from hz).ge⟩, h⟩

/-- The outer circle is in the pants, outside the two holes. -/
theorem mem_pants_of_mem_outer (hz : z ∈ roundCircle p.outLeft p.outRight) :
    z ∈ p.pants ∧ 0 < roundForm p.oldLeft p.oldRight z ∧
      0 < roundForm p.keptLeft p.keptRight z := by
  have h1 := roundForm_pos_of_outer p.outLeft_lt p.old_lt (p.oldRight_lt.trans
    (p.kept_lt.trans p.keptRight_lt)) hz
  have h2 := roundForm_pos_of_outer (p.outLeft_lt.trans (p.old_lt.trans p.oldRight_lt)) p.kept_lt
    p.keptRight_lt hz
  exact ⟨⟨(show roundForm _ _ z = 0 from hz).le, h1.le, h2.le⟩, h1, h2⟩

/-- The inside of round pants is connected. -/
theorem isPreconnected_openPants (p : PantsShape) : IsPreconnected (openPants p) := by
  have h1 := p.outLeft_lt
  have h2 := p.old_lt
  have h3 := p.oldRight_lt
  have h4 := p.kept_lt
  have h5 := p.keptRight_lt
  -- the pants with margins
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < min (min ((p.oldLeft - p.outLeft) / 2)
      ((p.keptLeft - p.oldRight) / 2)) ((p.outRight - p.keptRight) / 2) :=
    exists_between (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  rw [lt_min_iff, lt_min_iff] at hδ'
  let P : Ioc (0 : ℝ) δ → PantsShape := fun t =>
    ⟨p.outLeft + t, p.oldLeft - t, p.oldRight + t, p.keptLeft - t, p.keptRight + t, p.outRight - t,
      by linarith [t.2.2], by linarith [t.2.1], by linarith [t.2.2], by linarith [t.2.1],
      by linarith [t.2.2]⟩
  have hsub : ∀ {a b c d : ℝ}, c < a → a < b → b < d → ∀ z, 0 ≤ roundForm c d z →
      0 < roundForm a b z := by
    intro a b c d hca hab hbd z hz
    by_contra! h
    exact (roundForm_neg_of_inner hca hab hbd h).not_ge hz
  have heq : openPants p = ⋃ t, (P t).pants := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun t z hz => ⟨?_, ?_, ?_⟩)
    · have hc : ∀ a b c d : ℝ, Tendsto (fun t : ℝ => roundForm (a + c * t) (b + d * t) z) (𝓝[>] 0)
          (𝓝 (roundForm a b z)) := fun a b c d => by
        have : Continuous fun t : ℝ => roundForm (a + c * t) (b + d * t) z := by
          unfold roundForm; fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨⟨ha, hb⟩, hc⟩, ht⟩ := ((((hc _ _ 1 (-1)).eventually_lt_const hz.1).and
        ((hc _ _ (-1) 1).eventually_const_lt hz.2.1)).and
        ((hc _ _ (-1) 1).eventually_const_lt hz.2.2) |>.and (Ioc_mem_nhdsGT hδ)).exists
      refine mem_iUnion.2 ⟨⟨t, ht⟩, ?_, ?_, ?_⟩
      · simpa [P, sub_eq_add_neg] using ha.le
      · simpa [P, sub_eq_add_neg] using hb.le
      · simpa [P, sub_eq_add_neg] using hc.le
    · exact roundForm_neg_of_inner (by linarith [t.2.1]) (by linarith [t.2.2]) (by linarith [t.2.1])
        hz.1
    · exact hsub (by linarith [t.2.1]) h2 (by linarith [t.2.1]) z hz.2.1
    · exact hsub (by linarith [t.2.1]) h4 (by linarith [t.2.1]) z hz.2.2
  rw [heq]
  refine isPreconnected_iUnion ⟨((p.outLeft + δ : ℝ) : ℂ), mem_iInter.2 fun t => ?_⟩
    fun t => isPreconnected_pants (P t)
  obtain ⟨ht, ht'⟩ := t.2
  refine ⟨?_, ?_, ?_⟩ <;> rw [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;>
    simp only [P]
  · nlinarith
  · nlinarith
  · nlinarith
/-- The rims of the holes are limits of the inside. -/
theorem subset_closure_openPants (p : PantsShape) :
    roundCircle p.oldLeft p.oldRight ∪ roundCircle p.keptLeft p.keptRight ⊆
      closure (openPants p) := by
  have hc : ∀ a b, Continuous (roundForm a b) := fun a b => by
    unfold roundForm; fun_prop
  rintro z (hz | hz)
  · refine mem_closure_iff.2 fun V hV hzV => ?_
    obtain ⟨w, ⟨hwV, hw₁, hw₂⟩, hw⟩ := mem_closure_iff.1 (mem_closure_sides p.old_lt hz).2 _
      (hV.inter ((isOpen_lt (hc p.outLeft p.outRight) continuous_const).inter
        (isOpen_lt continuous_const (hc p.keptLeft p.keptRight))))
      ⟨hzV, (mem_pants_of_mem_old hz).2,
        (roundForm_pos_of_lt p.old_lt p.oldRight_lt p.kept_lt).1 hz⟩
    exact ⟨w, hwV, hw₁, hw, hw₂⟩
  · refine mem_closure_iff.2 fun V hV hzV => ?_
    obtain ⟨w, ⟨hwV, hw₁, hw₂⟩, hw⟩ := mem_closure_iff.1 (mem_closure_sides p.kept_lt hz).2 _
      (hV.inter ((isOpen_lt (hc p.outLeft p.outRight) continuous_const).inter
        (isOpen_lt continuous_const (hc p.oldLeft p.oldRight))))
      ⟨hzV, (mem_pants_of_mem_kept hz).2,
        (roundForm_pos_of_lt p.old_lt p.oldRight_lt p.kept_lt).2 hz⟩
    exact ⟨w, hwV, hw₁, hw₂, hw⟩

end FurtherProofs.BorderedSlides

end
