/-
The repair of the under segments of the image of a diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.GermMap
import Canon.Lemmas.FloerLinks.SameLink.Reposition

/-!
# Repaired images

The image of a cut diagram under a map that is affine on its pieces and radial near the crossings
is a diagram once each bent under segment is replaced by a short one along the mean direction and
two connectors to the outer marks.

## Main definitions

* `FloerLinks.SameLink.movedPoint`: the new place of a point of a segment.
* `FloerLinks.SameLink.IsClear`: a piece away from the repairs.

## Main results

* `FloerLinks.SameLink.RepairData.point_cases`: the points of the new segments.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}

open Classical in
/-- The new place of the point at `a` of the segment `e`: within `η` of a crossing on its under
segment it lies on the mean direction, otherwise it is the image. -/
def movedPoint (D : DrawnDiagram) (F : ℝ × ℝ → ℝ × ℝ) (p m : Fin D.numCrossings → ℝ × ℝ)
    (η : ℝ) (e : Fin D.numEdges) (a : ℝ) : ℝ × ℝ :=
  if h : ∃ c, D.underEdge c = e ∧ |a - underParam D c| ≤ η then
    F (crossPt D h.choose) + (a - underParam D h.choose) • mid p m h.choose
  else F (point D e a)

/-- A piece that avoids the repairs. -/
def IsClear (D : DrawnDiagram) {S : Fin D.numEdges → Finset ℝ} (ρ : ℝ)
    (q : Fin (cutPieces D S).card) : Prop :=
  ∀ c, parent q = D.underEdge c → stop q ≤ underParam D c - ρ ∨ underParam D c + ρ ≤ start q

/-- The data of a repair: a map with germs, radii, cuts, and affineness on the clear pieces. -/
structure RepairData (D : DrawnDiagram) (S : Fin D.numEdges → Finset ℝ) (F : ℝ × ℝ → ℝ × ℝ)
    (r R ρ η : ℝ) (v p m : Fin D.numCrossings → ℝ × ℝ) : Prop where
  /-- The map has germs. -/
  germs : IsGermMap D F r R v p m
  /-- The radii fit. -/
  radii : IsRadii D r R ρ η v p m
  /-- The cuts fit. -/
  cuts : IsTrackCuts D S ρ η
  /-- The map is affine on the clear pieces. -/
  affine : ∀ q : Fin (cutPieces D S).card, IsClear D ρ q → ∀ t ∈ Icc (0 : ℝ) 1,
    F (point D (parent q) (lineMap (start q) (stop q) t)) =
      lineMap (F (point D (parent q) (start q))) (F (point D (parent q) (stop q))) t

variable {F : ℝ × ℝ → ℝ × ℝ} {η : ℝ} {p m : Fin D.numCrossings → ℝ × ℝ}

/-- A point near a crossing on its under segment moves to the mean direction. -/
theorem movedPoint_inner {c : Fin D.numCrossings} {a : ℝ} (ha : |a - underParam D c| ≤ η) :
    movedPoint D F p m η (D.underEdge c) a =
      F (crossPt D c) + (a - underParam D c) • mid p m c := by
  have hex : ∃ d, D.underEdge d = D.underEdge c ∧ |a - underParam D d| ≤ η := ⟨c, rfl, ha⟩
  rw [movedPoint, dif_pos hex]
  rw [show hex.choose = c from Sum.inr_injective
    (D.crossing_injective (a₁ := .inr hex.choose) (a₂ := .inr c) hex.choose_spec.1)]

/-- Other points move by the map. -/
theorem movedPoint_outer {e : Fin D.numEdges} {a : ℝ}
    (ha : ∀ c, e = D.underEdge c → η < |a - underParam D c|) :
    movedPoint D F p m η e a = F (point D e a) := by
  rw [movedPoint, dif_neg]
  rintro ⟨c, hc, hc'⟩
  exact absurd hc' (not_le.2 (ha c hc.symm))

namespace RepairData

variable {r R ρ : ℝ} {v : Fin D.numCrossings → ℝ × ℝ}
  (H : RepairData D S F r R ρ η v p m)
include H

/-- The outer radius is positive. -/
theorem ρ_pos : 0 < ρ := H.radii.η_pos.trans H.radii.η_lt

/-- A parameter of a clear piece is off the inner radius. -/
theorem lt_abs_of_clear {q : Fin (cutPieces D S).card} (hq : IsClear D ρ q) {a : ℝ}
    (ha : a ∈ Icc (start q) (stop q)) {c : Fin D.numCrossings} (hc : parent q = D.underEdge c) :
    η < |a - underParam D c| ∧ ρ ≤ |a - underParam D c| := by
  have h : ρ ≤ |a - underParam D c| := by
    rcases hq c hc with h | h
    · rw [abs_sub_comm]
      exact le_trans (by linarith [ha.2]) (le_abs_self _)
    · exact le_trans (by linarith [ha.1]) (le_abs_self _)
  exact ⟨H.radii.η_lt.trans_le h, h⟩

/-- A piece is clear or one of the three at a crossing. -/
theorem clear_or_zone (q : Fin (cutPieces D S).card) :
    IsClear D ρ q ∨ ∃ c, parent q = D.underEdge c ∧
      ((start q = underParam D c - ρ ∧ stop q = underParam D c - η) ∨
        (start q = underParam D c - η ∧ stop q = underParam D c + η) ∨
        (start q = underParam D c + η ∧ stop q = underParam D c + ρ)) := by
  by_cases hq : IsClear D ρ q
  · exact Or.inl hq
  simp only [IsClear, not_forall, not_or, not_le] at hq
  obtain ⟨c, hc, h₁, h₂⟩ := hq
  obtain ⟨hm, -, -, hm', hl, -, hb⟩ := H.cuts.toIsCuts.piece_spec q
  refine Or.inr ⟨c, hc, ?_⟩
  obtain ⟨k₁, k₂⟩ := H.cuts.under_marks c
  obtain ⟨k₃, k₄⟩ := H.cuts.under_inner c
  have b₁ := hb _ (hc ▸ k₁)
  have b₂ := hb _ (hc ▸ k₃)
  have b₃ := hb _ (hc ▸ k₄)
  have b₄ := hb _ (hc ▸ k₂)
  have η0 := H.radii.η_pos
  have ηρ := H.radii.η_lt
  rcases H.cuts.under_between c _ (hc ▸ hm) with h | h | h | h
  · refine Or.inl ⟨le_antisymm h (b₁.resolve_right (by linarith)), ?_⟩
    rcases H.cuts.under_between c _ (hc ▸ hm') with g | g | g | g
    · linarith
    · exact g
    · rcases b₂ with b | b <;> linarith
    · rcases b₂ with b | b <;> linarith
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    rcases H.cuts.under_between c _ (hc ▸ hm') with g | g | g | g
    · linarith
    · linarith
    · exact g
    · rcases b₃ with b | b <;> linarith
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    rcases H.cuts.under_between c _ (hc ▸ hm') with g | g | g | g
    · linarith
    · linarith
    · linarith
    · exact le_antisymm (b₄.resolve_left (by linarith)) g
  · linarith

/-- The new start of the next piece is the new stop of a piece. -/
theorem movedPoint_nextPiece (q : Fin (cutPieces D S).card) :
    movedPoint D F p m η (parent (H.cuts.toIsCuts.nextPiece q))
      (start (H.cuts.toIsCuts.nextPiece q)) = movedPoint D F p m η (parent q) (stop q) := by
  unfold IsCuts.nextPiece
  split_ifs with h
  · rw [parent_pieceFrom, start_pieceFrom, h, movedPoint_outer, movedPoint_outer]
    · rw [point_zero, point_one, D.tail_succEdge]
    all_goals
      intro c hc
      obtain ⟨k₁, k₂⟩ := H.cuts.under_marks c
      have l₁ := (H.cuts.subset _ _ k₁).1
      have l₂ := (H.cuts.subset _ _ k₂).2
      have := H.radii.η_lt
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · rw [zero_sub, abs_neg, abs_of_pos (underParam_mem c).1]
      linarith
  · rw [parent_pieceFrom, start_pieceFrom]

/-- The lines of the inner marks lie within the outer ones. -/
theorem η_lt_side (c : Fin D.numCrossings) :
    η < ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) ∧
      η < ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c)) := by
  obtain ⟨h₁, h₂⟩ := H.radii.low c
  obtain ⟨a, b⟩ := H.germs.side_pos c
  have hw : |det2 (v c) (p c + m c)| = 2 * |det2 (v c) (mid p m c)| := by
    rw [← abs_two, ← abs_mul, det2_mid]
    congr 1
    simp [det2]
    ring
  have hpos := abs_pos.2 (H.germs.det_mid_ne c)
  rw [hw] at h₁ h₂
  rw [← abs_of_pos a, ← abs_of_pos b, abs_div, abs_div, ← mul_div_assoc, ← mul_div_assoc,
    lt_div_iff₀ hpos, lt_div_iff₀ hpos]
  constructor <;> linarith

/-- What is replaced stays near the crossing. -/
theorem norm_lt (c : Fin D.numCrossings) {a b x : ℝ} (ha : |a| ≤ ρ) (hb : |b| ≤ ρ)
    (hx : |x| ≤ ρ) :
    ‖a • v c + b • mid p m c‖ < R / 2 ∧ ‖x • p c‖ < R / 2 ∧ ‖x • m c‖ < R / 2 := by
  have h := H.radii.small c
  have hv := norm_nonneg (v c)
  have hp := norm_nonneg (p c)
  have hm := norm_nonneg (m c)
  have hw : ‖mid p m c‖ ≤ ‖p c‖ + ‖m c‖ := by
    rw [mid, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_add_le (p c) (m c)]
  have hρ := H.ρ_pos
  refine ⟨lt_of_le_of_lt ((norm_add_le _ _).trans ?_) h, lt_of_le_of_lt ?_ h,
    lt_of_le_of_lt ?_ h⟩ <;> simp only [norm_smul, Real.norm_eq_abs]
  · calc |a| * ‖v c‖ + |b| * ‖mid p m c‖ ≤ ρ * ‖v c‖ + ρ * (‖p c‖ + ‖m c‖) :=
        add_le_add (mul_le_mul_of_nonneg_right ha hv)
          (mul_le_mul hb hw (norm_nonneg _) hρ.le)
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_right hx hp).trans
      (mul_le_mul_of_nonneg_left (by linarith) hρ.le)
  · exact (mul_le_mul_of_nonneg_right hx hm).trans
      (mul_le_mul_of_nonneg_left (by linarith) hρ.le)

/-- **The points of the new segments.**  A clear piece is an image; at a crossing the three
replaced pieces are separated by their coordinate along the mean direction. -/
theorem point_cases (q : Fin (cutPieces D S).card) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (movedPoint D F p m η (parent q) (start q))
      (movedPoint D F p m η (parent q) (stop q))) :
    (IsClear D ρ q ∧ ∃ a ∈ Icc (start q) (stop q), z = F (point D (parent q) a)) ∨
    ∃ c, parent q = D.underEdge c ∧ ‖z - F (crossPt D c)‖ < R / 2 ∧
      ∃ x y : ℝ, z = F (crossPt D c) + x • v c + y • mid p m c ∧
      ((start q = underParam D c - η ∧ stop q = underParam D c + η ∧ x = 0 ∧ |y| ≤ η ∧
          (y = -η → z = movedPoint D F p m η (parent q) (start q)) ∧
          (y = η → z = movedPoint D F p m η (parent q) (stop q))) ∨
        (start q = underParam D c - ρ ∧ stop q = underParam D c - η ∧
          -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) ≤ y ∧ y ≤ -η ∧
          (y = -η → z = movedPoint D F p m η (parent q) (stop q)) ∧
          (y = -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) →
            z = movedPoint D F p m η (parent q) (start q))) ∨
        (start q = underParam D c + η ∧ stop q = underParam D c + ρ ∧
          η ≤ y ∧ y ≤ ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) ∧
          (y = η → z = movedPoint D F p m η (parent q) (start q)) ∧
          (y = ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) →
            z = movedPoint D F p m η (parent q) (stop q)))) := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hl := (H.cuts.toIsCuts.piece_spec q).2.2.2.2.1
  have η0 := H.radii.η_pos
  have hρ := H.radii.η_lt
  rcases H.clear_or_zone q with hq | ⟨c, hc, hcase⟩
  · refine Or.inl ⟨hq, lineMap (start q) (stop q) t, ?_, ?_⟩
    · rw [← segment_eq_Icc hl.le, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ht
    · rw [H.affine q hq t ht,
        movedPoint_outer fun c hc => (H.lt_abs_of_clear hq (left_mem_Icc.2 hl.le) hc).1,
        movedPoint_outer fun c hc => (H.lt_abs_of_clear hq (right_mem_Icc.2 hl.le) hc).1]
  refine Or.inr ⟨c, hc, ?_⟩
  obtain ⟨hp, hm⟩ := H.η_lt_side c
  have hin : ∀ {x : ℝ}, |x| = η → movedPoint D F p m η (parent q) (underParam D c + x) =
      F (crossPt D c) + x • mid p m c := fun {x} hx => by
    rw [hc, movedPoint_inner (by simp [hx]), add_sub_cancel_left]
  have hout : ∀ {x : ℝ}, |x| = ρ → movedPoint D F p m η (parent q) (underParam D c + x) =
      F (point D (parent q) (underParam D c + x)) := fun {x} hx => movedPoint_outer fun d hd => by
    obtain rfl : d = c := Sum.inr_injective
      (D.crossing_injective (a₁ := .inr d) (a₂ := .inr c) (hd.symm.trans hc))
    rwa [add_sub_cancel_left, hx]
  have hne := H.germs.det_mid_ne c
  have eη : |η| = η := abs_of_pos η0
  have eρ : |ρ| = ρ := abs_of_pos H.ρ_pos
  rcases hcase with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;> rw [hs, hs']
  · -- the connector before the crossing
    set sm := det2 (v c) (m c) / det2 (v c) (mid p m c) with hsm
    set um := det2 (m c) (mid p m c) / det2 (v c) (mid p m c) with hum
    rw [show underParam D c - ρ = underParam D c + -ρ from sub_eq_add_neg _ _,
      show underParam D c - η = underParam D c + -η from sub_eq_add_neg _ _,
      hout (by rwa [abs_neg]), hin (by rwa [abs_neg]), hc,
      H.germs.under_neg c _ (by linarith [H.radii.ρ_le]) (by linarith), add_sub_cancel_left]
    refine ⟨?_, -((1 - t) * ρ * um), -((1 - t) * ρ * sm + t * η), ?_, Or.inr (Or.inl
      ⟨rfl, rfl, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], fun h => ?_, fun h => ?_⟩)⟩
    · have hb := (convex_ball (0 : ℝ × ℝ) (R / 2)).segment_subset
        (mem_ball_zero_iff.2 (H.norm_lt c (a := 0) (b := 0) (x := -ρ)
          (by simp [H.ρ_pos.le]) (by simp [H.ρ_pos.le]) (by rw [abs_neg, eρ])).2.2)
        (mem_ball_zero_iff.2 (H.norm_lt c (a := 0) (b := -η) (x := 0)
          (by simp [H.ρ_pos.le]) (by rw [abs_neg, eη]; exact hρ.le) (by simp [H.ρ_pos.le])).1)
      rw [segment_eq_image_lineMap] at hb
      have := mem_ball_zero_iff.1 (hb (mem_image_of_mem _ ht))
      refine (congrArg norm ?_).trans_lt this
      simp only [lineMap_apply_module]
      module
    · conv_lhs => rw [eq_smul_add_smul hne (m c)]
      simp only [lineMap_apply_module, hsm, hum]
      module
    · obtain rfl : t = 1 := by nlinarith [ht.2]
      rw [lineMap_apply_one]
    · obtain rfl : t = 0 := by nlinarith [ht.1]
      rw [lineMap_apply_zero]
  · -- the new under segment
    rw [show underParam D c - η = underParam D c + -η from sub_eq_add_neg _ _,
      hin (by rwa [abs_neg]), hin eη]
    refine ⟨?_, 0, (2 * t - 1) * η, ?_, Or.inl ⟨rfl, rfl, rfl, ?_, fun h => ?_, fun h => ?_⟩⟩
    · have hb := (convex_ball (0 : ℝ × ℝ) (R / 2)).segment_subset
        (mem_ball_zero_iff.2 (H.norm_lt c (a := 0) (b := -η) (x := 0)
          (by simp [H.ρ_pos.le]) (by rw [abs_neg, eη]; exact hρ.le) (by simp [H.ρ_pos.le])).1)
        (mem_ball_zero_iff.2 (H.norm_lt c (a := 0) (b := η) (x := 0)
          (by simp [H.ρ_pos.le]) (by rw [eη]; exact hρ.le) (by simp [H.ρ_pos.le])).1)
      rw [segment_eq_image_lineMap] at hb
      have := mem_ball_zero_iff.1 (hb (mem_image_of_mem _ ht))
      refine (congrArg norm ?_).trans_lt this
      simp only [lineMap_apply_module]
      module
    · simp only [lineMap_apply_module]
      module
    · rw [abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    · obtain rfl : t = 0 := by nlinarith [ht.1]
      rw [lineMap_apply_zero]
    · obtain rfl : t = 1 := by nlinarith [ht.2]
      rw [lineMap_apply_one]
  · -- the connector after the crossing
    set sp := det2 (v c) (p c) / det2 (v c) (mid p m c) with hsp
    set up := det2 (p c) (mid p m c) / det2 (v c) (mid p m c) with hup
    rw [hin eη, hout eρ, hc,
      H.germs.under_pos c _ (by linarith [H.ρ_pos]) (by linarith [H.radii.ρ_le]),
      add_sub_cancel_left]
    refine ⟨?_, t * ρ * up, (1 - t) * η + t * ρ * sp, ?_, Or.inr (Or.inr
      ⟨rfl, rfl, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], fun h => ?_, fun h => ?_⟩)⟩
    · have hb := (convex_ball (0 : ℝ × ℝ) (R / 2)).segment_subset
        (mem_ball_zero_iff.2 (H.norm_lt c (a := 0) (b := η) (x := 0)
          (by simp [H.ρ_pos.le]) (by rw [eη]; exact hρ.le) (by simp [H.ρ_pos.le])).1)
        (mem_ball_zero_iff.2 (H.norm_lt c (a := 0) (b := 0) (x := ρ)
          (by simp [H.ρ_pos.le]) (by simp [H.ρ_pos.le]) eρ.le).2.1)
      rw [segment_eq_image_lineMap] at hb
      have := mem_ball_zero_iff.1 (hb (mem_image_of_mem _ ht))
      refine (congrArg norm ?_).trans_lt this
      simp only [lineMap_apply_module]
      module
    · conv_lhs => rw [eq_smul_add_smul hne (p c)]
      simp only [lineMap_apply_module, hsp, hup]
      module
    · obtain rfl : t = 0 := by nlinarith [ht.1]
      rw [lineMap_apply_zero]
    · obtain rfl : t = 1 := by nlinarith [ht.2]
      rw [lineMap_apply_one]

end RepairData

end FloerLinks.SameLink
