/-
The repaired image is a diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.Repaired

/-!
# The position of the repaired image

The new starts of the pieces of a cut diagram, after the repair of its under segments, are in
position: the new segments form a diagram with the combinatorics of the cut one.

## Main results

* `FloerLinks.SameLink.RepairData.isPosition`: the statement.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}

/-- The successor of a piece is the next piece. -/
theorem succEdge_cutDiagram (hS : IsCuts D S) (q : Fin (cutPieces D S).card) :
    (cutDiagram D S hS).succEdge q = hS.nextPiece q :=
  (cutDiagram D S hS).follows_iff.1 (hS.point_start_nextPiece q)

/-- A cut on a piece is one of its ends. -/
theorem IsCuts.eq_end_of_mem (hS : IsCuts D S) {q : Fin (cutPieces D S).card} {y : ℝ}
    (hy : y ∈ S (parent q)) (hyI : y ∈ Icc (start q) (stop q)) : y = start q ∨ y = stop q := by
  rcases (hS.piece_spec q).2.2.2.2.2.2 y hy with h | h
  exacts [Or.inl (le_antisymm h hyI.1), Or.inr (le_antisymm hyI.2 h)]

namespace RepairData

variable {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ} {v p m : Fin D.numCrossings → ℝ × ℝ}
  (H : RepairData D S F r R ρ η v p m)
include H

/-- The new point of the start of the over piece. -/
theorem overPiece_eq (c : Fin D.numCrossings) :
    start (H.cuts.toIsCuts.overPiece c) = overParam D c - ρ ∧
      stop (H.cuts.toIsCuts.overPiece c) = overParam D c + ρ := by
  have hpe := H.cuts.toIsCuts.parent_overPiece c
  obtain ⟨hm, -, -, hm', -, -, hb⟩ := H.cuts.toIsCuts.piece_spec (H.cuts.toIsCuts.overPiece c)
  rw [hpe] at hm hm' hb
  have hin := H.cuts.toIsCuts.overParam_mem_Ioo c
  have hρ := H.ρ_pos
  obtain ⟨k₁, k₂⟩ := H.cuts.over_marks c
  have b₁ := hb _ k₁
  have b₂ := hb _ k₂
  have g₁ := H.cuts.over_between c _ hm
  have g₂ := H.cuts.over_between c _ hm'
  constructor
  · refine le_antisymm (g₁.resolve_right (by linarith [hin.1])) ?_
    exact b₁.resolve_right (by linarith [hin.2])
  · refine le_antisymm (b₂.resolve_left (by linarith [hin.1])) ?_
    exact g₂.resolve_left (by linarith [hin.2])

/-- The ends of the under piece. -/
theorem underPiece_eq (c : Fin D.numCrossings) :
    start (H.cuts.toIsCuts.underPiece c) = underParam D c - η ∧
      stop (H.cuts.toIsCuts.underPiece c) = underParam D c + η := by
  have hu := H.cuts.toIsCuts.underParam_mem_Ioo c
  have η0 := H.radii.η_pos
  have ηρ := H.radii.η_lt
  rcases H.clear_or_zone (H.cuts.toIsCuts.underPiece c) with hq | ⟨d, hd, hcase⟩
  · rcases hq c (H.cuts.toIsCuts.parent_underPiece c) with h | h <;> linarith [hu.1, hu.2]
  · obtain rfl : c = d := Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr d)
      ((H.cuts.toIsCuts.parent_underPiece c).symm.trans hd))
    rcases hcase with h | h | h
    · linarith [hu.2, h.2]
    · exact h
    · linarith [hu.1, h.1]

/-- Outside the replaced part what comes near a crossing has the coordinates of its germ. -/
theorem outer_near {c : Fin D.numCrossings} {e : Fin D.numEdges} {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hout : e = D.underEdge c → ρ ≤ |a - underParam D c|)
    (hn : ‖F (point D e a) - F (crossPt D c)‖ < R) :
    ∃ x y : ℝ, F (point D e a) = F (crossPt D c) + x • v c + y • mid p m c ∧
      ((e = D.overEdge c ∧ x = a - overParam D c ∧ y = 0) ∨
        (e = D.underEdge c ∧
          ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) ≤ y ∧
          (y = ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) → a = underParam D c + ρ)) ∨
        (e = D.underEdge c ∧
          y ≤ -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) ∧
          (y = -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) →
            a = underParam D c - ρ))) := by
  obtain ⟨hp, hm⟩ := H.germs.side_pos c
  rcases H.germs.near_cases ha hn with ⟨he, hz⟩ | ⟨x, he, hz⟩
  · exact ⟨_, _, hz, Or.inl ⟨he, rfl, rfl⟩⟩
  have hab := hout he
  have hρ := H.ρ_pos
  rcases le_or_gt (underParam D c) a with hs | hs
  · rw [if_pos hs, mul_div_assoc] at hz
    rw [abs_of_nonneg (by linarith)] at hab
    refine ⟨_, _, hz, Or.inr (Or.inl ⟨he, mul_le_mul_of_nonneg_right hab hp.le, fun h => ?_⟩)⟩
    linarith [mul_right_cancel₀ hp.ne' h]
  · rw [if_neg (not_le.2 hs), mul_div_assoc] at hz
    rw [abs_of_neg (by linarith)] at hab
    refine ⟨_, _, hz, Or.inr (Or.inr ⟨he, ?_, fun h => ?_⟩)⟩
    · rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hm.le
    · rw [← neg_mul] at h
      linarith [mul_right_cancel₀ hm.ne' h]

/-- The start of a piece stays or is an inner mark. -/
theorem start_cases (q : Fin (cutPieces D S).card) :
    (movedPoint D F p m η (parent q) (start q) = F (point D (parent q) (start q)) ∧
      ∀ c, parent q = D.underEdge c → ρ ≤ |start q - underParam D c|) ∨
    ∃ c, parent q = D.underEdge c ∧ |start q - underParam D c| = η ∧
      movedPoint D F p m η (parent q) (start q) =
        F (crossPt D c) + (start q - underParam D c) • mid p m c := by
  have η0 := H.radii.η_pos
  by_cases hex : ∀ c, parent q = D.underEdge c → ρ ≤ |start q - underParam D c|
  · exact Or.inl ⟨movedPoint_outer fun c hc => H.radii.η_lt.trans_le (hex c hc), hex⟩
  simp only [not_forall, not_le] at hex
  obtain ⟨c, hc, hlt⟩ := hex
  have habs := abs_lt.1 hlt
  have hη : |start q - underParam D c| = η := by
    rcases H.cuts.under_between c _ (hc ▸ (H.cuts.toIsCuts.piece_spec q).1) with h | h | h | h
    · linarith
    · rw [h, sub_sub_cancel_left, abs_neg, abs_of_pos η0]
    · rw [h, add_sub_cancel_left, abs_of_pos η0]
    · linarith
  exact Or.inr ⟨c, hc, hη, by rw [hc, movedPoint_inner hη.le]⟩

/-- Points within half the distance of two crossings belong to one crossing. -/
theorem crossing_eq_of_near {c d : Fin D.numCrossings} {z : ℝ × ℝ}
    (hc : ‖z - F (crossPt D c)‖ < R / 2) (hd : ‖z - F (crossPt D d)‖ < R / 2) : c = d := by
  by_contra hne
  have h := H.germs.dist_cross hne
  rw [← sub_sub_sub_cancel_left _ _ z] at h
  linarith [norm_sub_le (z - F (crossPt D c)) (z - F (crossPt D d))]

/-- The new starts differ. -/
theorem injective_movedPoint :
    Function.Injective fun q : Fin (cutPieces D S).card =>
      movedPoint D F p m η (parent q) (start q) := by
  have hS := H.cuts.toIsCuts
  have hI : ∀ q : Fin (cutPieces D S).card, start q ∈ Icc (0 : ℝ) 1 := fun q =>
    hS.subset _ _ (hS.piece_spec q).1
  have hnear : ∀ {c : Fin D.numCrossings} {x : ℝ}, |x| = η →
      ‖F (crossPt D c) + x • mid p m c - F (crossPt D c)‖ < R / 2 := fun {c x} hx => by
    have h := (H.norm_lt c (a := 0) (b := x) (x := 0) (by simp [H.ρ_pos.le])
      (hx.trans_le H.radii.η_lt.le) (by simp [H.ρ_pos.le])).1
    rwa [zero_smul, zero_add, ← add_sub_cancel_left (F (crossPt D c)) (x • mid p m c)] at h
  have mixed : ∀ (q q' : Fin (cutPieces D S).card) (c : Fin D.numCrossings),
      (∀ d, parent q = D.underEdge d → ρ ≤ |start q - underParam D d|) →
      |start q' - underParam D c| = η →
      F (point D (parent q) (start q)) ≠
        F (crossPt D c) + (start q' - underParam D c) • mid p m c := by
    intro q q' c hout hη he
    have hR := H.germs.R_pos
    obtain ⟨x, y, hz, hcase⟩ := H.outer_near (c := c) (hI q) (hout c) (by
      rw [he]
      linarith [hnear (c := c) hη])
    have hxy := coordinates_unique (H.germs.det_mid_ne c) (a := x) (b := y) (a' := 0)
      (b' := start q' - underParam D c) (by rw [← hz, he, zero_smul, add_zero])
    obtain ⟨hp, hm⟩ := H.η_lt_side c
    have habs := abs_le.1 hη.le
    rcases hcase with ⟨-, -, hy⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩
    · rw [← hxy.2, hy, abs_zero] at hη
      linarith [H.radii.η_pos]
    · linarith [hxy.2]
    · linarith [hxy.2]
  intro q q' he
  simp only at he
  rcases H.start_cases q with ⟨e, hq⟩ | ⟨c, hc, hη, e⟩ <;>
    rcases H.start_cases q' with ⟨e', hq'⟩ | ⟨c', hc', hη', e'⟩ <;> rw [e, e'] at he
  · exact hS.start_injective (H.germs.injective (point_mem_diagramSupport (hI q))
      (point_mem_diagramSupport (hI q')) he)
  · exact absurd he (mixed q q' c' hq hη')
  · exact absurd he.symm (mixed q' q c hq' hη)
  · obtain rfl := H.crossing_eq_of_near (hnear (c := c) hη) (he ▸ hnear (c := c') hη')
    refine piece_ext (hc.trans hc'.symm) ?_
    have h := (coordinates_unique (H.germs.det_mid_ne c) (a := 0) (a' := 0)
      (b := start q - underParam D c) (b' := start q' - underParam D c)
      (by rw [zero_smul, add_zero, he])).2
    linarith

/-- A new segment lies near no crossing of another part. -/
theorem clear_meets_zone {c : Fin D.numCrossings} {q : Fin (cutPieces D S).card}
    (hq : IsClear D ρ q) {a : ℝ} (ha : a ∈ Icc (start q) (stop q)) {x y : ℝ}
    (hn : ‖F (point D (parent q) a) - F (crossPt D c)‖ < R / 2)
    (hz : F (point D (parent q) a) = F (crossPt D c) + x • v c + y • mid p m c)
    (hy : -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) ≤ y)
    (hy' : y ≤ ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c))) :
    (parent q = D.overEdge c ∧ y = 0 ∧ x = a - overParam D c) ∨
    ((a = start q ∨ a = stop q) ∧ parent q = D.underEdge c ∧
      ((y = ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) ∧ a = underParam D c + ρ) ∨
        (y = -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) ∧
          a = underParam D c - ρ))) := by
  have hR := H.germs.R_pos
  obtain ⟨x', y', hz', hcase⟩ := H.outer_near (c := c) (H.cuts.toIsCuts.Icc_subset q ha)
    (fun he => (H.lt_abs_of_clear hq ha he).2) (by linarith)
  obtain ⟨rfl, rfl⟩ := coordinates_unique (H.germs.det_mid_ne c) (hz'.symm.trans hz)
  obtain ⟨k₁, k₂⟩ := H.cuts.under_marks c
  rcases hcase with ⟨he, h₁, h₂⟩ | ⟨he, h₁, h₂⟩ | ⟨he, h₁, h₂⟩
  · exact Or.inl ⟨he, h₂, h₁⟩
  · obtain rfl := h₂ (le_antisymm hy' h₁)
    exact Or.inr ⟨H.cuts.toIsCuts.eq_end_of_mem (he ▸ k₂) ha, he,
      Or.inl ⟨le_antisymm hy' h₁, rfl⟩⟩
  · obtain rfl := h₂ (le_antisymm h₁ hy)
    exact Or.inr ⟨H.cuts.toIsCuts.eq_end_of_mem (he ▸ k₁) ha, he,
      Or.inr ⟨le_antisymm h₁ hy, rfl⟩⟩

/-- The end of a clear piece is an image. -/
theorem image_end {q : Fin (cutPieces D S).card} (hq : IsClear D ρ q) {a : ℝ}
    (ha : a = start q ∨ a = stop q) :
    F (point D (parent q) a) ∈ ({movedPoint D F p m η (parent q) (start q),
      movedPoint D F p m η (parent q) (stop q)} : Set (ℝ × ℝ)) := by
  have hl := (H.cuts.toIsCuts.piece_spec q).2.2.2.2.1
  rcases ha with rfl | rfl
  · exact Or.inl (movedPoint_outer fun c hc =>
      (H.lt_abs_of_clear hq (left_mem_Icc.2 hl.le) hc).1).symm
  · exact Or.inr (movedPoint_outer fun c hc =>
      (H.lt_abs_of_clear hq (right_mem_Icc.2 hl.le) hc).1).symm

/-- Two new segments meet in ends or form a crossing. -/
theorem meet_cases {q q' : Fin (cutPieces D S).card} (hne : q ≠ q')
    (hc : ∀ c, ¬(H.cuts.toIsCuts.overPiece c = q ∧ H.cuts.toIsCuts.underPiece c = q') ∧
      ¬(H.cuts.toIsCuts.overPiece c = q' ∧ H.cuts.toIsCuts.underPiece c = q)) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (movedPoint D F p m η (parent q) (start q))
      (movedPoint D F p m η (parent q) (stop q)))
    (hz' : z ∈ segment ℝ (movedPoint D F p m η (parent q') (start q'))
      (movedPoint D F p m η (parent q') (stop q'))) :
    z ∈ ({movedPoint D F p m η (parent q) (start q),
      movedPoint D F p m η (parent q) (stop q)} : Set (ℝ × ℝ)) := by
  have hS := H.cuts.toIsCuts
  have η0 := H.radii.η_pos
  rcases H.point_cases q hz with ⟨hq, a, ha, rfl⟩ | ⟨c, hpc, hn, x, y, hx, hk⟩
  · rcases H.point_cases q' hz' with ⟨hq', b, hb, hab⟩ | ⟨d, hd, hn', x', y', hx', hk'⟩
    · have hmem : ∀ {f : Fin (cutPieces D S).card} {t : ℝ}, t ∈ Icc (start f) (stop f) →
          point D (parent f) t ∈ segment ℝ ((cutDiagram D S hS).tail f)
            ((cutDiagram D S hS).head f) := fun {f t} ht => by
        show point D (parent f) t ∈
          segment ℝ (point D (parent f) (start f)) (point D (parent f) (stop f))
        rw [segment_point (hS.piece_spec f).2.2.2.2.1.le]
        exact mem_image_of_mem _ ht
      have hpt := H.germs.injective (point_mem_diagramSupport (hS.Icc_subset q ha))
        (point_mem_diagramSupport (hS.Icc_subset q' hb)) hab
      have hend := ((cutDiagram D S hS).meet q q' hne hc ⟨hmem ha, hpt ▸ hmem hb⟩).1
      refine H.image_end hq ?_
      rcases hend with h | h
      exacts [Or.inl (point_injective _ h), Or.inr (point_injective _ h)]
    · obtain ⟨hp, hm⟩ := H.η_lt_side d
      have hrange : -(ρ * (det2 (v d) (m d) / det2 (v d) (mid p m d))) ≤ y' ∧
          y' ≤ ρ * (det2 (v d) (p d) / det2 (v d) (mid p m d)) := by
        rcases hk' with ⟨-, -, -, hy, -⟩ | ⟨-, -, h₁, h₂, -⟩ | ⟨-, -, h₁, h₂, -⟩
        · rw [abs_le] at hy
          constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
      rcases H.clear_meets_zone hq ha hn' hx' hrange.1 hrange.2 with
        ⟨he, hy, hxa⟩ | ⟨hend, -⟩
      · rcases hk' with ⟨hs, hs', hx0, -, -, -⟩ | ⟨-, -, -, h₂, -⟩ | ⟨-, -, h₁, -⟩
        · refine absurd ⟨(hS.eq_overPiece he ?_).symm, (hS.eq_underPiece hd ?_).symm⟩ (hc d).1
          · rw [show overParam D d = a by linarith]
            exact ha
          · rw [hs, hs']
            constructor <;> linarith
        · linarith
        · linarith
      · exact H.image_end hq hend
  · obtain ⟨hp, hm⟩ := H.η_lt_side c
    rcases H.point_cases q' hz' with ⟨hq', b, hb, rfl⟩ | ⟨d, hd, hn', x', y', hx', hk'⟩
    · have hrange : -(ρ * (det2 (v c) (m c) / det2 (v c) (mid p m c))) ≤ y ∧
          y ≤ ρ * (det2 (v c) (p c) / det2 (v c) (mid p m c)) := by
        rcases hk with ⟨-, -, -, hy, -⟩ | ⟨-, -, h₁, h₂, -⟩ | ⟨-, -, h₁, h₂, -⟩
        · rw [abs_le] at hy
          constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
      rcases H.clear_meets_zone hq' hb hn hx hrange.1 hrange.2 with
        ⟨he, hy, hxa⟩ | ⟨-, -, ⟨hy, hb'⟩ | ⟨hy, hb'⟩⟩
      · rcases hk with ⟨hs, hs', hx0, -, -, -⟩ | ⟨-, -, -, h₂, -⟩ | ⟨-, -, h₁, -⟩
        · refine absurd ⟨(hS.eq_overPiece he ?_).symm, (hS.eq_underPiece hpc ?_).symm⟩ (hc c).2
          · rw [show overParam D c = b by linarith]
            exact hb
          · rw [hs, hs']
            constructor <;> linarith
        · linarith
        · linarith
      · rcases hk with ⟨-, -, -, hy', -⟩ | ⟨-, -, -, h₂, -⟩ | ⟨-, -, -, -, -, h⟩
        · rw [abs_le] at hy'
          linarith
        · linarith
        · exact Or.inr (h hy)
      · rcases hk with ⟨-, -, -, hy', -⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, -, h₁, -⟩
        · rw [abs_le] at hy'
          linarith
        · exact Or.inl (h hy)
        · linarith
    · obtain rfl := H.crossing_eq_of_near hn hn'
      have hy := (coordinates_unique (H.germs.det_mid_ne c) (hx.symm.trans hx')).2
      subst hy
      have same : start q ≠ start q' := fun h => hne (piece_ext (hpc.trans hd.symm) h)
      rcases hk with ⟨hs, -, -, hy, h₁, h₂⟩ | ⟨hs, -, -, hy, h₁, -⟩ | ⟨hs, -, hy, -, h₁, -⟩ <;>
        rcases hk' with ⟨hs', -, -, hy', -⟩ | ⟨hs', -, -, hy', -⟩ | ⟨hs', -, hy', -⟩
      · exact absurd (hs.trans hs'.symm) same
      · exact Or.inl (h₁ (by linarith [abs_le.1 hy]))
      · exact Or.inr (h₂ (by linarith [abs_le.1 hy]))
      · exact Or.inr (h₁ (by linarith [abs_le.1 hy']))
      · exact absurd (hs.trans hs'.symm) same
      · linarith
      · exact Or.inl (h₁ (by linarith [abs_le.1 hy']))
      · linarith
      · exact absurd (hs.trans hs'.symm) same

/-- The new head of a piece. -/
theorem moved_head (q : Fin (cutPieces D S).card) :
    movedPoint D F p m η (parent ((cutDiagram D S H.cuts.toIsCuts).succEdge q))
      (start ((cutDiagram D S H.cuts.toIsCuts).succEdge q)) =
        movedPoint D F p m η (parent q) (stop q) :=
  (congrArg (fun f : Fin (cutPieces D S).card => movedPoint D F p m η (parent f) (start f))
    (succEdge_cutDiagram H.cuts.toIsCuts q)).trans (H.movedPoint_nextPiece q)

/-- The ends of the two pieces of a crossing after the repair. -/
theorem ends_eq (c : Fin D.numCrossings) :
    (movedPoint D F p m η (parent (H.cuts.toIsCuts.overPiece c))
        (start (H.cuts.toIsCuts.overPiece c)) = F (crossPt D c) + (-ρ) • v c ∧
      movedPoint D F p m η (parent (H.cuts.toIsCuts.overPiece c))
        (stop (H.cuts.toIsCuts.overPiece c)) = F (crossPt D c) + ρ • v c) ∧
    (movedPoint D F p m η (parent (H.cuts.toIsCuts.underPiece c))
        (start (H.cuts.toIsCuts.underPiece c)) = F (crossPt D c) + (-η) • mid p m c ∧
      movedPoint D F p m η (parent (H.cuts.toIsCuts.underPiece c))
        (stop (H.cuts.toIsCuts.underPiece c)) = F (crossPt D c) + η • mid p m c) := by
  have hne : ∀ d, D.overEdge c ≠ D.underEdge d := fun d h =>
    Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c) (a₂ := .inr d) h)
  obtain ⟨o₁, o₂⟩ := H.overPiece_eq c
  obtain ⟨u₁, u₂⟩ := H.underPiece_eq c
  have η0 := H.radii.η_pos
  have hle : |ρ| ≤ r := (abs_of_pos H.ρ_pos).trans_le H.radii.ρ_le
  rw [IsCuts.parent_overPiece, IsCuts.parent_underPiece, o₁, o₂, u₁, u₂,
    movedPoint_outer (fun d hd => absurd hd (hne d)),
    movedPoint_outer (fun d hd => absurd hd (hne d)),
    movedPoint_inner (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos η0]),
    movedPoint_inner (by rw [add_sub_cancel_left, abs_of_pos η0]),
    H.germs.over_eq c _ (by rw [sub_sub_cancel_left, abs_neg]; exact hle),
    H.germs.over_eq c _ (by rw [add_sub_cancel_left]; exact hle),
    sub_sub_cancel_left, add_sub_cancel_left, sub_sub_cancel_left, add_sub_cancel_left]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The corners of a crossing after the repair. -/
theorem corners_eq (c : Fin D.numCrossings) :
    movedCorners (cutDiagram D S H.cuts.toIsCuts)
      (fun q => movedPoint D F p m η (parent q) (start q)) c =
    {F (crossPt D c) + (-ρ) • v c, F (crossPt D c) + ρ • v c,
      F (crossPt D c) + (-η) • mid p m c, F (crossPt D c) + η • mid p m c} := by
  obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := H.ends_eq c
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← H.moved_head, ← H.moved_head]
  rfl

/-- **The repaired image is a diagram.** -/
theorem isPosition : IsPosition (cutDiagram D S H.cuts.toIsCuts)
    fun q => movedPoint D F p m η (parent q) (start q) := by
  have hS := H.cuts.toIsCuts
  have hseg : ∀ q : Fin (cutPieces D S).card,
      movedSegment (cutDiagram D S hS) (fun q => movedPoint D F p m η (parent q) (start q)) q =
        segment ℝ (movedPoint D F p m η (parent q) (start q))
          (movedPoint D F p m η (parent q) (stop q)) := fun q =>
    congrArg (segment ℝ _) (H.moved_head q)
  have hhead := H.moved_head
  have hρ := H.ρ_pos
  have η0 := H.radii.η_pos
  have hquad : ∀ (c : Fin D.numCrossings) (z : ℝ × ℝ), z ∈ convexHull ℝ (movedCorners
      (cutDiagram D S hS) (fun q => movedPoint D F p m η (parent q) (start q)) c) →
      ‖z - F (crossPt D c)‖ < R / 2 ∧
      ∃ x y : ℝ, z = F (crossPt D c) + x • v c + y • mid p m c ∧ |x| ≤ ρ ∧ |y| ≤ η ∧
        (|x| = ρ → y = 0) ∧ (|y| = η → x = 0) := fun c z hz => by
    rw [H.corners_eq] at hz
    obtain ⟨x, y, hxy, hx, hy, h₁, h₂⟩ := exists_coordinates_of_mem_hull hρ η0 hz
    refine ⟨?_, x, y, hxy, hx, hy, h₁, h₂⟩
    rw [hxy, add_assoc, add_sub_cancel_left]
    exact (H.norm_lt c hx (hy.trans H.radii.η_lt.le) (by simpa using hρ.le : |(0 : ℝ)| ≤ ρ)).1
  refine ⟨H.injective_movedPoint, fun c => ?_, fun q q' hne hc => ?_, fun c q ho hu => ?_,
    fun c d hne => ?_⟩
  · obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := H.ends_eq c
    have k₂ := (hhead (hS.overPiece c)).trans e₂
    have k₄ := (hhead (hS.underPiece c)).trans e₄
    show det2 (movedPoint D F p m η (parent ((cutDiagram D S hS).succEdge (hS.overPiece c)))
          (start ((cutDiagram D S hS).succEdge (hS.overPiece c))) -
        movedPoint D F p m η (parent (hS.overPiece c)) (start (hS.overPiece c)))
      (movedPoint D F p m η (parent ((cutDiagram D S hS).succEdge (hS.underPiece c)))
          (start ((cutDiagram D S hS).succEdge (hS.underPiece c))) -
        movedPoint D F p m η (parent (hS.underPiece c)) (start (hS.underPiece c))) ≠ 0 ∧
      (openSegment ℝ (movedPoint D F p m η (parent (hS.overPiece c)) (start (hS.overPiece c)))
          (movedPoint D F p m η (parent ((cutDiagram D S hS).succEdge (hS.overPiece c)))
            (start ((cutDiagram D S hS).succEdge (hS.overPiece c)))) ∩
        openSegment ℝ (movedPoint D F p m η (parent (hS.underPiece c)) (start (hS.underPiece c)))
          (movedPoint D F p m η (parent ((cutDiagram D S hS).succEdge (hS.underPiece c)))
            (start ((cutDiagram D S hS).succEdge (hS.underPiece c))))).Nonempty
    rw [e₁, k₂, e₃, k₄]
    refine ⟨?_, F (crossPt D c), ?_, ?_⟩
    · rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
        det2_smul_smul]
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (H.germs.det_mid_ne c)
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  · rintro z ⟨hz, hz'⟩
    have hz := (hseg q).subset hz
    have hz' := (hseg q').subset hz'
    exact ⟨(congrArg (fun w => ({movedPoint D F p m η (parent q) (start q), w} : Set (ℝ × ℝ)))
        (hhead q)).symm.subset (H.meet_cases hne hc hz hz'),
      (congrArg (fun w => ({movedPoint D F p m η (parent q') (start q'), w} : Set (ℝ × ℝ)))
        (hhead q')).symm.subset
        (H.meet_cases (Ne.symm hne) (fun c => ⟨(hc c).2, (hc c).1⟩) hz' hz)⟩
  · rintro z ⟨hz, hz'⟩
    have hz' := (hseg q).subset hz'
    obtain ⟨hn, x, y, hxy, hx, hy, h₁, h₂⟩ := hquad c z hz
    obtain ⟨hp, hm⟩ := H.η_lt_side c
    have hy' := abs_le.1 hy
    suffices key : z ∈ ({F (crossPt D c) + (-ρ) • v c, F (crossPt D c) + ρ • v c,
        F (crossPt D c) + (-η) • mid p m c, F (crossPt D c) + η • mid p m c} : Set (ℝ × ℝ)) ∧
        z ∈ ({movedPoint D F p m η (parent q) (start q),
          movedPoint D F p m η (parent q) (stop q)} : Set (ℝ × ℝ)) from
      ⟨(H.corners_eq c).symm.subset key.1,
        (congrArg (fun w => ({movedPoint D F p m η (parent q) (start q), w} : Set (ℝ × ℝ)))
          (hhead q)).symm.subset key.2⟩
    rcases H.point_cases q hz' with ⟨hq, a, ha, rfl⟩ | ⟨d, hd, hn', x', y', hx', hk⟩
    · rcases H.clear_meets_zone hq ha hn hxy (by linarith) (by linarith) with
        ⟨he, hy0, hxa⟩ | ⟨-, -, ⟨hy0, -⟩ | ⟨hy0, -⟩⟩
      · have hna : |a - overParam D c| = ρ := by
          refine le_antisymm (hxa ▸ hx) (not_lt.1 fun hlt => ho ?_)
          obtain ⟨o₁, o₂⟩ := H.overPiece_eq c
          have hl := abs_lt.1 hlt
          rcases hS.eq_or_stop_eq_start (he.trans (hS.parent_overPiece c).symm) ha
              (show a ∈ Icc (start (hS.overPiece c)) (stop (hS.overPiece c)) by
                rw [o₁, o₂]; constructor <;> linarith) with h | ⟨-, h⟩ | ⟨-, h⟩
          · exact h
          · linarith
          · linarith
        subst hy0 hxa
        obtain ⟨k₁, k₂⟩ := H.cuts.over_marks c
        rcases abs_eq hρ.le |>.1 hna with h | h
        · refine ⟨?_, H.image_end hq (hS.eq_end_of_mem (he ▸ (show a ∈ S (D.overEdge c) by
            rwa [show a = overParam D c + ρ by linarith])) ha)⟩
          rw [hxy, h, zero_smul, add_zero]
          simp
        · refine ⟨?_, H.image_end hq (hS.eq_end_of_mem (he ▸ (show a ∈ S (D.overEdge c) by
            rwa [show a = overParam D c - ρ by linarith])) ha)⟩
          rw [hxy, h, zero_smul, add_zero]
          simp
      · linarith
      · linarith
    · obtain rfl := H.crossing_eq_of_near hn hn'
      obtain ⟨-, rfl⟩ := coordinates_unique (H.germs.det_mid_ne c) (hxy.symm.trans hx')
      rcases hk with ⟨hs, hs', -⟩ | ⟨-, -, -, h, h', -⟩ | ⟨-, -, h, -, h', -⟩
      · refine absurd (hS.eq_underPiece hd ?_) hu
        rw [hs, hs']
        constructor <;> linarith
      · obtain rfl : y = -η := le_antisymm h hy'.1
        obtain rfl := h₂ (by rw [abs_neg, abs_of_pos η0])
        refine ⟨?_, Or.inr (h' rfl)⟩
        rw [hxy, zero_smul, add_zero]
        simp
      · obtain rfl : y = η := le_antisymm hy'.2 h
        obtain rfl := h₂ (abs_of_pos η0)
        refine ⟨?_, Or.inl (h' rfl)⟩
        rw [hxy, zero_smul, add_zero]
        simp
  · rintro z ⟨hz, hz'⟩
    exact absurd (H.crossing_eq_of_near (hquad c z hz).1 (hquad d z hz').1) hne

end RepairData

end FloerLinks.SameLink
