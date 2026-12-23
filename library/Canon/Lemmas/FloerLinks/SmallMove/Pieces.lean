/-
The fan motion that carries a diagram onto a nearby one.
-/
import Canon.Lemmas.FloerLinks.SmallMove.Carried
import Canon.Lemmas.FloerLinks.SmallMove.FanMotion

/-!
# A carrier for a small move

The plain segments, the segments of all ladders and the centres of the ladders of a diagram form a
segment system.  Two diagrams with nearby ends of segments are carried from it, the second from
the first by the fan motion of this system, all signs kept.

* `FloerLinks.SmallMove.isSegmentSystem_pieces`: the system.
* `FloerLinks.SmallMove.exists_targets`: where the ends go.
* `FloerLinks.SmallMove.exists_carrier`: the motion.
* `FloerLinks.SmallMove.exists_carrier_fixing`: the motion fixing a set.
-/

noncomputable section

open Set AffineMap GlFoam FoamCat

open scoped NNReal

namespace FloerLinks.SmallMove

variable {D : DrawnDiagram}

/-- The pieces that occur in resolutions and, as points, the centres of the ladders. -/
abbrev CarriedPiece (D : DrawnDiagram) : Type :=
  {x : D.Piece // ∀ e, x = .inl e → D.IsPlain e} ⊕ Fin D.numCrossings

/-- Where such a piece starts. -/
def carriedStart (D : DrawnDiagram) : CarriedPiece D → ℝ × ℝ :=
  Sum.elim (fun x => D.pieceTail x.1) D.ladderMid

/-- Where such a piece ends. -/
def carriedStop (D : DrawnDiagram) : CarriedPiece D → ℝ × ℝ :=
  Sum.elim (fun x => D.pieceHead x.1) D.ladderMid

/-- Pieces that may occur meet only in common ends, whether they occur together or not. -/
theorem piece_meet_of_uncoloured (hD : D.IsUncoloured) {x y : D.Piece} (hxy : x ≠ y)
    (hx : ∀ e, x = .inl e → D.IsPlain e) (hy : ∀ e, y = .inl e → D.IsPlain e) :
    segment ℝ (D.pieceTail x) (D.pieceHead x) ∩ segment ℝ (D.pieceTail y) (D.pieceHead y) ⊆
      ({D.pieceTail x, D.pieceHead x} : Set (ℝ × ℝ)) ∩ {D.pieceTail y, D.pieceHead y} := by
  classical
  by_cases hc : ∃ c i j, x = .inr (c, i) ∧ y = .inr (c, j)
  · obtain ⟨c, i, j, rfl, rfl⟩ := hc
    exact ladder_meet (D.strands_cross c).1 (D.strands_cross c).2 (by simpa using hxy)
  simp only [not_exists, not_and] at hc
  have hlt : ∀ d, min (D.leftColour d) (D.rightColour d) + 1 = 2 := fun d => by
    simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, show ∀ e, D.colour e = 1 from hD]
  let r : D.State := fun d =>
    if x = .inr (d, 3) ∨ y = .inr (d, 3) then ⟨0, Nat.succ_pos _⟩ else ⟨1, by rw [hlt]; norm_num⟩
  have key : ∀ z, z = x ∨ z = y → (∀ e, z = .inl e → D.IsPlain e) →
      D.pieceThickness r z ≠ 0 := by
    rintro (e | ⟨c, i⟩) hz hplain
    · unfold DrawnDiagram.pieceThickness
      rw [Sum.elim_inl, if_pos (hplain e rfl)]
      exact (D.colour_pos e).ne'
    · rw [DrawnDiagram.pieceThickness_inr_of_one _ hD]
      by_cases hi : i = 3
      · subst hi
        simp [r, hz.imp Eq.symm Eq.symm, ladderLabel]
      · have : ¬ (x = .inr (c, 3) ∨ y = .inr (c, 3)) := by
          rintro (h | h) <;> rcases hz with hz | hz
          · exact hi (by simpa using hz.trans h)
          · exact hc c 3 i h hz.symm
          · exact hc c i 3 hz.symm h
          · exact hi (by simpa using hz.trans h)
        simp only [r, if_neg this]
        fin_cases i <;> simp [ladderLabel] at hi ⊢
  exact D.piece_meet r hxy (key x (Or.inl rfl) hx) (key y (Or.inr rfl) hy)

/-- Every point of a ladder is an end of one of its segments. -/
theorem exists_ladder_end : ∀ k : Fin 8, ∃ i, ladderSource i = k ∨ ladderTarget i = k := by
  decide

/-- The centre of a ladder lies in the quadrilateral of its crossing. -/
theorem ladderMid_mem_hull (D : DrawnDiagram) (c : Fin D.numCrossings) :
    D.ladderMid c ∈ convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
  have hc := convex_convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
    D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ))
  have half : ∀ a b : Fin 8, (1 / 2 : ℝ) • (D.node c a + D.node c b) ∈
      convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
        D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) := fun a b =>
    hc.segment_subset (D.node_mem_hull c a) (D.node_mem_hull c b)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  refine hc.segment_subset (half 5 4) (half 7 6)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [← (D.quadCentre_inner c).1, quadCentre]
  show _ = (1 / 4 : ℝ) • (D.node c 5 + D.node c 4 + D.node c 7 + D.node c 6)
  module

/-- The centre of a ladder lies on no piece that may occur, and is the centre of no other. -/
theorem ladderMid_not_mem_piece (D : DrawnDiagram) (c : Fin D.numCrossings) :
    (∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) →
      D.ladderMid c ∉ segment ℝ (D.pieceTail x) (D.pieceHead x)) ∧
    ∀ c', c' ≠ c → D.ladderMid c ≠ D.ladderMid c' := by
  have hcorner : D.ladderMid c ∉ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) := fun h => by
    obtain ⟨k, hk, he⟩ := D.exists_corner c h
    obtain ⟨i, hi⟩ := exists_ladder_end k
    refine D.ladderMid_not_mem c i ?_
    rw [← he]
    rcases hi with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  refine ⟨?_, fun c' hne he => hcorner (D.quad_quad c c' hne.symm
    ⟨ladderMid_mem_hull D c, he ▸ ladderMid_mem_hull D c'⟩).1⟩
  rintro (e | ⟨c', i⟩) hx hm
  · have he := hx e rfl
    exact hcorner (D.quad_edge c e (Ne.symm (he c).1) (Ne.symm (he c).2)
      ⟨ladderMid_mem_hull D c, hm⟩).1
  · rcases eq_or_ne c c' with rfl | hne
    · exact D.ladderMid_not_mem c i hm
    · exact hcorner (D.quad_quad c c' hne ⟨ladderMid_mem_hull D c,
        (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c' _) (D.node_mem_hull c' _) hm⟩).1

/-- **The system.**  The pieces and the centres form a segment system. -/
theorem isSegmentSystem_pieces (hD : D.IsUncoloured) :
    IsSegmentSystem (carriedStart D) (carriedStop D) := by
  refine ⟨?_, ?_⟩
  · rintro (x | c) (y | c') hne p ⟨hp, hp'⟩
    · exact piece_meet_of_uncoloured hD (fun h => hne (congrArg _ (Subtype.ext h))) x.2 y.2
        ⟨hp, hp'⟩
    · simp only [carriedStart, carriedStop, Sum.elim_inr, segment_same, mem_singleton_iff] at hp'
      exact absurd (hp' ▸ hp) ((ladderMid_not_mem_piece D c').1 x.1 x.2)
    · simp only [carriedStart, carriedStop, Sum.elim_inr, segment_same, mem_singleton_iff] at hp
      exact absurd (hp ▸ hp') ((ladderMid_not_mem_piece D c).1 y.1 y.2)
    · simp only [carriedStart, carriedStop, Sum.elim_inr, segment_same, mem_singleton_iff] at hp hp'
      exact absurd (hp.symm.trans hp')
        ((ladderMid_not_mem_piece D c).2 c' fun h => hne (congrArg _ h.symm))
  · rintro (x | c) (y | c') hne he
    · exact absurd he (D.pieceTail_ne_pieceHead _)
    · exact absurd he (D.pieceTail_ne_pieceHead _)
    · exact (ladderMid_not_mem_piece D c).1 y.1 y.2
    · simp only [carriedStart, carriedStop, Sum.elim_inr, segment_same, mem_singleton_iff]
      exact (ladderMid_not_mem_piece D c).2 c' fun h => hne (congrArg _ h.symm)

/-- Ladders between corners that differ little differ little. -/
theorem norm_ladderNode_sub_le {a b e f a' b' e' f' : ℝ × ℝ} {η : ℝ} (h₁ : ‖a' - a‖ ≤ η)
    (h₂ : ‖b' - b‖ ≤ η) (h₃ : ‖e' - e‖ ≤ η) (h₄ : ‖f' - f‖ ≤ η) (k : Fin 8) :
    ‖ladderNode a' b' e' f' k - ladderNode a b e f k‖ ≤ η := by
  have hlin : ladderNode a' b' e' f' k - ladderNode a b e f k =
      ladderNode (a' - a) (b' - b) (e' - e) (f' - f) k := by
    fin_cases k <;> simp [ladderNode, halfway, ladderCentre, Prod.ext_iff] <;> constructor <;> ring
  rw [hlin, ← mem_closedBall_zero_iff]
  refine convexHull_min ?_ (convex_closedBall _ _) (ladderNode_mem_convexHull k)
  simp only [insert_subset_iff, singleton_subset_iff, mem_closedBall_zero_iff]
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- The signs of the crossings do not change under small moves. -/
theorem exists_positive_iff (D : DrawnDiagram) :
    ∃ η > 0, ∀ c, ∀ a b e f : ℝ × ℝ, ‖a - D.tail (D.overEdge c)‖ < η →
      ‖b - D.head (D.overEdge c)‖ < η → ‖e - D.tail (D.underEdge c)‖ < η →
      ‖f - D.head (D.underEdge c)‖ < η → (0 < det2 (b - a) (f - e) ↔ D.IsPositive c) := by
  have hcont : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      det2 (x.2.1 - x.1) (x.2.2.2 - x.2.2.1) := by
    unfold det2
    fun_prop
  have hev : ∀ c : Fin D.numCrossings, ∀ᶠ x in nhds (D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)),
      (0 < det2 (x.2.1 - x.1) (x.2.2.2 - x.2.2.1) ↔ D.IsPositive c) := by
    intro c
    rcases lt_or_gt_of_ne (D.crosses c).1 with h | h
    · filter_upwards [(hcont.tendsto _).eventually (Iio_mem_nhds h)] with x hx
      exact iff_of_false (not_lt.2 (le_of_lt hx)) (not_lt.2 h.le)
    · filter_upwards [(hcont.tendsto _).eventually (Ioi_mem_nhds h)] with x hx
      exact iff_of_true hx h
  choose r hr hball using fun c => Metric.eventually_nhds_iff.1 (hev c)
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ c, η ≤ r c := by
    rcases isEmpty_or_nonempty (Fin D.numCrossings) with hE | hE
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨c₀, hc₀⟩ := Finite.exists_min r
      exact ⟨r c₀, hr c₀, hc₀⟩
  refine ⟨η, hη, fun c a b e f h₁ h₂ h₃ h₄ => hball c (y := (a, b, e, f)) ?_⟩
  refine lt_of_lt_of_le ?_ (hle c)
  rw [dist_eq_norm]
  exact max_lt h₁ (max_lt h₂ (max_lt h₃ h₄))

/-- **The targets.**  For a diagram whose segments correspond to those of `D` with nearby ends the
ends, ladder points and ladder centres of `D` have targets in it, near them, signs kept. -/
theorem exists_targets (D : DrawnDiagram) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ (D' : DrawnDiagram) (ε : Fin D.numEdges ≃ Fin D'.numEdges)
      (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
      (∀ c, D'.overEdge (σ c) = ε (D.overEdge c)) →
      (∀ c, D'.underEdge (σ c) = ε (D.underEdge c)) →
      (∀ e, ‖D'.tail (ε e) - D.tail e‖ < η ∧ ‖D'.head (ε e) - D.head e‖ < η) →
      (∀ c, D'.IsPositive (σ c) ↔ D.IsPositive c) ∧
        ∃ g : ℝ × ℝ → ℝ × ℝ,
          (∀ e, g (D.tail e) = D'.tail (ε e) ∧ g (D.head e) = D'.head (ε e)) ∧
          (∀ c k, g (D.node c k) = D'.node (σ c) k) ∧
          (∀ c, g (D.ladderMid c) = D'.ladderMid (σ c)) ∧
          ∀ t : CarriedPiece D, ‖g (carriedStart D t) - carriedStart D t‖ < ρ ∧
            ‖g (carriedStop D t) - carriedStop D t‖ < ρ := by
  classical
  obtain ⟨η₂, hη₂, hsign⟩ := exists_positive_iff D
  obtain ⟨η₃, hη₃, hsep⟩ : ∃ η₃ > 0, ∀ e e', D.head e ≠ D.tail e' →
      2 * η₃ ≤ ‖D.head e - D.tail e'‖ := by
    set S := Finset.univ.filter fun p : Fin D.numEdges × Fin D.numEdges => D.head p.1 ≠ D.tail p.2
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1, one_pos, fun e e' h => absurd (show (e, e') ∈ S by simp [S, h]) ?_⟩
      simp [hS]
    · obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => ‖D.head p.1 - D.tail p.2‖) hS
      have hpos : 0 < ‖D.head p.1 - D.tail p.2‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
      exact ⟨‖D.head p.1 - D.tail p.2‖ / 2, by positivity, fun e e' h =>
        (by ring : 2 * (‖D.head p.1 - D.tail p.2‖ / 2) = ‖D.head p.1 - D.tail p.2‖).trans_le
          (hmin (e, e') (by simp [S, h]))⟩
  set η := min η₂ (min η₃ ρ) with hη
  have hη0 : 0 < η := lt_min hη₂ (lt_min hη₃ hρ)
  have l₂ : η ≤ η₂ := min_le_left _ _
  have l₃ : η ≤ η₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have l₄ : η ≤ ρ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨η / 2, half_pos hη0, fun D' ε σ hover hunder hclose => ?_⟩
  have hpos : ∀ c, D'.IsPositive (σ c) ↔ D.IsPositive c := fun c => by
    unfold DrawnDiagram.IsPositive
    rw [hover, hunder]
    exact hsign c _ _ _ _ ((hclose _).1.trans_le (by linarith))
      ((hclose _).2.trans_le (by linarith)) ((hclose _).1.trans_le (by linarith))
      ((hclose _).2.trans_le (by linarith))
  have hjoin : ∀ e e', D.head e = D.tail e' → D'.head (ε e) = D'.tail (ε e') := by
    intro e e' he
    obtain ⟨e₁, he₁, -⟩ := D'.existsUnique_next (ε e)
    obtain ⟨e₀, rfl⟩ := ε.surjective e₁
    suffices D.head e = D.tail e₀ by
      obtain rfl := (D.existsUnique_next e).unique this.symm he.symm
      exact he₁.symm
    by_contra hne
    have h₀ := (hclose e₀).1
    rw [he₁] at h₀
    have := norm_sub_le_norm_sub_add_norm_sub (D.head e) (D'.head (ε e)) (D.tail e₀)
    rw [norm_sub_rev (D.head e) (D'.head (ε e))] at this
    linarith [hsep e e₀ hne, (hclose e).2]
  have hstrand : ∀ c, D'.leftStrand (σ c) = ε (D.leftStrand c) ∧
      D'.rightStrand (σ c) = ε (D.rightStrand c) := fun c => by
    simp only [DrawnDiagram.leftStrand, DrawnDiagram.rightStrand, hpos]
    by_cases hp : D.IsPositive c <;> simp [hp, hover, hunder]
  have hnode : ∀ c k, ‖D'.node (σ c) k - D.node c k‖ ≤ η / 2 := fun c k => by
    unfold DrawnDiagram.node
    rw [(hstrand c).1, (hstrand c).2]
    exact norm_ladderNode_sub_le (hclose _).1.le (hclose _).1.le (hclose _).2.le (hclose _).2.le k
  have hmidle : ∀ c, ‖D'.ladderMid (σ c) - D.ladderMid c‖ ≤ η / 2 := fun c => by
    rw [← (D'.quadCentre_inner (σ c)).1, ← (D.quadCentre_inner c).1, quadCentre, quadCentre,
      ← smul_sub, norm_smul]
    simp only [Matrix.cons_val]
    rw [show D'.node (σ c) 5 + D'.node (σ c) 4 + D'.node (σ c) 7 + D'.node (σ c) 6 -
        (D.node c 5 + D.node c 4 + D.node c 7 + D.node c 6) = (D'.node (σ c) 5 - D.node c 5) +
        (D'.node (σ c) 4 - D.node c 4) + (D'.node (σ c) 7 - D.node c 7) +
        (D'.node (σ c) 6 - D.node c 6) by abel]
    have h := (norm_add₄_le (a := D'.node (σ c) 5 - D.node c 5)
      (b := D'.node (σ c) 4 - D.node c 4) (c := D'.node (σ c) 7 - D.node c 7)
      (d := D'.node (σ c) 6 - D.node c 6))
    norm_num
    linarith [hnode c 5, hnode c 4, hnode c 7, hnode c 6]
  -- the targets of the ends
  let q : (Fin D.numEdges × Bool) ⊕ (Fin D.numCrossings × {k : Fin 8 // 4 ≤ k}) ⊕
      Fin D.numCrossings → ℝ × ℝ :=
    Sum.elim (fun x => bif x.2 then D.head x.1 else D.tail x.1)
      (Sum.elim (fun x => D.node x.1 x.2.1) D.ladderMid)
  let F : (Fin D.numEdges × Bool) ⊕ (Fin D.numCrossings × {k : Fin 8 // 4 ≤ k}) ⊕
      Fin D.numCrossings → ℝ × ℝ :=
    Sum.elim (fun x => bif x.2 then D'.head (ε x.1) else D'.tail (ε x.1))
      (Sum.elim (fun x => D'.node (σ x.1) x.2.1) fun c => D'.ladderMid (σ c))
  have htinj : Function.Injective D.tail := fun x y hxy => by
    obtain ⟨z, hz, -⟩ := D.existsUnique_prev x
    exact (D.existsUnique_next z).unique hz.symm (hxy.symm.trans hz.symm)
  have hendne : ∀ (x : Fin D.numEdges × Bool) (c : Fin D.numCrossings) (k : Fin 8), 4 ≤ k →
      (bif x.2 then D.head x.1 else D.tail x.1) ≠ D.node c k := fun x c k hk h => by
    cases hx : x.2 <;> rw [hx] at h
    exacts [(D.inner_ne_end c hk x.1).1 h.symm, (D.inner_ne_end c hk x.1).2 h.symm]
  have hmidne : ∀ (c : Fin D.numCrossings),
      (∀ c' k, D.node c' k ≠ D.ladderMid c) ∧
      ∀ x : Fin D.numEdges × Bool, (bif x.2 then D.head x.1 else D.tail x.1) ≠ D.ladderMid c := by
    intro c
    have hn : ∀ c' k, D.node c' k ≠ D.ladderMid c := fun c' k h => by
      obtain ⟨i, hi⟩ := exists_ladder_end k
      refine (ladderMid_not_mem_piece D c).1 (.inr (c', i)) (fun e h => by cases h) ?_
      rw [← h]
      rcases hi with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    refine ⟨hn, fun x h => ?_⟩
    by_cases hp : D.IsPlain x.1
    · refine (ladderMid_not_mem_piece D c).1 (.inl x.1) (fun e h' => by cases h'; exact hp) ?_
      rw [← h]
      cases x.2
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · obtain ⟨⟨c', l⟩, hl⟩ := D.not_isPlain_iff.1 hp
      cases l <;> cases hx : x.2 <;> rw [hx] at h <;> simp only [DrawnDiagram.strand, cond_true,
        cond_false] at hl h <;> rw [← hl] at h
      exacts [hn c' 1 h, hn c' 3 h, hn c' 0 h, hn c' 2 h]
  have hfac : Function.FactorsThrough F q := by
    rintro (⟨e, b⟩ | ⟨c, k⟩ | c) (⟨e', b'⟩ | ⟨c', k'⟩ | c') h <;>
      simp only [q, Sum.elim_inl, Sum.elim_inr] at h
    · cases b <;> cases b' <;> simp only [cond_true, cond_false] at h <;>
        simp only [F, Sum.elim_inl, cond_true, cond_false]
      · rw [htinj h]
      · exact (hjoin _ _ h.symm).symm
      · exact hjoin _ _ h
      · rw [D.head_injective h]
    · exact absurd h (hendne (e, b) c' k'.1 k'.2)
    · exact absurd h ((hmidne c').2 (e, b))
    · exact absurd h.symm (hendne (e', b') c k.1 k.2)
    · obtain ⟨rfl, hk⟩ := D.inner_inj k.2 h
      obtain rfl := Subtype.ext hk
      rfl
    · exact absurd h ((hmidne c').1 c k.1)
    · exact absurd h.symm ((hmidne c).2 (e', b'))
    · exact absurd h.symm ((hmidne c).1 c' k'.1)
    · obtain rfl : c = c' := by_contra fun hne => (ladderMid_not_mem_piece D c).2 c' (Ne.symm hne) h
      rfl
  set g : ℝ × ℝ → ℝ × ℝ := Function.extend q F id with hg
  have hgq : ∀ j, g (q j) = F j := fun j => hfac.extend_apply _ j
  have hgt : ∀ e, g (D.tail e) = D'.tail (ε e) := fun e => hgq (.inl (e, false))
  have hgh : ∀ e, g (D.head e) = D'.head (ε e) := fun e => hgq (.inl (e, true))
  have hgn : ∀ c k, g (D.node c k) = D'.node (σ c) k := by
    intro c k
    by_cases hk : 4 ≤ k
    · exact hgq (.inr (.inl (c, ⟨k, hk⟩)))
    · obtain ⟨hl, hr⟩ := hstrand c
      fin_cases k <;>
        first
          | exact absurd (by decide) hk
          | exact (hgt _).trans (by rw [← hl]; rfl)
          | exact (hgt _).trans (by rw [← hr]; rfl)
          | exact (hgh _).trans (by rw [← hl]; rfl)
          | exact (hgh _).trans (by rw [← hr]; rfl)
  have hgm : ∀ c, g (D.ladderMid c) = D'.ladderMid (σ c) := fun c => hgq (.inr (.inr c))
  have hgnear : ∀ t : CarriedPiece D,
      ‖g (carriedStart D t) - carriedStart D t‖ < η ∧
        ‖g (carriedStop D t) - carriedStop D t‖ < η := by
    rintro (⟨e | ⟨c, i⟩, hx⟩ | c)
    · show ‖g (D.tail e) - D.tail e‖ < η ∧ ‖g (D.head e) - D.head e‖ < η
      rw [hgt, hgh]
      exact ⟨(hclose e).1.trans (half_lt_self hη0), (hclose e).2.trans (half_lt_self hη0)⟩
    · show ‖g (D.node c _) - D.node c _‖ < η ∧ ‖g (D.node c _) - D.node c _‖ < η
      rw [hgn, hgn]
      exact ⟨(hnode c _).trans_lt (half_lt_self hη0), (hnode c _).trans_lt (half_lt_self hη0)⟩
    · show ‖g (D.ladderMid c) - D.ladderMid c‖ < η ∧ ‖g (D.ladderMid c) - D.ladderMid c‖ < η
      rw [hgm]
      exact ⟨(hmidle c).trans_lt (half_lt_self hη0), (hmidle c).trans_lt (half_lt_self hη0)⟩
  exact ⟨hpos, g, fun e => ⟨hgt e, hgh e⟩, hgn, hgm,
    fun t => ⟨(hgnear t).1.trans_le l₄, (hgnear t).2.trans_le l₄⟩⟩

/-- The diagram `D'` has the ends, ladder points and centres of `D` in the set where they are. -/
def KeepsPoints (D D' : DrawnDiagram) (X : Set (ℝ × ℝ)) (ε : Fin D.numEdges ≃ Fin D'.numEdges)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop :=
  (∀ e, (D.tail e ∈ X → D'.tail (ε e) = D.tail e) ∧
    (D.head e ∈ X → D'.head (ε e) = D.head e)) ∧
  (∀ c k, D.node c k ∈ X → D'.node (σ c) k = D.node c k) ∧
  ∀ c, D.ladderMid c ∈ X → D'.ladderMid (σ c) = D.ladderMid c

/-- **The carrier fixing a set.**  Two diagrams near `D` that keep its points in a set on which a
cut-off of its pieces vanishes are carried from it fixing the set. -/
theorem exists_carrier_fixing (hD : D.IsUncoloured) {ρ : ℝ} (hρ : 0 < ρ) {X : Set (ℝ × ℝ)}
    {δ : ℝ × ℝ → ℝ} {K : ℝ≥0} (hδ : LipschitzWith K δ) (hX : ∀ x ∈ X, δ x = 0)
    (hδseg : ∀ t : CarriedPiece D,
      (carriedStart D t ∉ X → 0 < δ (carriedStart D t) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) * δ (carriedStart D t) ≤ δ (lineMap (carriedStart D t) (carriedStop D t) s)) ∧
      (carriedStop D t ∉ X → 0 < δ (carriedStop D t) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        s * δ (carriedStop D t) ≤ δ (lineMap (carriedStart D t) (carriedStop D t) s))) :
    ∃ η > 0, ∀ (D₁ D₂ : DrawnDiagram) (ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges)
      (σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings) (ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges)
      (σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings),
      (∀ c, D₁.overEdge (σ₁ c) = ε₁ (D.overEdge c)) →
      (∀ c, D₁.underEdge (σ₁ c) = ε₁ (D.underEdge c)) →
      (∀ e, ‖D₁.tail (ε₁ e) - D.tail e‖ < η ∧ ‖D₁.head (ε₁ e) - D.head e‖ < η) →
      (∀ c, D₂.overEdge (σ₂ c) = ε₂ (D.overEdge c)) →
      (∀ c, D₂.underEdge (σ₂ c) = ε₂ (D.underEdge c)) →
      (∀ e, ‖D₂.tail (ε₂ e) - D.tail e‖ < η ∧ ‖D₂.head (ε₂ e) - D.head e‖ < η) →
      KeepsPoints D D₁ X ε₁ σ₁ → KeepsPoints D D₂ X ε₂ σ₂ →
      ∃ (π : (ℝ × ℝ) ≃ₜ ℝ × ℝ) (ψ : PlaneIsotopy),
        (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) ∧
        (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) ∧
        IsCarrying π.toEquiv ε₁ σ₁ ∧
        IsCarrying (π.toEquiv.trans (ψ.toFun 1).toEquiv) ε₂ σ₂ ∧
        (∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) →
          (∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (D.pieceTail x) (D.pieceHead x) s) =
            lineMap (π (D.pieceTail x)) (π (D.pieceHead x)) s) ∧
          MovesAsFan ψ (π (D.pieceTail x)) (π (D.pieceHead x))
              (ψ.toFun 1 (π (D.pieceTail x))) (ψ.toFun 1 (π (D.pieceHead x))) ∧
            ∀ v, v = D.pieceTail x ∨ v = D.pieceHead x →
              ‖π v - v‖ < ρ ∧ ‖ψ.toFun 1 (π v) - v‖ < ρ) ∧
        ∀ x ∈ X, π x = x ∧ ∀ z, ψ.toFun z x = x := by
  classical
  obtain ⟨η₁, hη₁, hmove⟩ := (isSegmentSystem_pieces hD).exists_fanMotion_fixing hδ hX hδseg
  obtain ⟨η, hη, htarget⟩ := exists_targets D (lt_min hη₁ hρ)
  refine ⟨η, hη, fun D₁ D₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂ hk₁ hk₂ => ?_⟩
  obtain ⟨hp₁, g₁, he₁, hn₁, hm₁, hd₁⟩ := htarget D₁ ε₁ σ₁ ho₁ hu₁ hc₁
  obtain ⟨hp₂, g₂, he₂, hn₂, hm₂, hd₂⟩ := htarget D₂ ε₂ σ₂ ho₂ hu₂ hc₂
  have hkeep : ∀ {D' : DrawnDiagram} {ε : Fin D.numEdges ≃ Fin D'.numEdges}
      {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {g : ℝ × ℝ → ℝ × ℝ},
      KeepsPoints D D' X ε σ → (∀ e, g (D.tail e) = D'.tail (ε e) ∧ g (D.head e) = D'.head (ε e)) →
      (∀ c k, g (D.node c k) = D'.node (σ c) k) →
      (∀ c, g (D.ladderMid c) = D'.ladderMid (σ c)) → ∀ t : CarriedPiece D,
        (carriedStart D t ∈ X → g (carriedStart D t) = carriedStart D t) ∧
        (carriedStop D t ∈ X → g (carriedStop D t) = carriedStop D t) := by
    rintro D' ε σ g ⟨hke, hkn, hkm⟩ he hn hm (⟨e | ⟨c, i⟩, hx⟩ | c)
    · exact ⟨fun h => (he e).1.trans ((hke e).1 h), fun h => (he e).2.trans ((hke e).2 h)⟩
    · exact ⟨fun h => (hn c _).trans (hkn c _ h), fun h => (hn c _).trans (hkn c _ h)⟩
    · exact ⟨fun h => (hm c).trans (hkm c h), fun h => (hm c).trans (hkm c h)⟩
  obtain ⟨π, ψ, hlow, hhigh, hpt, hseg, hfixed⟩ := hmove g₁ g₂
    (fun t => ⟨(hd₁ t).1.trans_le (min_le_left _ _), (hd₁ t).2.trans_le (min_le_left _ _)⟩)
    (fun t => ⟨(hd₂ t).1.trans_le (min_le_left _ _), (hd₂ t).2.trans_le (min_le_left _ _)⟩)
    fun t => ⟨fun h => ⟨(hkeep hk₁ he₁ hn₁ hm₁ t).1 h, (hkeep hk₂ he₂ hn₂ hm₂ t).1 h⟩,
      fun h => ⟨(hkeep hk₁ he₁ hn₁ hm₁ t).2 h, (hkeep hk₂ he₂ hn₂ hm₂ t).2 h⟩⟩
  have hpiece : ∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) →
      π (D.pieceTail x) = g₁ (D.pieceTail x) ∧ π (D.pieceHead x) = g₁ (D.pieceHead x) ∧
        ψ.toFun 1 (g₁ (D.pieceTail x)) = g₂ (D.pieceTail x) ∧
        ψ.toFun 1 (g₁ (D.pieceHead x)) = g₂ (D.pieceHead x) := fun x hx => hpt (.inl ⟨x, hx⟩)
  have hnode : ∀ c k, π (D.node c k) = g₁ (D.node c k) ∧
      ψ.toFun 1 (g₁ (D.node c k)) = g₂ (D.node c k) := fun c k => by
    obtain ⟨i, hi⟩ := exists_ladder_end k
    obtain ⟨a, b, a', b'⟩ := hpiece (.inr (c, i)) fun e h => by cases h
    rcases hi with rfl | rfl
    exacts [⟨a, a'⟩, ⟨b, b'⟩]
  have hend : ∀ e, (π (D.tail e) = g₁ (D.tail e) ∧ ψ.toFun 1 (g₁ (D.tail e)) = g₂ (D.tail e)) ∧
      (π (D.head e) = g₁ (D.head e) ∧ ψ.toFun 1 (g₁ (D.head e)) = g₂ (D.head e)) := by
    intro e
    by_cases hp : D.IsPlain e
    · obtain ⟨a, b, a', b'⟩ := hpiece (.inl e) fun e' h => by cases h; exact hp
      exact ⟨⟨a, a'⟩, b, b'⟩
    · obtain ⟨⟨c, l⟩, rfl⟩ := D.not_isPlain_iff.1 hp
      cases l
      exacts [⟨hnode c 1, hnode c 3⟩, ⟨hnode c 0, hnode c 2⟩]
  have hmiddle : ∀ (r : D.State) (x : D.Piece), D.pieceThickness r x ≠ 0 →
      ∀ e, x = .inl e → D.IsPlain e := fun r x hx e he => D.isPlain_of_present r (he ▸ hx)
  have hseg' : ∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) →
      MovesAsFan ψ (g₁ (D.pieceTail x)) (g₁ (D.pieceHead x)) (g₂ (D.pieceTail x))
          (g₂ (D.pieceHead x)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (D.pieceTail x) (D.pieceHead x) s) =
          lineMap (g₁ (D.pieceTail x)) (g₁ (D.pieceHead x)) s :=
    fun x hx => hseg (.inl ⟨x, hx⟩) (D.pieceTail_ne_pieceHead x)
  have hhalf : ∀ p q : ℝ × ℝ, lineMap p q (1 / 2 : ℝ) = (1 / 2 : ℝ) • (p + q) := fun p q => by
    simp only [lineMap_apply_module]
    module
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨π, ψ, hlow, hhigh,
    ⟨ho₁, hu₁, hp₁, fun e => (hend e).1.1.trans (he₁ e).1, fun e => (hend e).2.1.trans (he₁ e).2,
      fun c k => (hnode c k).1.trans (hn₁ c k), fun c => (hpt (.inr c)).1.trans (hm₁ c),
      fun r x hx => ?_⟩,
    ⟨ho₂, hu₂, hp₂,
      fun e => (congrArg (ψ.toFun 1) (hend e).1.1).trans ((hend e).1.2.trans (he₂ e).1),
      fun e => (congrArg (ψ.toFun 1) (hend e).2.1).trans ((hend e).2.2.trans (he₂ e).2),
      fun c k => (congrArg (ψ.toFun 1) (hnode c k).1).trans ((hnode c k).2.trans (hn₂ c k)),
      fun c => (congrArg (ψ.toFun 1) (hpt (.inr c)).1).trans
        ((hpt (.inr c)).2.2.1.trans (hm₂ c)),
      fun r x hx => ?_⟩, fun x hx => ?_, hfixed⟩
  · obtain ⟨a, b, -, -⟩ := hpiece x (hmiddle r x hx)
    show π _ = (1 / 2 : ℝ) • (π _ + π _)
    rw [← hhalf, (hseg' x (hmiddle r x hx)).2 _ hI, hhalf, a, b]
  · obtain ⟨a, b, a', b'⟩ := hpiece x (hmiddle r x hx)
    obtain ⟨hf, hl⟩ := hseg' x (hmiddle r x hx)
    show ψ.toFun 1 (π _) = (1 / 2 : ℝ) • (ψ.toFun 1 (π _) + ψ.toFun 1 (π _))
    rw [← hhalf, hl _ hI, hf.apply_one hI, a, b, a', b', hhalf]
  · obtain ⟨a, b, a', b'⟩ := hpiece x hx
    obtain ⟨hf, hl⟩ := hseg' x hx
    rw [a, b, a', b']
    refine ⟨hl, hf, fun v hv => ?_⟩
    obtain ⟨u₁, w₁⟩ := hd₁ (.inl ⟨x, hx⟩)
    obtain ⟨u₂, w₂⟩ := hd₂ (.inl ⟨x, hx⟩)
    rcases hv with rfl | rfl
    · exact ⟨(congrArg (‖· - D.pieceTail x‖) a).trans_lt (u₁.trans_le (min_le_right _ _)),
        (congrArg (‖ψ.toFun 1 · - D.pieceTail x‖) a).trans_lt
          ((congrArg (‖· - D.pieceTail x‖) a').trans_lt (u₂.trans_le (min_le_right _ _)))⟩
    · exact ⟨(congrArg (‖· - D.pieceHead x‖) b).trans_lt (w₁.trans_le (min_le_right _ _)),
        (congrArg (‖ψ.toFun 1 · - D.pieceHead x‖) b).trans_lt
          ((congrArg (‖· - D.pieceHead x‖) b').trans_lt (w₂.trans_le (min_le_right _ _)))⟩

/-- **The carrier.**  Two diagrams whose segments correspond to those of `D` with nearby ends are
carried from `D`: the first by a homeomorphism that is affine on every piece, the second from
there by an isotopy that moves the pieces as fans, all ends staying within any given distance. -/
theorem exists_carrier (hD : D.IsUncoloured) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ (D₁ D₂ : DrawnDiagram) (ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges)
      (σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings) (ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges)
      (σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings),
      (∀ c, D₁.overEdge (σ₁ c) = ε₁ (D.overEdge c)) →
      (∀ c, D₁.underEdge (σ₁ c) = ε₁ (D.underEdge c)) →
      (∀ e, ‖D₁.tail (ε₁ e) - D.tail e‖ < η ∧ ‖D₁.head (ε₁ e) - D.head e‖ < η) →
      (∀ c, D₂.overEdge (σ₂ c) = ε₂ (D.overEdge c)) →
      (∀ c, D₂.underEdge (σ₂ c) = ε₂ (D.underEdge c)) →
      (∀ e, ‖D₂.tail (ε₂ e) - D.tail e‖ < η ∧ ‖D₂.head (ε₂ e) - D.head e‖ < η) →
      ∃ (π : (ℝ × ℝ) ≃ₜ ℝ × ℝ) (ψ : PlaneIsotopy),
        (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) ∧
        (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) ∧
        IsCarrying π.toEquiv ε₁ σ₁ ∧
        IsCarrying (π.toEquiv.trans (ψ.toFun 1).toEquiv) ε₂ σ₂ ∧
        ∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) →
          (∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (D.pieceTail x) (D.pieceHead x) s) =
            lineMap (π (D.pieceTail x)) (π (D.pieceHead x)) s) ∧
          MovesAsFan ψ (π (D.pieceTail x)) (π (D.pieceHead x))
              (ψ.toFun 1 (π (D.pieceTail x))) (ψ.toFun 1 (π (D.pieceHead x))) ∧
            ∀ v, v = D.pieceTail x ∨ v = D.pieceHead x →
              ‖π v - v‖ < ρ ∧ ‖ψ.toFun 1 (π v) - v‖ < ρ := by
  obtain ⟨η, hη, hcarrier⟩ := exists_carrier_fixing hD hρ (X := ∅) (δ := fun _ => 1)
    (LipschitzWith.const 1) (fun x hx => hx.elim) fun t =>
      ⟨fun _ => ⟨one_pos, fun s hs => by linarith [hs.1]⟩,
        fun _ => ⟨one_pos, fun s hs => by linarith [hs.2]⟩⟩
  refine ⟨η, hη, fun D₁ D₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂ => ?_⟩
  obtain ⟨π, ψ, hlow, hhigh, h₁, h₂, hpiece, -⟩ :=
    hcarrier D₁ D₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂
      ⟨fun e => ⟨fun h => h.elim, fun h => h.elim⟩, fun _ _ h => h.elim, fun _ h => h.elim⟩
      ⟨fun e => ⟨fun h => h.elim, fun h => h.elim⟩, fun _ _ h => h.elim, fun _ h => h.elim⟩
  exact ⟨π, ψ, hlow, hhigh, h₁, h₂, hpiece⟩

end FloerLinks.SmallMove
