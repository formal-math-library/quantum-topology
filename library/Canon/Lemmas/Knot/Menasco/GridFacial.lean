/-
Every vertex of a plane of squares over a prime alternating diagram is facial.
-/
import Canon.Lemmas.Knot.Menasco.Grid

/-!
# Planes over prime alternating diagrams that are not necklaces of bigons

At a vertex of a plane the four edges and the four corners give a closed curve through four regions,
with the squares at opposite corners on one side.  Let the curve have no turn at one of its white
regions, that is, let this region have further neighbours on both sides.  Then these have the
opposite white region as a neighbour, so the region is bordered along the plane by single
crossings, and the diagram is a necklace.  If the curve turns at each of its regions, the turns
are at one crossing, or else two neighbouring vertices are facial in different ways, which again
gives a necklace.

## Main results

* `Knot.Menasco.Grid.forall_isNE_or_forall_isNW`: unless the regions of one colour are all
  bigons, the vertices of a plane are all facial, and all in the same way.
-/

namespace Knot.Menasco.Grid

variable {H V K : Type*} {S : ArcData H V K} (G : Grid S)

theorem side_neg_one_zero : S.side (G.sq (-1) 0) = !S.side (G.sq 0 0) := by
  have h := G.side_right (-1) 0
  simp only [neg_add_cancel] at h
  simp [h]

theorem side_zero_neg_one : S.side (G.sq 0 (-1)) = !S.side (G.sq 0 0) := by
  have h := G.side_up 0 (-1)
  simp only [neg_add_cancel] at h
  simp [h]

theorem side_neg_one_neg_one : S.side (G.sq (-1) (-1)) = S.side (G.sq 0 0) := by
  have h := G.side_right (-1) (-1)
  simp only [neg_add_cancel, side_zero_neg_one] at h
  rw [← Bool.not_inj_iff]
  exact h.symm

theorem bl_zero (j : ℤ) : S.bl (G.sq 0 j) = S.bl (S.nw (G.sq (-1) j)) := by
  simpa using G.bl_right (-1) j

theorem bl_one (j : ℤ) : S.bl (G.sq 1 j) = S.bl (S.nw (G.sq 0 j)) := by
  simpa using G.bl_right 0 j

theorem wh_zero (i : ℤ) : S.wh (G.sq i 0) = S.wh (S.nb (G.sq i (-1))) := by
  simpa using G.wh_up i (-1)

theorem wh_one (i : ℤ) : S.wh (G.sq i 1) = S.wh (S.nb (G.sq i 0)) := by
  simpa using G.wh_up i 0

/-- The white region on the right of the vertex has, further on, other neighbours on both
sides. -/
def IsProper : Prop :=
  S.bl (G.sq 1 0) ≠ S.bl (G.sq 0 (-1)) ∧ S.bl (G.sq 1 (-1)) ≠ S.bl (G.sq 0 0)

/-- The sides of the closed curve at the vertex, with the four corners there. -/
structure IsOriginSide (s : K → Bool) : Prop where
  isSide : IsSideFunction S.toSquareData S.mate (S.wh (G.sq 0 0)) (S.wh (G.sq (-1) 0))
    (S.bl (G.sq 0 0)) (S.bl (G.sq 0 (-1))) s
  nw : s (G.sq (-1) 0) = !s (G.sq 0 0)
  se : s (G.sq 0 (-1)) = !s (G.sq 0 0)
  sw : s (G.sq (-1) (-1)) = s (G.sq 0 0)

variable [Finite K]

/-- The closed curve at the vertex has two sides, and opposite squares lie on one side. -/
theorem exists_isOriginSide : ∃ s, G.IsOriginSide s := by
  have h12 : S.bl (G.sq 0 0) = S.bl (S.nw (G.sq (-1) 0)) := G.bl_zero 0
  have h14 : S.wh (G.sq 0 0) = S.wh (S.nb (G.sq 0 (-1))) := G.wh_zero 0
  have h23 : S.wh (S.nw (G.sq (-1) 0)) = S.wh (S.nb (S.nw (G.sq (-1) (-1)))) := by
    rw [S.nb_nw, S.wh_nw, S.wh_nw, ← G.wh_zero]
  have h34 : S.bl (S.nb (S.nw (G.sq (-1) (-1)))) = S.bl (S.nb (G.sq 0 (-1))) := by
    rw [S.bl_nb, S.bl_nb, ← G.bl_zero]
  have ha : S.wh (G.sq 0 0) ≠ S.wh (S.nw (G.sq (-1) 0)) := by
    rw [S.wh_nw]; simpa using G.wh_ne (-1) 0
  have hb : S.bl (G.sq 0 0) ≠ S.bl (S.nb (S.nw (G.sq (-1) (-1)))) := by
    rw [S.bl_nb, ← G.bl_zero]; simpa using G.bl_ne 0 (-1)
  obtain ⟨s, hs⟩ := S.exists_side _ _ _ _ h14 h23 h12 h34 ha hb
  have e1 : s (S.nw (G.sq (-1) 0)) = !s (G.sq 0 0) :=
    ArcData.side_eq_not_of_bl hs (by rw [S.side_nw, side_neg_one_zero, Bool.not_not]) h12.symm
      (.inl rfl) rfl rfl
  have e2 : s (S.nb (G.sq 0 (-1))) = !s (G.sq 0 0) :=
    ArcData.side_eq_not_of_wh hs (by rw [S.side_nb, side_zero_neg_one, Bool.not_not]) h14.symm
      (.inl rfl) rfl h34.symm
  have e3 : s (S.nb (S.nw (G.sq (-1) (-1)))) = !s (S.nb (G.sq 0 (-1))) :=
    ArcData.side_eq_not_of_bl hs (by rw [S.side_nb, S.side_nb, S.side_nw, side_zero_neg_one,
      side_neg_one_neg_one]) h34 (.inr h34.symm) h14.symm h23.symm
  rw [hs.apply_nw] at e1
  rw [hs.apply_nb, hs.apply_nw, hs.apply_nb] at e3
  rw [hs.apply_nb] at e2
  refine ⟨s, ⟨?_, e1, e2, by rw [e3, e2, Bool.not_not]⟩⟩
  rw [S.wh_nw, S.bl_nb, ← G.bl_zero] at hs
  exact hs

/-- Where a white region has other neighbours on both sides, the next region along the plane is
the opposite one. -/
theorem IsProper.wh_eq (h : G.IsProper) : S.wh (G.sq 1 0) = S.wh (G.sq (-1) 0) := by
  obtain ⟨hk, hl⟩ := h
  obtain ⟨s, hs, -, hse, -⟩ := G.exists_isOriginSide
  by_contra hR
  have hP : S.wh (G.sq 1 0) ≠ S.wh (G.sq 0 0) := by simpa using G.wh_ne 0 0
  have e : s (S.nb (G.sq 1 (-1))) = s (G.sq 1 0) :=
    ArcData.side_eq_of_wh hs (G.wh_zero 1).symm hP hR
  have ek : s (S.nw (G.sq 0 0)) = s (G.sq 1 0) :=
    ArcData.side_eq_of_bl hs (G.bl_one 0).symm (by rw [G.bl_one 0]; exact S.bl_nw_ne _) hk
  have el : s (S.nw (G.sq 0 (-1))) = s (S.nb (G.sq 1 (-1))) :=
    ArcData.side_eq_of_bl hs (by rw [S.bl_nb, G.bl_one]) (by rw [S.bl_nb]; exact hl)
      (by rw [S.bl_nb, G.bl_one]; exact S.bl_nw_ne _)
  rw [hs.apply_nw] at ek el
  rw [e, ← ek, hse] at el
  exact Bool.not_ne_self _ el

/-- Then the two black regions at the vertex have no further common neighbour. -/
theorem IsProper.wh_mem (h : G.IsProper) {e e' : K} (hb : S.bl e = S.bl (G.sq 0 0))
    (hb' : S.bl e' = S.bl (G.sq 0 (-1))) (hw : S.wh e' = S.wh e) :
    S.wh e = S.wh (G.sq 0 0) ∨ S.wh e = S.wh (G.sq (-1) 0) := by
  obtain ⟨hk, hl⟩ := id h
  obtain ⟨s, hs, hnw, -, hsw⟩ := (G.shift 1 0).exists_isOriginSide
  simp only [shift_sq, zero_add, add_zero, neg_add_cancel] at hs hnw hsw
  by_contra hne
  rw [not_or] at hne
  have ee : s e' = s e :=
    ArcData.side_eq_of_wh hs hw (by rw [h.wh_eq]; exact hne.2) hne.1
  have e1 : s (G.sq 0 0) = s e :=
    ArcData.side_eq_of_bl hs hb.symm
      (by rw [hb, G.bl_one]; exact (S.bl_nw_ne _).symm) (by rw [hb]; exact hl.symm)
  have e2 : s (G.sq 0 (-1)) = s e' :=
    ArcData.side_eq_of_bl hs hb'.symm (by rw [hb']; exact hk.symm)
      (by rw [hb', G.bl_one]; exact (S.bl_nw_ne _).symm)
  rw [← hsw, e2, ee, ← e1] at hnw
  exact Bool.not_ne_self _ hnw.symm

/-- Where the region above turns no corner, the region on the left does, and the vertex above is
facial. -/
theorem IsProper.isNW_of_ne (h : G.IsProper) (hx : S.wh (G.sq 0 1) ≠ S.wh (G.sq (-1) 0)) :
    G.IsNW 0 1 := by
  obtain ⟨hk, hl⟩ := id h
  obtain ⟨s, hs, hnw, hse, -⟩ := G.exists_isOriginSide
  obtain ⟨s', hs', hnw', -, hsw'⟩ := (G.shift 1 0).exists_isOriginSide
  simp only [shift_sq, zero_add, add_zero, neg_add_cancel] at hs' hnw' hsw'
  have hxP : S.wh (G.sq 0 1) ≠ S.wh (G.sq 0 0) := by rw [G.wh_one]; exact S.wh_nb_ne _
  have hcb : S.bl (G.sq 0 1) ≠ S.bl (G.sq 0 0) := by simpa using G.bl_ne 0 0
  have hd : S.bl (S.nw (G.sq (-1) 1)) = S.bl (G.sq 0 1) := (G.bl_zero 1).symm
  have hcb' : S.bl (G.sq 0 1) ≠ S.bl (G.sq 0 (-1)) := fun e =>
    (h.wh_mem G (S.bl_nb _) e (G.wh_one 0)).elim (by rw [← G.wh_one]; exact hxP)
      (by rw [← G.wh_one]; exact hx)
  have hsx : s (G.sq 0 1) = s (G.sq 0 0) :=
    (ArcData.side_eq_of_wh hs (k := S.nb (G.sq 0 0)) (G.wh_one 0) (by rw [← G.wh_one]; exact hxP)
      (by rw [← G.wh_one]; exact hx)).trans (hs.apply_nb _)
  have hsd : s (S.nw (G.sq (-1) 1)) = s (G.sq 0 0) :=
    (ArcData.side_eq_of_bl hs hd hcb hcb').trans hsx
  have hy : S.wh (G.sq (-1) 1) = S.wh (G.sq 0 0) := by
    by_contra hy
    have hyQ : S.wh (G.sq (-1) 1) ≠ S.wh (G.sq (-1) 0) := by rw [G.wh_one]; exact S.wh_nb_ne _
    have e : s (S.nb (G.sq (-1) 0)) = s (G.sq (-1) 1) :=
      ArcData.side_eq_of_wh hs (G.wh_one _).symm hy hyQ
    rw [hs.apply_nb, hnw, ← hs.apply_nw (G.sq (-1) 1), hsd] at e
    exact Bool.not_ne_self _ e
  have hck : S.bl (G.sq 0 1) = S.bl (G.sq 1 0) := by
    by_contra hck
    have hcl : S.bl (G.sq 0 1) ≠ S.bl (G.sq 1 (-1)) := by
      intro e
      have e1 : s (S.nw (G.sq 0 (-1))) = s (G.sq 0 1) :=
        ArcData.side_eq_of_bl hs (by rw [e, G.bl_one]) hcb hcb'
      rw [hs.apply_nw, hse, hsx] at e1
      exact Bool.not_ne_self _ e1
    have hxs' : s' (G.sq 0 1) = s' (G.sq 0 0) :=
      (ArcData.side_eq_of_wh hs' (k := S.nb (G.sq 0 0)) (G.wh_one 0)
        (by rw [← G.wh_one, h.wh_eq]; exact hx) (by rw [← G.wh_one]; exact hxP)).trans
        (hs'.apply_nb _)
    have hsd' : s' (S.nw (G.sq (-1) 1)) = s' (G.sq 0 0) :=
      (ArcData.side_eq_of_bl hs' hd hck hcl).trans hxs'
    -- on the white region on the right, only one crossing lies on both sides
    have key : ∀ e, S.wh e = S.wh (G.sq 0 0) → s e = s (G.sq 0 0) → s' e = s' (G.sq 0 0) →
        e = G.sq 0 0 ∨ e = S.nw (G.sq 0 0) := by
      intro e he
      refine S.transpose.forall_of_bl (k₀ := G.sq 0 0) (p := fun e => s e = s (G.sq 0 0) →
        s' e = s' (G.sq 0 0) → e = G.sq 0 0 ∨ e = S.nw (G.sq 0 0)) (fun _ _ => .inl rfl)
        (fun e (he : S.wh e = S.wh (G.sq 0 0)) ih => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩) he
      · change s (S.nw e) = _ at h1
        change s' (S.nw e) = _ at h2
        rw [hs.apply_nw] at h1
        rw [hs'.apply_nw] at h2
        rcases ih h1 h2 with rfl | rfl
        · exact .inr rfl
        · exact .inl (S.nw_nw _)
      · change s (S.mate e) = _ at h1
        change s' (S.mate e) = _ at h2
        show S.mate e = _ ∨ S.mate e = _
        have hme : S.wh (S.mate e) = S.wh (G.sq 0 0) := (S.wh_mate e).trans he
        by_cases hb1 : S.bl e = S.bl (G.sq 0 0)
        · rcases Bool.eq_or_eq_not (S.side e) (S.side (G.sq 0 0)) with hsd | hsd
          · rw [S.ext e _ hsd he hb1, ArcData.side_mate_eq_not hs (.inl rfl) (.inl rfl)] at h1
            exact (Bool.not_ne_self _ h1).elim
          · exact .inl (S.ext _ _ (by rw [S.side_mate, hsd, Bool.not_not]) hme
              ((S.bl_mate e).trans hb1))
        by_cases hb2 : S.bl e = S.bl (G.sq 0 (-1))
        · have e1 : s' (G.sq 0 (-1)) = s' (S.mate e) :=
            ArcData.side_eq_of_bl hs' (by rw [S.bl_mate, hb2])
              (by rw [S.bl_mate, hb2]; exact hk.symm)
              (by rw [S.bl_mate, hb2, G.bl_one]; exact (S.bl_nw_ne _).symm)
          rw [h2, hsw'] at e1
          rw [e1] at hnw'
          exact (Bool.not_ne_self _ hnw'.symm).elim
        by_cases hb3 : S.bl e = S.bl (G.sq 1 0)
        · rcases Bool.eq_or_eq_not (S.side e) (!S.side (G.sq 0 0)) with hsd | hsd
          · rw [S.ext e (S.nw (G.sq 0 0)) (by rw [hsd, S.side_nw]) (by rw [he, S.wh_nw])
              (by rw [hb3, G.bl_one]), ArcData.side_mate_eq_not hs' (.inr (S.wh_nw _))
              (.inl (G.bl_one 0).symm), hs'.apply_nw] at h2
            exact (Bool.not_ne_self _ h2).elim
          · exact .inr (S.ext _ _ (by rw [S.side_mate, S.side_nw, hsd, Bool.not_not])
              (by rw [hme, S.wh_nw]) (by rw [S.bl_mate, hb3, G.bl_one]))
        by_cases hb4 : S.bl e = S.bl (G.sq 1 (-1))
        · have e1 : s (S.nw (G.sq 0 (-1))) = s (S.mate e) :=
            ArcData.side_eq_of_bl hs (by rw [S.bl_mate, hb4, G.bl_one])
              (by rwa [S.bl_mate]) (by rwa [S.bl_mate])
          rw [hs.apply_nw, hse, h1] at e1
          exact (Bool.not_ne_self _ e1).elim
        exfalso
        rw [(hs.apply_mate e).2 fun he => he.2.elim hb1 hb2] at h1
        rw [(hs'.apply_mate e).2 fun he => he.2.elim hb3 hb4] at h2
        rcases ih h1 h2 with rfl | rfl
        · exact hb1 rfl
        · exact hb3 (G.bl_one 0).symm
    rcases key _ (by rw [S.wh_nw, hy]) hsd hsd' with e | e
    · exact hcb (hd.symm.trans (congrArg S.bl e))
    · exact hck (hd.symm.trans ((congrArg S.bl e).trans (G.bl_one 0).symm))
  have : S.nw (G.sq (-1) 1) = S.nw (G.sq 0 0) := by
    refine S.ext _ _ ?_ (by rw [S.wh_nw, S.wh_nw, hy]) (by rw [hd, hck, G.bl_one])
    have h1 := G.side_up (-1) 0
    simp only [zero_add, side_neg_one_zero] at h1
    rw [S.side_nw, S.side_nw, h1, Bool.not_not]
  simpa [IsNW, S.nw_nw] using congrArg S.nw this

omit [Finite K] in
theorem IsProper.mirror_shift (h : G.IsProper) : (G.shift 1 0).mirror.IsProper := by
  obtain ⟨hk, hl⟩ := h
  simp only [IsProper, mirror_sq, shift_sq]
  norm_num
  rw [← G.bl_zero, ← G.bl_zero, ← G.bl_one, ← G.bl_one]
  exact ⟨hl.symm, hk.symm⟩

/-- The opposite white region has other neighbours on both sides as well. -/
theorem IsProper.mirror (h : G.IsProper) : G.mirror.IsProper := by
  obtain ⟨hk, hl⟩ := id h
  obtain ⟨s, hs, hnw, hse, hsw⟩ := G.exists_isOriginSide
  have hm : S.bl (G.sq (-1) 0) ≠ S.bl (G.sq 0 (-1)) := by
    intro e
    have e1 : s (S.nb (G.sq 1 (-1))) = !s (S.nw (G.sq (-1) 0)) :=
      ArcData.side_of_turn_wh hs (.inr (S.wh_nw _)) (.inl (G.bl_zero 0).symm)
        (by rw [S.nw_nw]; exact .inr e) (by rw [← G.wh_zero, S.wh_nw, h.wh_eq])
        (by rw [S.bl_nb]; exact hl) (by rw [S.bl_nb, G.bl_one]; exact S.bl_nw_ne _)
    have e2 : s (S.nw (G.sq 0 (-1))) = s (S.nb (G.sq 1 (-1))) :=
      ArcData.side_eq_of_bl hs (by rw [S.bl_nb, G.bl_one]) (by rw [S.bl_nb]; exact hl)
        (by rw [S.bl_nb, G.bl_one]; exact S.bl_nw_ne _)
    rw [hs.apply_nw, e1, hs.apply_nw, hnw, hse, Bool.not_not] at e2
    exact Bool.not_ne_self _ e2
  have hq : S.bl (G.sq (-1) (-1)) ≠ S.bl (G.sq 0 0) := by
    intro e
    have hn : S.nw (S.nb (S.nw (G.sq (-1) (-1)))) = S.nb (G.sq (-1) (-1)) := by
      rw [S.nb_nw, S.nw_nw]
    have e1 : s (G.sq 1 0) = !s (S.nb (S.nw (G.sq (-1) (-1)))) :=
      ArcData.side_of_turn_wh hs (.inr (by rw [S.nb_nw, S.wh_nw, ← G.wh_zero]))
        (.inr (by rw [S.bl_nb, ← G.bl_zero])) (by rw [hn, S.bl_nb]; exact .inl e)
        (by rw [S.nb_nw, S.wh_nw, ← G.wh_zero, h.wh_eq])
        (by rw [G.bl_one]; exact S.bl_nw_ne _) hk
    have e2 : s (S.nw (G.sq 0 0)) = s (G.sq 1 0) :=
      ArcData.side_eq_of_bl hs (G.bl_one 0).symm (by rw [G.bl_one]; exact S.bl_nw_ne _) hk
    rw [hs.apply_nw, e1, hs.apply_nb, hs.apply_nw, hsw] at e2
    exact Bool.not_ne_self _ e2.symm
  have h1 := G.bl_right (-2) 0
  have h2 := G.bl_right (-2) (-1)
  norm_num at h1 h2
  simp only [IsProper, mirror_sq]
  norm_num
  rw [← h1, ← h2, ← G.bl_zero, ← G.bl_zero]
  exact ⟨hm, hq⟩

theorem IsProper.shift (h : G.IsProper) : (G.shift 1 0).IsProper := by
  simpa using h.mirror_shift.mirror

/-- Such a region makes the regions of one colour bigons, or else the regions above are
single crossings. -/
theorem IsProper.wh_above (h : G.IsProper) (hN : ¬S.IsNecklace) :
    S.wh (G.sq 0 1) = S.wh (G.sq (-1) 0) := by
  by_contra hx
  refine hN (G.necklace_of_switch (h.isNW_of_ne G hx) (.inr (.inr (.inl ?_))))
  have hx' : S.wh ((G.shift 1 0).mirror.sq 0 1) ≠ S.wh ((G.shift 1 0).mirror.sq (-1) 0) := by
    simp only [mirror_sq, shift_sq, S.wh_nw]
    norm_num
    rw [h.wh_eq]
    exact hx
  have := (h.mirror_shift).isNW_of_ne _ hx'
  rw [isNW_mirror, isNE_shift] at this
  simpa using this

/-- A white region with other neighbours on both sides makes the diagram a necklace. -/
theorem IsProper.isNecklace (h : G.IsProper) : S.IsNecklace := by
  by_contra hN
  refine hN (.inl (S.blackBigons_of_chain (A := G.sq 0 0) ?_))
  have step : ∀ G : Grid S, G.IsProper → G.sq 1 0 = S.mate (S.nb (S.nw (G.sq 0 0))) ∧
      S.nb (G.sq 1 0) = S.mate (S.nw (G.sq 0 0)) := by
    intro G h
    have hsd := G.side_right 0 0
    simp only [zero_add] at hsd
    refine ⟨S.ext _ _ ?_ ?_ ?_, S.ext _ _ ?_ ?_ ?_⟩
    · simp [hsd, S.side_mate, S.side_nb, S.side_nw]
    · rw [S.wh_mate, S.nb_nw, S.wh_nw, ← G.wh_one, h.wh_above G hN, h.wh_eq]
    · rw [S.bl_mate, S.bl_nb, G.bl_one]
    · simp [hsd, S.side_mate, S.side_nb, S.side_nw]
    · have := h.shift.wh_above _ hN
      simp only [shift_sq, zero_add, neg_add_cancel, add_zero] at this
      rw [← G.wh_one, this, S.wh_mate, S.wh_nw]
    · rw [S.bl_nb, G.bl_one, S.bl_mate]
  have hchain : ∀ n : ℕ, (G.shift n 0).IsProper := by
    intro n
    induction n with
    | zero => simpa [IsProper] using h
    | succ n ih =>
      have := ih.shift
      simpa [IsProper, add_assoc, add_comm, add_left_comm] using this
  have hA : ∀ n : ℕ, G.sq n 0 = (fun c => S.mate (S.nb (S.nw c)))^[n] (G.sq 0 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      have := (step _ (hchain n)).1
      simpa [add_comm] using this
  intro n
  rw [← hA, ← hA]
  simpa [add_comm] using (step _ (hchain n)).2

/-- The lemma for the case of a turn above on the right. -/
theorem facial_of_wh_eq (hN : ¬S.IsNecklace) (hx : S.wh (G.sq 0 1) = S.wh (G.sq (-1) 0)) :
    G.IsNE 0 0 ∨ G.IsNW 0 0 := by
  have hP : ¬G.IsProper := fun h => hN h.isNecklace
  have hQ : ¬G.mirror.IsProper := fun h => hN h.isNecklace
  have h1 := G.bl_right (-2) 0
  have h2 := G.bl_right (-2) (-1)
  norm_num at h1 h2
  simp only [IsProper, mirror_sq] at hQ
  norm_num [-not_and] at hQ
  rw [← h1, ← h2, ← G.bl_zero, ← G.bl_zero] at hQ
  rw [IsProper, not_and_or, not_not, not_not] at hP
  rw [not_and_or, not_not, not_not] at hQ
  by_cases hk : S.bl (G.sq 1 0) = S.bl (G.sq 0 (-1))
  · left
    have : S.nb (S.nw (G.sq 0 0)) = S.nb (S.nw (G.sq (-1) (-1))) :=
      S.ext _ _ (by simp [S.side_nb, S.side_nw, side_neg_one_neg_one])
        (by rw [S.nb_nw, S.wh_nw, ← G.wh_one, hx, S.nb_nw, S.wh_nw, ← G.wh_zero])
        (by rw [S.bl_nb, S.bl_nb, ← G.bl_one, hk, ← G.bl_zero])
    have := congrArg (fun c => S.nw (S.nb c)) this
    simpa [IsNE, S.nb_nb, S.nw_nw] using this.symm
  by_cases hq : S.bl (G.sq (-1) (-1)) = S.bl (G.sq 0 0)
  · left
    have : S.nb (G.sq (-1) (-1)) = S.nb (G.sq 0 0) :=
      S.ext _ _ (by simp [S.side_nb, side_neg_one_neg_one])
        (by rw [← G.wh_zero, ← G.wh_one, hx]) (by rw [S.bl_nb, S.bl_nb, hq])
    simpa [IsNE, S.nb_nb] using congrArg S.nb this
  have hl := hP.resolve_left hk
  have hm := hQ.resolve_right hq
  by_cases hy : S.wh (G.sq (-1) 1) = S.wh (G.sq 0 0)
  · right
    have : S.nb (G.sq (-1) 0) = S.nb (G.sq 0 (-1)) :=
      S.ext _ _ (by simp [S.side_nb, side_neg_one_zero, side_zero_neg_one])
        (by rw [← G.wh_one, hy, ← G.wh_zero]) (by rw [S.bl_nb, S.bl_nb, hm])
    simpa [IsNW, S.nb_nb] using congrArg S.nb this
  exfalso
  refine hN ?_
  obtain ⟨s, hs, hnw, hse, hsw⟩ := G.exists_isOriginSide
  have hb2 : S.bl (G.sq 1 0) ≠ S.bl (G.sq 0 0) := by rw [G.bl_one]; exact S.bl_nw_ne _
  have hsk : s (G.sq 1 0) = s (G.sq 0 0) :=
    (ArcData.side_eq_of_bl hs (G.bl_one 0).symm hb2 hk).symm.trans (hs.apply_nw _)
  have turn : ∀ c, S.bl c = S.bl (G.sq 0 0) → S.wh c ≠ S.wh (G.sq 0 0) →
      S.wh c ≠ S.wh (G.sq (-1) 0) → s c = !s (G.sq 0 0) := fun c hc =>
    ArcData.side_of_turn_bl hs (.inl rfl) (.inl rfl) (.inr (by rw [← G.wh_one, hx])) hc
  have hRP : S.wh (G.sq 1 0) ≠ S.wh (G.sq 0 0) := by simpa using G.wh_ne 0 0
  have hR : S.wh (G.sq 1 0) = S.wh (G.sq (-1) 0) := by
    by_contra hR
    have e1 := turn (S.nb (G.sq 1 (-1))) (by rw [S.bl_nb, hl]) (by rwa [← G.wh_zero])
      (by rwa [← G.wh_zero])
    have e2 : s (S.nb (G.sq 1 (-1))) = s (G.sq 1 0) :=
      ArcData.side_eq_of_wh hs (G.wh_zero 1).symm hRP hR
    rw [e1, hsk] at e2
    exact Bool.not_ne_self _ e2
  have hpW : G.IsNW 1 0 := by
    have hsd := G.side_right 0 (-1)
    simp only [zero_add, side_zero_neg_one, Bool.not_not] at hsd
    have : S.nb (G.sq 0 0) = S.nb (G.sq 1 (-1)) := S.ext _ _ (by simp [S.side_nb, hsd])
      (by rw [← G.wh_one, hx, ← G.wh_zero, hR]) (by rw [S.bl_nb, S.bl_nb, hl])
    simpa [IsNW, S.nb_nb] using congrArg S.nb this
  have hc : S.bl (G.sq 0 1) = S.bl (G.sq 0 (-1)) := by
    by_contra hc
    have hcb : S.bl (G.sq 0 1) ≠ S.bl (G.sq 0 0) := by simpa using G.bl_ne 0 0
    have e1 : s (G.sq 0 1) = !s (S.nw (G.sq (-1) 0)) :=
      ArcData.side_of_turn_wh hs (.inr (S.wh_nw _)) (.inl (G.bl_zero 0).symm)
        (by rw [S.nw_nw]; exact .inr hm) (by rw [hx, S.wh_nw]) hcb hc
    have e2 : s (S.nb (G.sq (-1) 0)) = s (G.sq (-1) 1) :=
      ArcData.side_eq_of_wh hs (G.wh_one _).symm hy (by rw [G.wh_one]; exact S.wh_nb_ne _)
    have e3 : s (S.nw (G.sq (-1) 1)) = s (G.sq 0 1) :=
      ArcData.side_eq_of_bl hs (G.bl_zero 1).symm hcb hc
    rw [hs.apply_nw, e1, hs.apply_nw, ← e2, hs.apply_nb, hnw, Bool.not_not] at e3
    exact Bool.not_ne_self _ e3
  have huE : G.sq (-1) 0 = G.sq 0 1 := by
    have hsd := G.side_up 0 0
    simp only [zero_add] at hsd
    exact S.ext _ _ (by rw [side_neg_one_zero, hsd]) hx.symm (hm.trans hc.symm)
  refine G.necklace_of_switch hpW (.inl ?_)
  have hU : S.bl (G.sq 1 1) = S.bl (G.sq 0 0) := by rw [G.bl_one, ← huE, ← G.bl_zero]
  have hR' : S.wh (G.sq 1 1) = S.wh (G.sq 0 0) := by
    by_contra hR'
    have hQ' : S.wh (G.sq 1 1) ≠ S.wh (G.sq (-1) 0) := by
      rw [← hx]; simpa using G.wh_ne 0 1
    have e1 : s (S.nb (G.sq 1 0)) = s (G.sq 1 1) :=
      ArcData.side_eq_of_wh hs (G.wh_one _).symm hR' hQ'
    rw [turn _ hU hR' hQ', hs.apply_nb, hsk] at e1
    exact Bool.not_ne_self _ e1.symm
  have h11 : G.sq 1 1 = G.sq 0 0 := by
    refine S.ext _ _ ?_ hR' hU
    have h1 := G.side_right 0 1
    have h2 := G.side_up 0 0
    simp only [zero_add] at h1 h2
    rw [h1, h2, Bool.not_not]
  simpa [IsNE] using h11.symm

/-- Every vertex is facial, unless the regions of one colour are all bigons. -/
theorem facial (hN : ¬S.IsNecklace) : G.IsNE 0 0 ∨ G.IsNW 0 0 := by
  have hT : ¬G.transpose.IsProper := fun h => hN (h.isNecklace.of_transpose)
  have hT' : S.wh (G.sq 0 1) = S.wh (G.sq (-1) 0) ∨ S.wh (G.sq (-1) 1) = S.wh (G.sq 0 0) := by
    rw [IsProper, not_and_or, not_not, not_not] at hT
    exact hT
  rcases hT' with h | h
  · exact G.facial_of_wh_eq hN h
  · rcases G.mirror.facial_of_wh_eq hN (by simpa [S.wh_nw] using h) with e | e
    · exact .inr (by simpa [isNE_mirror] using e)
    · exact .inl (by simpa [isNW_mirror] using e)

/-- **Planes over a prime alternating diagram.**  Unless the regions of one colour are all
bigons, the vertices of a plane are all facial, and all in the same way. -/
theorem forall_isNE_or_forall_isNW (hN : ¬S.IsNecklace) :
    (∀ i j, G.IsNE i j) ∨ ∀ i j, G.IsNW i j := by
  have hf : ∀ i j, G.IsNE i j ∨ G.IsNW i j := fun i j => by
    simpa [isNE_shift, isNW_shift] using (G.shift i j).facial hN
  have hex : ∀ i j, G.IsNE i j → ¬G.IsNW i j := fun i j h h' => by
    rcases hf i (j + 1) with e | e
    · exact hN (G.necklace_of_switch h' (.inl e))
    · exact hN (G.necklace_of_switch e (.inr (.inl (by simpa using h))))
  have hstep : ∀ i j, (G.IsNE i j ↔ G.IsNE (i + 1) j) ∧ (G.IsNE i j ↔ G.IsNE i (j + 1)) := by
    intro i j
    refine ⟨⟨fun h => (hf _ _).resolve_right fun e => ?_, fun h => (hf _ _).resolve_right
      fun e => ?_⟩, ⟨fun h => (hf _ _).resolve_right fun e => ?_, fun h => (hf _ _).resolve_right
      fun e => ?_⟩⟩
    · exact hN (G.necklace_of_switch e (.inr (.inr (.inr (by simpa using h)))))
    · exact hN (G.necklace_of_switch e (.inr (.inr (.inl h))))
    · exact hN (G.necklace_of_switch e (.inr (.inl (by simpa using h))))
    · exact hN (G.necklace_of_switch e (.inl h))
  have hrow : ∀ i, G.IsNE i 0 ↔ G.IsNE 0 0 := fun i => by
    induction i with
    | zero => rfl
    | succ k ih => rw [← (hstep _ _).1, ih]
    | pred k ih => rw [(hstep _ _).1, sub_add_cancel, ih]
  have hall : ∀ i j, G.IsNE i j ↔ G.IsNE 0 0 := fun i j => by
    induction j with
    | zero => exact hrow i
    | succ k ih => rw [← (hstep _ _).2, ih]
    | pred k ih => rw [(hstep _ _).2, sub_add_cancel, ih]
  rcases hf 0 0 with h | h
  · exact .inl fun i j => (hall i j).2 h
  · exact .inr fun i j => (hf i j).resolve_left fun e => hex 0 0 ((hall i j).1 e) h

end Knot.Menasco.Grid
