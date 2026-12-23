import Canon.Lemmas.Diagram.Vogel.Potential
import Canon.Published2.SeifertCircle

/-!
# Incoherent Seifert circles

Two Seifert circles of an oriented link diagram are incoherent when the annulus between them lies
on the same side of both.  The official `Published2.SeifertCircle.IsIncoherent` looks for the
annulus by a walk from one circle to the other that crosses neither.  `Diagram.PD.IsIncoherentPair`
compares the sides on which the circles see each other, by means of face potentials.  The two
conditions agree for every diagram.

## Main results

* `Published2.Links.Diagram.isIncoherent_iff`: the two conditions agree.
-/

open _root_.Diagram _root_.Diagram.PD

namespace Published2.Links.Diagram

variable {D : PD} {o : D.Orientation}

/-- The opposite dart is found by two quarter turns. -/
theorem rot_rot (d : D.Dart) : D.rot (D.rot d) = D.opp d :=
  Prod.ext rfl (by show d.2 + 1 + 1 = d.2 + 2; rw [add_assoc]; rfl)

/-- The opposite of the opposite dart is the dart itself. -/
theorem opp_opp (d : D.Dart) : D.opp (D.opp d) = d :=
  Prod.ext rfl (by show d.2 + 2 + 2 = d.2; rw [add_assoc]; exact add_zero _)

/-- Where the oriented smoothing joins a dart to the next one, both are on one Seifert circle. -/
theorem dartCircle_rot {d : D.Dart} (h : o.out (D.rot d) = !o.out d) :
    D.dartCircle (D.seifertResolution o) (D.rot d) = D.dartCircle (D.seifertResolution o) d := by
  rw [← D.dartCircle_smooth (D.seifertResolution o) d, D.smooth_seifert_eq, if_pos h]

/-- At every crossing two neighbouring darts `u` and `D.rot u` leave, and the two Seifert circles
at the crossing are those of `u` and of `D.rot u`. -/
theorem exists_leaving (o : D.Orientation) (d : D.Dart) : ∃ u, o.out u = true ∧
    o.out (D.rot u) = true ∧
      (D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) u ∧
        D.dartCircle (D.seifertResolution o) (D.opp d) =
          D.dartCircle (D.seifertResolution o) (D.rot u) ∨
      D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) (D.rot u) ∧
        D.dartCircle (D.seifertResolution o) (D.opp d) =
          D.dartCircle (D.seifertResolution o) u) := by
  have key : ∀ d, o.out d = true → ∃ u, o.out u = true ∧ o.out (D.rot u) = true ∧
      (D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) u ∧
        D.dartCircle (D.seifertResolution o) (D.opp d) =
          D.dartCircle (D.seifertResolution o) (D.rot u) ∨
      D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) (D.rot u) ∧
        D.dartCircle (D.seifertResolution o) (D.opp d) =
          D.dartCircle (D.seifertResolution o) u) := by
    intro d hd
    cases h : o.out (D.rot d)
    · have h3 : D.rot (D.rot (D.opp d)) = d := by rw [rot_rot, opp_opp]
      have h1 : o.out (D.rot (D.opp d)) = true := by
        rw [← rot_rot, rot_rot (D.rot d), o.out_opp, h, Bool.not_false]
      refine ⟨D.rot (D.opp d), h1, h3.symm ▸ hd, .inr ⟨by rw [h3], (dartCircle_rot ?_).symm⟩⟩
      rw [h1, o.out_opp, hd]
      rfl
    · refine ⟨d, hd, h, .inl ⟨rfl, ?_⟩⟩
      rw [← rot_rot]
      refine dartCircle_rot ?_
      rw [rot_rot, o.out_opp, hd, h]
  cases hd : o.out d
  · obtain ⟨u, h1, h2, h⟩ := key (D.opp d) (by rw [o.out_opp, hd]; rfl)
    rw [opp_opp] at h
    exact ⟨u, h1, h2, h.symm.imp And.symm And.symm⟩
  · exact key d hd

/-- Two neighbouring darts that both leave lie on different Seifert circles, which are not
incoherent. -/
theorem ne_of_leaving {u : D.Dart} (h : o.out u = true) (h' : o.out (D.rot u) = true) :
    D.dartCircle (D.seifertResolution o) u ≠ D.dartCircle (D.seifertResolution o) (D.rot u) ∧
      ¬D.IsIncoherentPair o (D.dartCircle (D.seifertResolution o) u)
        (D.dartCircle (D.seifertResolution o) (D.rot u)) := by
  obtain ⟨g, hg⟩ := exists_isSeifertPotential D o (D.dartCircle (D.seifertResolution o) u)
  have hu := hg.jump u
  have hr := hg.rot_eq u
  simp only [seifertFlow, h, if_true, Int.cast_one] at hu
  have hne : D.dartCircle (D.seifertResolution o) u ≠
      D.dartCircle (D.seifertResolution o) (D.rot u) := fun he => by
    have hs := hg.sideValue_eq he
    simp only [sideValue, h, h', if_true] at hs
    linarith
  refine ⟨hne, fun hi => ?_⟩
  obtain ⟨g', hg'⟩ := exists_isSeifertPotential D o
    (D.dartCircle (D.seifertResolution o) (D.rot u))
  have hs := ((D.isIncoherentPair_iff o hne rfl rfl hg hg').1 hi).2
  have hu' := hg'.jump u
  have hr' := hg'.rot_eq u
  simp only [seifertFlow, if_neg hne, Int.cast_zero] at hu'
  simp only [sideValue, h, h', if_true] at hs
  linarith

/-- Incoherent Seifert circles have no common crossing, and neither passes a crossing twice. -/
theorem dartCircle_opp_ne {k l : D.Circle (D.seifertResolution o)} (hkl : D.IsIncoherentPair o k l)
    {d : D.Dart} (hd : D.dartCircle (D.seifertResolution o) d = k) :
    D.dartCircle (D.seifertResolution o) (D.opp d) ≠ k ∧
      D.dartCircle (D.seifertResolution o) (D.opp d) ≠ l := by
  obtain ⟨u, h, h', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_leaving o d <;>
    obtain ⟨hne, hi⟩ := ne_of_leaving h h' <;> rw [hd] at h1 <;> rw [h2, h1]
  · exact ⟨hne.symm, fun hl => hi (by rwa [← h1, hl])⟩
  · exact ⟨hne, fun hl => hi (by rw [← h1, hl]; exact hkl.symm)⟩

/-- The jump of a function from the left to the right of the arc of a dart. -/
def turn (o : D.Orientation) (f : D.Dart → ℚ) (d : D.Dart) : ℚ :=
  if o.out d then f d - f (D.edge d) else f (D.edge d) - f d

/-- The jump is the same at both ends of an arc. -/
theorem turn_edge (f : D.Dart → ℚ) (d : D.Dart) : turn o f (D.edge d) = turn o f d := by
  simp only [turn, o.out_edge, D.edge_edge]
  cases o.out d <;> rfl

/-- The jump does not change where the oriented smoothing joins two neighbouring darts, if there is
no jump across the other strand. -/
theorem turn_rot {f : D.Dart → ℚ} (hf : ∀ d, f (D.rot (D.edge d)) = f d) {d : D.Dart}
    (hd : o.out (D.rot d) = !o.out d) (h : f (D.edge (D.opp d)) = f (D.opp d))
    (h' : f (D.edge (D.opp (D.rot d))) = f (D.opp (D.rot d))) :
    turn o f (D.rot d) = turn o f d := by
  have hrot : ∀ d, f (D.rot d) = f (D.edge d) := fun d => by rw [← hf (D.edge d), D.edge_edge]
  have h1 : f (D.opp (D.rot d)) = f (D.opp d) := by
    rw [← h, ← hrot, ← rot_rot, ← rot_rot]
  have h2 : f d = f (D.opp (D.rot d)) := by
    rw [← h', ← hrot]
    congr 1
    rw [← rot_rot, rot_rot d, rot_rot, opp_opp]
  have h3 : f (D.edge (D.rot d)) = f d := by rw [← hrot, rot_rot, h2, h1]
  have h4 := hrot d
  simp only [turn, hd, h3, h4]
  cases o.out d <;> rfl

/-- The jump is the same all along a Seifert circle if there are no jumps across the strands that
it meets at its crossings. -/
theorem turn_eq {k : D.Circle (D.seifertResolution o)} {f : D.Dart → ℚ}
    (hf : ∀ d, f (D.rot (D.edge d)) = f d)
    (h : ∀ d, D.dartCircle (D.seifertResolution o) d = k → f (D.edge (D.opp d)) = f (D.opp d))
    {a b : D.Dart} (ha : D.dartCircle (D.seifertResolution o) a = k)
    (hb : D.dartCircle (D.seifertResolution o) b = k) : turn o f a = turn o f b := by
  refine (circle_induction (ha.trans hb.symm)
    (r := fun a b => D.dartCircle (D.seifertResolution o) a =
        D.dartCircle (D.seifertResolution o) b ∧
      (D.dartCircle (D.seifertResolution o) a = k → turn o f a = turn o f b))
    ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun h => ⟨h.1.symm, fun h' => (h.2 (h.1.trans h')).symm⟩,
      fun h h' => ⟨h.1.trans h'.1, fun e => (h.2 e).trans (h'.2 (h.1.symm.trans e))⟩⟩
    (fun d => ⟨(D.dartCircle_edge _ d).symm, fun _ => (turn_edge f d).symm⟩) fun d => ?_).2 ha
  refine ⟨(D.dartCircle_smooth _ d).symm, fun hd => ?_⟩
  have hs := D.dartCircle_smooth (D.seifertResolution o) d
  have hout := D.out_smooth_seifert o d
  rw [D.smooth_seifert_eq] at hs hout ⊢
  by_cases h1 : o.out (D.rot d) = !o.out d
  · rw [if_pos h1] at hs ⊢
    exact (turn_rot hf h1 (h d hd) (h _ (hs.trans hd))).symm
  · rw [if_neg h1] at hs hout ⊢
    have hback : D.rot (d.1, d.2 - 1) = d := Prod.ext rfl (sub_add_cancel d.2 1)
    have ht := turn_rot (o := o) hf (d := (d.1, d.2 - 1)) (by rw [hback, hout, Bool.not_not])
      (h _ (hs.trans hd)) (by rw [hback]; exact h d hd)
    rwa [hback] at ht

/-- Every Seifert circle has darts of both directions. -/
theorem exists_out_eq {k : D.Circle (D.seifertResolution o)} {d : D.Dart}
    (hd : D.dartCircle (D.seifertResolution o) d = k) (v : Bool) :
    ∃ a, D.dartCircle (D.seifertResolution o) a = k ∧ o.out a = v := by
  by_cases h : o.out d = v
  · exact ⟨d, hd, h⟩
  · exact ⟨D.edge d, (D.dartCircle_edge _ d).trans hd, by
      rw [o.out_edge]
      cases hv : o.out d <;> cases v <;> simp_all⟩

/-- On incoherent circles there are darts of one direction at which the potentials of both circles
agree. -/
theorem exists_potential_eq {k l : D.Circle (D.seifertResolution o)} (hi : D.IsIncoherentPair o k l)
    {g h : D.Dart → ℚ} (hg : D.IsSeifertPotential o k g) (hh : D.IsSeifertPotential o l h) :
    ∃ a b, D.dartCircle (D.seifertResolution o) a = k ∧
      D.dartCircle (D.seifertResolution o) b = l ∧ o.out a = o.out b ∧ D.DartsJoined a b ∧
        g a = g b ∧ h a = h b := by
  obtain ⟨hne, a₀, b₀, -, -, ha₀, hb₀, hj₀, -⟩ := id hi
  have heq₀ := ((D.isIncoherentPair_iff o hne ha₀ hb₀ hg hh).1 hi).2
  have hδ := hg.sideValue_sub ha₀ hj₀
  obtain ⟨v, hv⟩ : ∃ v : Bool, D.sideValue o g b₀ - D.sideValue o g a₀ = if v then 0 else -1 := by
    rcases hδ with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  obtain ⟨a, ha, hav⟩ := exists_out_eq ha₀ v
  obtain ⟨b, hb, hbv⟩ := exists_out_eq hb₀ v
  have hj : D.DartsJoined a b := (dartsJoined_of_circle (ha.trans ha₀.symm)).trans
    (hj₀.trans (dartsJoined_of_circle (hb₀.trans hb.symm)))
  refine ⟨a, b, ha, hb, hav.trans hbv.symm, hj, ?_⟩
  rw [heq₀, hh.sideValue_eq (ha₀.trans ha.symm), hh.sideValue_eq (hb₀.trans hb.symm)] at hv
  rw [hg.sideValue_eq (ha₀.trans ha.symm), hg.sideValue_eq (hb₀.trans hb.symm),
    hh.sideValue_eq (ha₀.trans ha.symm), hh.sideValue_eq (hb₀.trans hb.symm)] at heq₀
  have ga := hg.jump a
  have gb := hg.jump b
  have ka := hh.jump a
  have kb := hh.jump b
  simp only [seifertFlow, ha, hb, if_neg hne, if_neg hne.symm, if_true, hav, hbv] at ga gb ka kb
  simp only [sideValue, hav, hbv] at hv heq₀
  cases v <;> simp at ga gb ka kb hv heq₀ <;> constructor <;> linarith

/-- **Incoherent Seifert circles agree.**  For every oriented link diagram and any two of its
Seifert circles, the official condition that they are incoherent is
`Diagram.PD.IsIncoherentPair`. -/
theorem isIncoherent_iff {k l : D.Circle (D.seifertResolution o)} :
    SeifertCircle.IsIncoherent D o k l ↔ D.IsIncoherentPair o k l := by
  constructor
  · rintro ⟨hne, a, b, ha, hb, hab, hw⟩
    change D.dartCircle (D.seifertResolution o) a = k at ha
    change D.dartCircle (D.seifertResolution o) b = l at hb
    obtain ⟨g, hg⟩ := exists_isSeifertPotential D o k
    obtain ⟨h, hh⟩ := exists_isSeifertPotential D o l
    have key : g a = g b ∧ h a = h b ∧ D.DartsJoined a b := by
      clear hab ha hb
      induction hw with
      | rel x y hxy =>
        rcases hxy with rfl | ⟨rfl, hk, hl⟩
        · exact ⟨(hg.face x).symm, (hh.face x).symm, (dartsJoined_edge x).trans (dartsJoined_rot _)⟩
        · change D.dartCircle (D.seifertResolution o) x ≠ k at hk
          change D.dartCircle (D.seifertResolution o) x ≠ l at hl
          have h1 := hg.jump x
          have h2 := hh.jump x
          simp only [seifertFlow, if_neg hk, if_neg hl, Int.cast_zero] at h1 h2
          exact ⟨by linarith, by linarith, dartsJoined_edge x⟩
      | refl x => exact ⟨rfl, rfl, .refl x⟩
      | symm x y _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
      | trans x y z _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, ih.2.2.trans ih'.2.2⟩
    obtain ⟨h1, h2, hj⟩ := key
    refine (D.isIncoherentPair_iff o hne ha hb hg hh).2 ⟨hj, ?_⟩
    have ga := hg.jump a
    have gb := hg.jump b
    have ka := hh.jump a
    have kb := hh.jump b
    simp only [seifertFlow, ha, hb, if_neg hne, if_neg hne.symm, if_true, hab] at ga gb ka kb
    cases ho : o.out b <;> simp [ho] at ga gb ka kb <;> simp [sideValue, hab, ho] <;> linarith
  · intro hi
    obtain ⟨g, hg⟩ := exists_isSeifertPotential D o k
    obtain ⟨h, hh⟩ := exists_isSeifertPotential D o l
    obtain ⟨a, b, ha, hb, hab, hj, h1, h2⟩ := exists_potential_eq hi hg hh
    refine ⟨hi.1, a, b, ha, hb, hab, ?_⟩
    classical
    set W : D.Dart → D.Dart → Prop := Relation.EqvGen fun x y => y = D.nextCorner x ∨
      (y = D.edge x ∧ SeifertCircle.through D o x ≠ k ∧ SeifertCircle.through D o x ≠ l) with hW
    let f : D.Dart → ℚ := fun x => if W a x then 1 else 0
    have hstep : ∀ x y, W x y → f y = f x := fun x y hxy =>
      if_congr ⟨fun h => h.trans _ _ _ (hxy.symm _ _), fun h => h.trans _ _ _ hxy⟩ rfl rfl
    have hface : ∀ d, f (D.rot (D.edge d)) = f d := fun d => hstep _ _ (.rel _ _ (.inl rfl))
    have hedge : ∀ d, D.dartCircle (D.seifertResolution o) d ≠ k →
        D.dartCircle (D.seifertResolution o) d ≠ l → f (D.edge d) = f d := fun d hk hl =>
      hstep _ _ (.rel _ _ (.inr ⟨rfl, hk, hl⟩))
    have hk : ∀ d, D.dartCircle (D.seifertResolution o) d = k → turn o f d = turn o f a :=
      fun d hd => turn_eq hface (fun d hd => hedge _ (dartCircle_opp_ne hi hd).1
        (dartCircle_opp_ne hi hd).2) hd ha
    have hl : ∀ d, D.dartCircle (D.seifertResolution o) d = l → turn o f d = turn o f b :=
      fun d hd => turn_eq hface (fun d hd => hedge _ (dartCircle_opp_ne hi.symm hd).2
        (dartCircle_opp_ne hi.symm hd).1) hd hb
    let F : D.Dart → ℚ := fun d => f d - turn o f a * g d - turn o f b * h d
    have hturn : ∀ d, f (D.edge d) = f d - (if o.out d then 1 else -1) * turn o f d := fun d => by
      cases ho : o.out d <;> simp [turn, ho]
    have hFe : ∀ d, F (D.edge d) = F d := by
      intro d
      have hgd := hg.jump d
      have hhd := hh.jump d
      by_cases hdk : D.dartCircle (D.seifertResolution o) d = k
      · have hdl : D.dartCircle (D.seifertResolution o) d ≠ l := fun h => hi.1 (hdk.symm.trans h)
        simp only [seifertFlow, if_pos hdk, if_neg hdl] at hgd hhd
        push_cast at hgd hhd
        simp only [F, hturn d, hk d hdk, ← sub_eq_zero.1 hhd.symm,
          show g (D.edge d) = g d - if o.out d then 1 else -1 by rw [hgd]; ring]
        ring
      · by_cases hdl : D.dartCircle (D.seifertResolution o) d = l
        · simp only [seifertFlow, if_neg hdk, if_pos hdl] at hgd hhd
          push_cast at hgd hhd
          simp only [F, hturn d, hl d hdl, ← sub_eq_zero.1 hgd.symm,
            show h (D.edge d) = h d - if o.out d then 1 else -1 by rw [hhd]; ring]
          ring
        · simp only [seifertFlow, if_neg hdk, if_neg hdl, Int.cast_zero] at hgd hhd
          simp only [F, hedge d hdk hdl, ← sub_eq_zero.1 hgd.symm, ← sub_eq_zero.1 hhd.symm]
    have hFr : ∀ d, F (D.rot d) = F d := fun d => by
      rw [← hFe d]
      simp only [F, hg.rot_eq, hh.rot_eq]
      rw [← hface (D.edge d), D.edge_edge]
    have hF := hj F hFe hFr
    have hfa : f a = 1 := if_pos (.refl a)
    by_contra hWb
    have hfb : f b = 0 := if_neg hWb
    simp only [F, hfa, hfb, h1, h2] at hF
    linarith

end Published2.Links.Diagram
