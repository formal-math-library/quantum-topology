import Canon.Lemmas.Links3.PolyhedralGluing.Reachable
import Canon.Lemmas.Links3.PolyhedralGluing.Walk
import Canon.Published3.PolyhedralGluing.CornerArc
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Normal arcs do not meet

* `Published3.PolyhedralGluing.cornerArc_involutive`: the two ends of an arc.
* `Published3.PolyhedralGluing.passes_cornerArc`: the arcs do not meet.
* `Published3.PolyhedralGluing.cornerArc_reverse_glue`: the arcs in two faces that are glued.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) {w : D → ℕ}

/-- The other end of an arc around the corner at which a side starts. -/
theorem cornerArc_of_lt {p : Crossing (G.sideCount w)} (h : p.2.1 < w p.1) :
    (G.cornerArc w p).1 = G.next.symm p.1 ∧
      (G.cornerArc w p).2.1 = w (G.next.symm p.1) + (w p.1 - 1 - p.2.1) := by
  rw [cornerArc, dif_pos h]
  exact ⟨rfl, rfl⟩

/-- The other end of an arc around the corner at which a side ends. -/
theorem cornerArc_of_le {p : Crossing (G.sideCount w)} (h : w p.1 ≤ p.2.1) :
    (G.cornerArc w p).1 = G.next p.1 ∧
      (G.cornerArc w p).2.1 = w p.1 + w (G.next p.1) - 1 - p.2.1 := by
  rw [cornerArc, dif_neg h.not_gt]
  exact ⟨rfl, rfl⟩

/-- The two ends of an arc. -/
theorem cornerArc_involutive : Function.Involutive (G.cornerArc w) := by
  intro p
  have hp : p.2.1 < w p.1 + w (G.next p.1) := p.2.2
  obtain h | h := lt_or_ge p.2.1 (w p.1)
  · obtain ⟨h1, h2⟩ := G.cornerArc_of_lt h
    obtain ⟨h3, h4⟩ := G.cornerArc_of_le (p := G.cornerArc w p) (by rw [h2, h1]; omega)
    refine Crossing.ext_val (by rw [h3, h1, Equiv.apply_symm_apply]) ?_
    rw [h4, h2, h1, Equiv.apply_symm_apply]
    omega
  · obtain ⟨h1, h2⟩ := G.cornerArc_of_le h
    obtain ⟨h3, h4⟩ := G.cornerArc_of_lt (p := G.cornerArc w p) (by rw [h2, h1]; omega)
    refine Crossing.ext_val (by rw [h3, h1, Equiv.symm_apply_apply]) ?_
    rw [h4, h2, h1, Equiv.symm_apply_apply]
    omega

/-- The ends of an arc are different. -/
theorem cornerArc_ne (p : Crossing (G.sideCount w)) : G.cornerArc w p ≠ p := by
  have hp : p.2.1 < w p.1 + w (G.next p.1) := p.2.2
  intro h0
  obtain h | h := lt_or_ge p.2.1 (w p.1)
  · obtain ⟨h1, h2⟩ := G.cornerArc_of_lt h
    rw [h0] at h1 h2
    rw [← h1] at h2
    omega
  · obtain ⟨h1, h2⟩ := G.cornerArc_of_le h
    rw [h0] at h1 h2
    rw [← h1] at h2 hp
    omega

/-- An arc lies in one face. -/
theorem sameCycle_cornerArc (p : Crossing (G.sideCount w)) :
    G.next.SameCycle p.1 (G.cornerArc w p).1 := by
  obtain h | h := lt_or_ge p.2.1 (w p.1)
  · rw [(G.cornerArc_of_lt h).1]
    exact ⟨-1, by simp⟩
  · rw [(G.cornerArc_of_le h).1]
    exact ⟨1, by simp⟩

/-- The way from one end of an arc to the other one around the corner that it cuts off. -/
theorem passes_cornerArc_of_le {p q : Crossing (G.sideCount w)} (h : w p.1 ≤ p.2.1)
    (hq : G.Passes _ p.place (G.cornerArc w p).place q.place) :
    G.Passes _ p.place (G.cornerArc w p).place (G.cornerArc w q).place := by
  have hp : p.2.1 < w p.1 + w (G.next p.1) := p.2.2
  obtain ⟨a1, a2⟩ := G.cornerArc_of_le h
  have hside (m : ℕ) (hm : p.2.1 + 1 + m ≤ w p.1 + w (G.next p.1)) :
      ((G.nextPlace (G.sideCount w))^[m] p.place).1 = p.1 ∧
        ((G.nextPlace (G.sideCount w))^[m] p.place).2.1 = p.2.1 + 1 + m :=
    G.iterate_nextPlace_of_le p.place hm
  have hnext (k m : ℕ) (hm : m ≤ w (G.next p.1))
      (hk : p.2.1 + 1 + k = w p.1 + w (G.next p.1) + 1 + m) :
      ((G.nextPlace (G.sideCount w))^[k] p.place).1 = G.next p.1 ∧
        ((G.nextPlace (G.sideCount w))^[k] p.place).2.1 = m :=
    G.iterate_nextPlace_of_eq p.place (hm.trans (Nat.le_add_right _ _)) hk
  -- the other end of the arc is not reached earlier
  have hfirst (m : ℕ) (hm : p.2.1 + 1 + m ≤ w p.1 + w (G.next p.1) + 1 +
      (w p.1 + w (G.next p.1) - 1 - p.2.1)) :
      (G.nextPlace (G.sideCount w))^[m] p.place ≠ (G.cornerArc w p).place := by
    intro h0
    obtain hm' | hm' := le_or_gt (p.2.1 + 1 + m) (w p.1 + w (G.next p.1))
    · obtain ⟨h1, h2⟩ := hside m hm'
      rw [h0] at h1 h2
      have h3 : G.next p.1 = p.1 := a1.symm.trans h1
      have h4 : (G.cornerArc w p).2.1 + 1 = p.2.1 + 1 + m := h2
      rw [a2] at h4
      rw [h3] at h4 hp
      omega
    · obtain ⟨h1, h2⟩ := hnext m (p.2.1 + m - (w p.1 + w (G.next p.1))) (by omega) (by omega)
      rw [h0] at h2
      have h4 : (G.cornerArc w p).2.1 + 1 = p.2.1 + m - (w p.1 + w (G.next p.1)) := h2
      rw [a2] at h4
      omega
  have hlast : (G.nextPlace (G.sideCount w))^[2 * (w p.1 + w (G.next p.1) - p.2.1)] p.place =
      (G.cornerArc w p).place := by
    obtain ⟨h1, h2⟩ := hnext (2 * (w p.1 + w (G.next p.1) - p.2.1)) (w p.1 + w (G.next p.1) - p.2.1)
      (by omega) (by omega)
    refine Place.ext_val (h1.trans a1.symm) (h2.trans ?_)
    change _ = (G.cornerArc w p).2.1 + 1
    rw [a2]
    omega
  obtain ⟨k, hk, hkq, hkp⟩ := hq
  have hk' : k < 2 * (w p.1 + w (G.next p.1) - p.2.1) := by
    by_contra hk'
    exact hkp _ (not_lt.1 hk') hlast
  refine ⟨2 * (w p.1 + w (G.next p.1) - p.2.1) - k, by omega, ?_, fun j hj => hfirst j (by omega)⟩
  obtain hm | hm := le_or_gt (p.2.1 + 1 + k) (w p.1 + w (G.next p.1))
  · obtain ⟨h1, h2⟩ := hside k hm
    rw [hkq] at h1 h2
    have e1 : q.1 = p.1 := h1
    have e2 : q.2.1 + 1 = p.2.1 + 1 + k := h2
    have e3 : w q.1 = w p.1 := congrArg w e1
    have e4 : w (G.next q.1) = w (G.next p.1) := congrArg (fun d => w (G.next d)) e1
    obtain ⟨b1, b2⟩ := G.cornerArc_of_le (p := q) (by omega)
    obtain ⟨h3, h4⟩ := hnext (2 * (w p.1 + w (G.next p.1) - p.2.1) - k)
      (w p.1 + w (G.next p.1) - p.2.1 - k) (by omega) (by omega)
    refine Place.ext_val (h3.trans (b1.trans (congrArg _ e1)).symm) (h4.trans ?_)
    change _ = (G.cornerArc w q).2.1 + 1
    omega
  · obtain ⟨h1, h2⟩ := hnext k (p.2.1 + k - (w p.1 + w (G.next p.1))) (by omega) (by omega)
    rw [hkq] at h1 h2
    have e1 : q.1 = G.next p.1 := h1
    have e2 : q.2.1 + 1 = p.2.1 + k - (w p.1 + w (G.next p.1)) := h2
    have e3 : w q.1 = w (G.next p.1) := congrArg w e1
    have e4 : G.next.symm q.1 = p.1 := by rw [e1, Equiv.symm_apply_apply]
    have e5 : w (G.next.symm q.1) = w p.1 := congrArg w e4
    obtain ⟨b1, b2⟩ := G.cornerArc_of_lt (p := q) (by omega)
    obtain ⟨h3, h4⟩ := hside (2 * (w p.1 + w (G.next p.1) - p.2.1) - k) (by omega)
    refine Place.ext_val (h3.trans (b1.trans e4).symm) (h4.trans ?_)
    change _ = (G.cornerArc w q).2.1 + 1
    omega

/-- **Normal arcs do not meet**. -/
theorem passes_cornerArc (p q : Crossing (G.sideCount w))
    (hq : G.Passes _ p.place (G.cornerArc w p).place q.place) :
    G.Passes _ p.place (G.cornerArc w p).place (G.cornerArc w q).place := by
  obtain h | h := lt_or_ge p.2.1 (w p.1)
  swap
  · exact G.passes_cornerArc_of_le h hq
  have hinv := G.cornerArc_involutive (w := w)
  have hp' : w (G.cornerArc w p).1 ≤ (G.cornerArc w p).2.1 := by
    obtain ⟨h1, h2⟩ := G.cornerArc_of_lt h
    rw [h2, h1]
    omega
  have hback (r : Crossing (G.sideCount w))
      (hr : G.Passes _ (G.cornerArc w p).place p.place r.place) :
      G.Passes _ (G.cornerArc w p).place p.place (G.cornerArc w r).place := by
    have h1 := G.passes_cornerArc_of_le (q := r) hp' (by rwa [hinv p])
    rwa [hinv p] at h1
  obtain ⟨k, hk0, hkq, hkp⟩ := id hq
  have hcycle : G.next.SameCycle p.1 q.1 := by
    have h1 := G.sameCycle_iterate_nextPlace p.place k
    rwa [hkq] at h1
  have hqp : q ≠ p := by
    rintro rfl
    obtain ⟨l, hl⟩ := G.exists_iterate_nextPlace (x := q.place) (y := (G.cornerArc w q).place)
      (G.sameCycle_cornerArc q)
    refine hkp (l % k) (Nat.mod_lt _ hk0).le ?_
    rw [Function.IsPeriodicPt.iterate_mod_apply hkq, hl]
  have hqp' : q ≠ G.cornerArc w p := fun h1 => hkp k le_rfl (by rw [hkq, h1])
  have hinj := Crossing.place_injective (count := G.sideCount w)
  obtain ⟨l, hl⟩ := G.exists_iterate_nextPlace (x := p.place) (y := (G.cornerArc w q).place)
    (hcycle.trans (G.sameCycle_cornerArc q))
  refine (G.passes_or_passes hl (hinj.ne fun h1 => hqp' ?_) (hinj.ne fun h1 => hqp ?_)
    (hinj.ne (G.cornerArc_ne p))).resolve_right fun h1 => ?_
  · rw [← h1, hinv q]
  · exact hinv.injective h1
  · have h2 := hback _ h1
    rw [hinv q] at h2
    exact hq.not_passes h2

section Glue

variable {G} (hw : ∀ d, G.glue d ≠ d → w (G.glue d) = w (G.next d))

include hw

/-- The number of arcs at the end of a side of a glued face. -/
theorem apply_next_glue {d : D} (hd : G.glue d ≠ d) : w (G.next (G.glue d)) = w d := by
  rw [G.next_glue hd, hw _ (G.glue_ne_of_sameCycle ⟨-1, by simp⟩ hd), Equiv.apply_symm_apply]

/-- The numbers of crossings with two sides that are glued. -/
theorem sideCount_glue (d : D) : G.sideCount w (G.glue d) = G.sideCount w d := by
  by_cases hd : G.glue d = d
  · rw [hd]
  · rw [sideCount, sideCount, hw d hd, apply_next_glue hw hd, add_comm]

/-- The arcs in two faces that are glued. -/
theorem cornerArc_reverse_glue (p : Crossing (G.sideCount w)) (hp : G.glue p.1 ≠ p.1) :
    G.cornerArc w (p.reverse G.glue (sideCount_glue hw)) =
      (G.cornerArc w p).reverse G.glue (sideCount_glue hw) := by
  have h0 : p.2.1 < w p.1 + w (G.next p.1) := p.2.2
  have hr : (p.reverse G.glue (sideCount_glue hw)).2.1 =
      w p.1 + w (G.next p.1) - (p.2.1 + 1) := rfl
  have h1 := hw _ hp
  have h2 := apply_next_glue hw hp
  obtain h | h := lt_or_ge p.2.1 (w p.1)
  · obtain ⟨a1, a2⟩ := G.cornerArc_of_lt h
    obtain ⟨b1, b2⟩ := G.cornerArc_of_le (p := p.reverse G.glue (sideCount_glue hw)) (by
      change w (G.glue p.1) ≤ _
      omega)
    refine Crossing.ext_val (b1.trans ?_) (b2.trans ?_)
    · change G.next (G.glue p.1) = G.glue (G.cornerArc w p).1
      rw [a1, G.next_glue hp]
    · change w (G.glue p.1) + w (G.next (G.glue p.1)) - 1 - _ =
        w (G.cornerArc w p).1 + w (G.next (G.cornerArc w p).1) - ((G.cornerArc w p).2.1 + 1)
      have a3 : w (G.cornerArc w p).1 = w (G.next.symm p.1) := congrArg w a1
      have a4 : w (G.next (G.cornerArc w p).1) = w p.1 := by rw [a1, Equiv.apply_symm_apply]
      omega
  · obtain ⟨a1, a2⟩ := G.cornerArc_of_le h
    obtain ⟨b1, b2⟩ := G.cornerArc_of_lt (p := p.reverse G.glue (sideCount_glue hw)) (by
      change _ < w (G.glue p.1)
      omega)
    have h3 : G.next.symm (G.glue p.1) = G.glue (G.next p.1) := by
      rw [Equiv.symm_apply_eq, G.next_glue_next _ hp]
    refine Crossing.ext_val (b1.trans ?_) (b2.trans ?_)
    · change G.next.symm (G.glue p.1) = G.glue (G.cornerArc w p).1
      rw [a1, h3]
    · change w (G.next.symm (G.glue p.1)) + (w (G.glue p.1) - 1 - _) =
        w (G.cornerArc w p).1 + w (G.next (G.cornerArc w p).1) - ((G.cornerArc w p).2.1 + 1)
      have a3 : w (G.cornerArc w p).1 = w (G.next p.1) := congrArg w a1
      have a4 : w (G.next (G.cornerArc w p).1) = w (G.next (G.next p.1)) := by rw [a1]
      have a5 : w (G.next.symm (G.glue p.1)) = w (G.next (G.next p.1)) := by
        rw [h3, hw _ (G.glue_next_ne hp)]
      omega

end Glue

end Published3.PolyhedralGluing
