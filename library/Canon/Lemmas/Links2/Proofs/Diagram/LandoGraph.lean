import Canon.Lemmas.Diagram.TwinExtension.TwoCircles
import Canon.Published2.LandoGraph

/-!
# Interlaced crossings and the Lando graph

The proofs on states with two circles say that two crossings interlace on a circle of a state when
each of them meets one circle only and the second meets two circles once the smoothing at the first
is changed (`Diagram.PD.InterlaceOn`).  Officially two chords are interlaced when a trip around a
circle of the state comes past them in alternation, and these are the edges of the Lando graph
`Published2.LandoGraph.graph`.

## Main results

* `interlaceOn_iff_adj`: the two descriptions agree for all diagrams, states and crossings.
-/

namespace Published2.Links.LandoGraph

open Diagram Diagram.PD Function

variable {D : PD} {χ : D.Dart → Bool} {s : D.State} {a b : D.Crossing}

/-- Every trip around a circle of a state returns to its start. -/
theorem minimalPeriod_pos (s : D.State) (d : D.Dart) :
    0 < minimalPeriod (D.smooth s ∘ D.edge) d :=
  minimalPeriod_pos_of_mem_periodicPts
    (((D.smoothPerm s).injective.comp D.edgePerm.injective).mem_periodicPts d)

/-- A trip around a circle of a state stays on one colour of a checkerboard colouring. -/
theorem colour_iterate (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (s : D.State) (d : D.Dart) (n : ℕ) : χ ((D.smooth s ∘ D.edge)^[n] d) = χ d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', comp_apply, D.checkerboard_smooth h1 h2, h2, Bool.not_not, ih]

/-- Two darts of one colour of a checkerboard colouring lie on one circle of a state exactly when a
trip around the circle leads from one to the other. -/
theorem dartCircle_eq_iff_iterate (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) {x y : D.Dart} (hxy : χ x = χ y) :
    D.dartCircle s x = D.dartCircle s y ↔
      ∃ n < minimalPeriod (D.smooth s ∘ D.edge) x, (D.smooth s ∘ D.edge)^[n] x = y := by
  have e : ∀ n : ℕ, ((D.smoothPerm s * D.edgePerm) ^ n) x = (D.smooth s ∘ D.edge)^[n] x :=
    fun n => by rw [← Equiv.Perm.iterate_eq_pow]; rfl
  rw [dartCircle_eq_iff_sameCycle h1 h2 s hxy]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨_, Nat.mod_lt n (minimalPeriod_pos s x),
      iterate_mod_minimalPeriod_eq.trans ((e n).symm.trans hn)⟩
  · rintro ⟨n, -, hn⟩
    exact ⟨n, by rw [zpow_natCast, e, hn]⟩

/-- Two darts of one colour at one crossing are equal or opposite. -/
theorem eq_or_eq_opp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    {x y : D.Dart} (hxy : χ x = χ y) (h : x.1 = y.1) : y = x ∨ y = (x.1, x.2 + 2) := by
  obtain ⟨c, i⟩ := x
  obtain ⟨c', j⟩ := y
  obtain rfl : c = c' := h
  have hr : ∀ k : ZMod 4, χ (c, k + 1) = !χ (c, k) := fun k => D.checkerboard_rot h1 h2 (c, k)
  have h4 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j + 1 = i := by decide
  rcases h4 i j with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [hr] at hxy
    exact absurd hxy (by simp)
  · exact Or.inr rfl
  · rw [hr] at hxy
    exact absurd hxy (by simp)

/-- Along a stretch of a circle that does not meet a crossing again, a change of the smoothing at
that crossing leaves all darts on one circle. -/
theorem dartCircle_toggle_iterate (s : D.State) (a : D.Crossing) (d : D.Dart) {m : ℕ}
    (h : ∀ n, 0 < n → n ≤ m → ((D.smooth s ∘ D.edge)^[n] d).1 ≠ a) :
    D.dartCircle (toggle s a) ((D.smooth s ∘ D.edge)^[m] d) = D.dartCircle (toggle s a) d := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm := h (m + 1) m.succ_pos le_rfl
    rw [iterate_succ_apply', comp_apply] at hm ⊢
    rw [D.smooth_fst] at hm
    have e : D.smooth s (D.edge ((D.smooth s ∘ D.edge)^[m] d)) =
        D.smooth (toggle s a) (D.edge ((D.smooth s ∘ D.edge)^[m] d)) := by
      simp only [smooth, toggle_of_ne s hm]
    rw [e, D.dartCircle_smooth, D.dartCircle_edge]
    exact ih fun n h0 hn => h n h0 (by omega)

/-- When a trip around a circle of a state, before it is complete, comes again past the crossing at
which it began, it does so at the opposite dart. -/
theorem iterate_eq_opp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (s : D.State) {d : D.Dart} {j : ℕ} (hj : 0 < j)
    (hjN : j < minimalPeriod (D.smooth s ∘ D.edge) d)
    (hd : ((D.smooth s ∘ D.edge)^[j] d).1 = d.1) :
    (D.smooth s ∘ D.edge)^[j] d = (d.1, d.2 + 2) :=
  (eq_or_eq_opp h1 h2 (colour_iterate h1 h2 s d j).symm hd.symm).resolve_left fun e =>
    hj.ne' ((iterate_eq_iterate_iff_of_lt_minimalPeriod hjN (hj.trans hjN)).1 e)

/-- Let a trip around a circle of a state come again past its first crossing after `j` steps.  A
change of the smoothing at that crossing leaves the darts before the return on the circle of the
first dart, and the later ones on the circle of the dart of the return. -/
theorem dartCircle_toggle_eq (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) {d : D.Dart} {j m : ℕ} (hj : 0 < j)
    (hjN : j < minimalPeriod (D.smooth s ∘ D.edge) d)
    (hd : ((D.smooth s ∘ D.edge)^[j] d).1 = d.1)
    (hm : m < minimalPeriod (D.smooth s ∘ D.edge) d) :
    D.dartCircle (toggle s d.1) ((D.smooth s ∘ D.edge)^[m] d) =
      D.dartCircle (toggle s d.1) (if m < j then d else (D.smooth s ∘ D.edge)^[j] d) := by
  have hne : ∀ n, 0 < n → n ≠ j → n < minimalPeriod (D.smooth s ∘ D.edge) d →
      ((D.smooth s ∘ D.edge)^[n] d).1 ≠ d.1 := fun n h0 hn hN e =>
    hn ((iterate_eq_iterate_iff_of_lt_minimalPeriod hN hjN).1
      ((iterate_eq_opp h1 h2 s h0 hN e).trans (iterate_eq_opp h1 h2 s hj hjN hd).symm))
  split_ifs with hmj
  · exact dartCircle_toggle_iterate s d.1 d fun n h0 hn => hne n h0 (by omega) (by omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hmj)
    rw [add_comm, iterate_add_apply]
    refine dartCircle_toggle_iterate s d.1 _ fun n h0 hn => ?_
    rw [← iterate_add_apply]
    exact hne _ (by omega) (by omega) (by omega)

/-- Chords that alternate on a circle of a state interlace in the sense of the proofs. -/
theorem not_isSelfMeet_toggle_of_interlaced (h : Published2.LandoGraph.Interlaced D s a b) :
    ¬ D.IsSelfMeet (toggle s a) b := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  obtain ⟨d, i, j, k, hi, hij, hjk, hk, rfl, hbi, hj, hbk⟩ := h
  intro e
  have h0 : 0 < j := hi.trans hij
  have hjN := hjk.trans hk
  have ei := dartCircle_toggle_eq h1 h2 s h0 hjN hj (hij.trans hjN)
  have ek := dartCircle_toggle_eq h1 h2 s h0 hjN hj hk
  rw [if_pos hij] at ei
  rw [if_neg hjk.not_gt, iterate_eq_opp h1 h2 s h0 hjN hj] at ek
  have hik : D.dartCircle (toggle s d.1) ((D.smooth s ∘ D.edge)^[i] d) =
      D.dartCircle (toggle s d.1) ((D.smooth s ∘ D.edge)^[k] d) := by
    have := D.dartCircle_eq_of_opp (k := 0) e ((D.smooth s ∘ D.edge)^[i] d).2
      ((D.smooth s ∘ D.edge)^[k] d).2
    rwa [← hbi, Prod.mk.eta, hbi, ← hbk, Prod.mk.eta] at this
  have hself : D.IsSelfMeet s d.1 := by
    refine (D.dartCircle_opp_iff_zero s d.1 d.2).1 ((dartCircle_eq_iff_iterate h1 h2 s ?_).2
      ⟨j, hjN, iterate_eq_opp h1 h2 s h0 hjN hj⟩)
    exact (D.checkerboard_opp h1 h2 d).symm
  exact (isSelfMeet_toggle_self s d.1).1
    ((D.dartCircle_opp_iff_zero _ d.1 d.2).1 ((ei.symm.trans hik).trans ek)) hself

/-- Crossings that interlace on a circle of a state in the sense of the proofs have chords that
alternate on it. -/
theorem interlaced_of_interlaceOn (h : InterlaceOn s a b) :
    Published2.LandoGraph.Interlaced D s a b := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  obtain ⟨hab, ha, hb, hn⟩ := h
  have hopp : ∀ (c : D.Crossing) (r : ZMod 4), χ (c, r + 2) = χ (c, r) :=
    fun c r => D.checkerboard_opp h1 h2 (c, r)
  -- the two darts at `b` of the colour of `(a, 0)`
  obtain ⟨r, hr⟩ : ∃ r : ZMod 4, χ (a, 0) = χ (b, r) := by
    have h : χ (b, 1) = !χ (b, 0) := D.checkerboard_rot h1 h2 (b, 0)
    by_cases h0 : χ (a, 0) = χ (b, 0)
    · exact ⟨0, h0⟩
    · exact ⟨1, by rw [h]; revert h0; cases χ (a, 0) <;> cases χ (b, 0) <;> simp⟩
  have hr' : χ (a, 0) = χ (b, r + 2) := hr.trans (hopp b r).symm
  -- both lie on the circle of `a`
  have ha' : ¬ D.IsSelfMeet (toggle s a) a := fun e => (isSelfMeet_toggle_self s a).1 e ha
  have hn' : D.dartCircle (toggle s a) (b, r) ≠ D.dartCircle (toggle s a) (b, r + 2) :=
    fun e => hn ((D.dartCircle_opp_iff_zero _ b r).1 e)
  have key := dartCircle_toggle_eq_iff ha'
  rw [toggle_toggle] at key
  obtain ⟨e1, e2⟩ := ((key _ _).1 ((D.dartCircle_opp_iff_zero s b r).2 hb)).resolve_left hn'
  obtain ⟨i, hiN, hi⟩ := (dartCircle_eq_iff_iterate h1 h2 s hr).1
    ((key _ _).2 (Or.inr ⟨Or.inl rfl, e1⟩))
  obtain ⟨k, hkN, hk⟩ := (dartCircle_eq_iff_iterate h1 h2 s hr').1
    ((key _ _).2 (Or.inr ⟨Or.inl rfl, e2⟩))
  obtain ⟨j, hjN, hj⟩ := (dartCircle_eq_iff_iterate h1 h2 s (hopp a 0).symm).1 ha
  have hj0 : 0 < j := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    have h : (0 : ZMod 4) ≠ 0 + 2 := by decide
    exact h (congrArg Prod.snd hj)
  have hi0 : 0 < i := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    exact hab (congrArg Prod.fst hi)
  have hk0 : 0 < k := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    exact hab (congrArg Prod.fst hk)
  have hij : i ≠ j := by
    rintro rfl
    exact hab (congrArg Prod.fst (hj.symm.trans hi))
  have hkj : k ≠ j := by
    rintro rfl
    exact hab (congrArg Prod.fst (hj.symm.trans hk))
  -- they lie on different sides of `a`, as the change of the smoothing at `a` separates them
  have hja : ((D.smooth s ∘ D.edge)^[j] (a, 0)).1 = a := congrArg Prod.fst hj
  have ei := dartCircle_toggle_eq h1 h2 s hj0 hjN hja hiN
  have ek := dartCircle_toggle_eq h1 h2 s hj0 hjN hja hkN
  rw [hi] at ei
  rw [hk] at ek
  have hside : ¬ (i < j ↔ k < j) := fun h => hn' (ei.trans (by rw [ek]; simp only [h]))
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨(a, 0), i, j, k, hi0, h, by omega, hkN, rfl, congrArg Prod.fst hi, hja,
      congrArg Prod.fst hk⟩
  · exact ⟨(a, 0), k, j, i, hk0, by omega, h, hiN, rfl, congrArg Prod.fst hk, hja,
      congrArg Prod.fst hi⟩

/-- **Interlaced crossings.**  For every diagram, every state and all crossings `a` and `b`, the
crossings interlace on a circle of the state in the sense of the proofs exactly when both are
vertices of the Lando graph of the state and an edge joins them. -/
theorem interlaceOn_iff_adj (D : PD) (s : D.State) (a b : D.Crossing) :
    InterlaceOn s a b ↔
      ∃ ha hb, (Published2.LandoGraph.graph D s).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, fun e => h.1 (congrArg Subtype.val e), interlaced_of_interlaceOn h⟩,
    fun ⟨ha, hb, hab, h⟩ =>
      ⟨fun e => hab (Subtype.ext e), ha, hb, not_isSelfMeet_toggle_of_interlaced h⟩⟩

end Published2.Links.LandoGraph
