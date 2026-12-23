import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Points
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Chord
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# Reflection of plaquette curves

Reflecting the hexagons at the vertices of some components reverses the cyclic order of their
points, so chords stay without crossings and the images of plaquette curves are plaquette curves.
In the reflected components the curves are run backwards, so that a string keeps its label when
the adjoint turns all arrows round.

## Main definitions

* `LatticeConjectures.Reflection.curves`: the reflected curves.

## Main results

* `LatticeConjectures.Reflection.arcPosition_point_lt_iff`: arcs turn into opposite arcs.
-/

namespace LatticeConjectures.Reflection

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {mid : E → Bool → ℕ} {k : D → ℕ}

/-- The position of a dart in the reflected map. -/
theorem cutPosition_map (hΓ : Γ.IsTrivalent) {r : V → D} (hr : ∀ v, Γ.vert (r v) = v) (d : D) :
    cutPosition (map Γ σ) r d =
      if σ (Γ.vert d) then (3 - cutPosition Γ r d) % 3 else cutPosition Γ r d := by
  have e : ∀ x, Γ.rot.symm x = Γ.rot (Γ.rot x) := fun x =>
    Γ.rot.symm_apply_eq.2 (hΓ.rot_rot_rot x).symm
  obtain ⟨h0, h1, h2⟩ := cutPosition_cases Γ r hΓ hr (Γ.vert d)
  obtain ⟨m0, m1, m2⟩ := cutPosition_cases (map Γ σ) r (isTrivalent_map Γ σ hΓ) hr (Γ.vert d)
  have hd : Γ.vert d = Γ.vert (r (Γ.vert d)) := (hr _).symm
  generalize hv : Γ.vert d = v at hd h0 h1 h2 m0 m1 m2 ⊢
  change cutPosition (map Γ σ) r (rot Γ σ (r v)) = 1 at m1
  change cutPosition (map Γ σ) r (rot Γ σ (rot Γ σ (r v))) = 2 at m2
  cases hs : σ v
  · simp only [rot_of_false Γ σ (d := r v) (by rw [hr, hs]),
      rot_of_false Γ σ (d := Γ.rot (r v)) (by rw [Γ.vert_rot_apply, hr, hs])] at m1 m2
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := r v) (d := d) (by rw [hv, hr])
      with rfl | rfl | rfl <;>
      simp [h0, h1, h2, m0, m1, m2]
  · simp only [rot_of_true Γ σ (d := r v) (by rw [hr, hs]), e,
      rot_of_true Γ σ (d := Γ.rot (Γ.rot (r v))) (by
        rw [Γ.vert_rot_apply, Γ.vert_rot_apply, hr, hs]), hΓ.rot_rot_rot] at m1 m2
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := r v) (d := d) (by rw [hv, hr])
      with rfl | rfl | rfl <;>
      simp [h0, h1, h2, m0, m1, m2]

/-- The position of the target of a corner. -/
theorem cutPosition_cornerTarget (hΓ : Γ.IsTrivalent) {r : V → D}
    (hr : ∀ v, Γ.vert (r v) = v) (d : D) :
    cutPosition Γ r (cornerTarget Γ σ d) =
      if σ (Γ.vert d) then (cutPosition Γ r d + 1) % 3 else cutPosition Γ r d := by
  unfold cornerTarget
  split_ifs with h
  · unfold cutPosition
    rw [Γ.vert_rot_apply]
    have hd : Γ.vert d = Γ.vert (r (Γ.vert d)) := (hr _).symm
    generalize r (Γ.vert d) = a at hd ⊢
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl <;>
      simp [hΓ.rot_ne, hΓ.rot_rot_ne, hΓ.rot_rot_rot]
  · rfl

/-- The key of a reflected point. -/
theorem hexagonKey_point (hΓ : Γ.IsTrivalent) {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (x : Γ.SidePoint mid k) :
    hexagonKey (map Γ σ) r (point Γ σ mid k x) =
      toLex ((if σ (Γ.vert x.1) then
          (3 - (cutPosition Γ r x.1 + if x.2.1 then 1 else 0) % 3) % 3
        else cutPosition Γ r x.1), toLex (x.2.1,
          flipNum (σ (Γ.vert x.1)) (Γ.sidePoints mid k x.1 x.2.1 x.2.2.1) x.2.2.2)) := by
  obtain ⟨d, c, t, i⟩ := x
  cases c
  · change toLex (cutPosition (map Γ σ) r d, toLex (false, _)) = _
    rw [cutPosition_map σ hΓ hr]
    have h : cutPosition Γ r d < 3 := by unfold cutPosition; split_ifs <;> omega
    simp only [Bool.false_eq_true, if_false, add_zero, Nat.mod_eq_of_lt h]
    rfl
  · change toLex (cutPosition (map Γ σ) r (cornerTarget Γ σ d), toLex (true, _)) = _
    rw [cutPosition_map σ hΓ hr, cutPosition_cornerTarget σ hΓ hr, vert_cornerTarget]
    cases hs : σ (Γ.vert d) <;> simp only [Bool.false_eq_true, ↓reduceIte, cond_true,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] <;>
      (change flipNum (σ (Γ.vert d)) (k d) i = _; rw [hs])

/-- Keys are compared by the number of the side on the boundary, then by the number of the point. -/
theorem key_lt_iff {p q i j : ℕ} {c c' : Bool} :
    toLex (p, toLex (c, i)) < toLex (q, toLex (c', j)) ↔
      2 * p + c.toNat < 2 * q + c'.toNat ∨ 2 * p + c.toNat = 2 * q + c'.toNat ∧ i < j := by
  cases c <;> cases c' <;> simp [Prod.Lex.toLex_lt_toLex, Bool.lt_iff] <;> omega

/-- Reversing a linear order above a lower set, which comes first and is reversed as well, turns
arcs into opposite arcs. -/
theorem arc_reverse {K : Type*} [LinearOrder K] {Z : K → Prop} (hZ : ∀ a b, a < b → Z b → Z a)
    {a b c : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {Rab Rac Rcb : Prop} [Decidable Rab]
    (hab : Rab ↔ Z a ∧ ¬Z b ∨ (Z a ↔ Z b) ∧ b < a)
    (hac : Rac ↔ Z a ∧ ¬Z c ∨ (Z a ↔ Z c) ∧ c < a)
    (hcb : Rcb ↔ Z c ∧ ¬Z b ∨ (Z c ↔ Z b) ∧ b < c) :
    (if Rab then Rac ∧ Rcb else Rac ∨ Rcb) ↔
      ¬if a < b then a < c ∧ c < b else a < c ∨ c < b := by
  classical
  simp only [hab, hac, hcb]
  rcases ab.lt_or_gt with p | p <;> rcases ac.lt_or_gt with q | q <;>
    rcases bc.lt_or_gt with t | t <;>
    by_cases za : Z a <;> by_cases zb : Z b <;> by_cases zc : Z c <;>
    first
      | exact absurd (hZ _ _ p ‹_›) ‹_›
      | exact absurd (hZ _ _ q ‹_›) ‹_›
      | exact absurd (hZ _ _ t ‹_›) ‹_›
      | exact absurd (p.trans t) q.not_gt
      | exact absurd (t.trans p) q.not_gt
      | simp [p, q, t, p.not_gt, q.not_gt, t.not_gt, za, zb, zc]

/-- The number of the side of a reflected key. -/
theorem two_mul_reflect {p : ℕ} (h : p < 3) (c : Bool) :
    2 * ((3 - (p + if c then 1 else 0) % 3) % 3) + c.toNat = (6 - (2 * p + c.toNat)) % 6 := by
  cases c <;> simp <;> omega

/-- At a reflected vertex an arc becomes the opposite arc; elsewhere it is kept. -/
theorem arcPosition_point_lt_iff (hΓ : Γ.IsTrivalent) {x w z : Γ.SidePoint mid k}
    (hw : Γ.vert w.1 = Γ.vert x.1) (hz : Γ.vert z.1 = Γ.vert x.1) (sw : w.2.2.1 = x.2.2.1)
    (sz : z.2.2.1 = x.2.2.1) (nx : z ≠ x) (nw : z ≠ w) (hne : w ≠ x) :
    arcPosition (point Γ σ mid k x) (point Γ σ mid k z) <
        arcPosition (point Γ σ mid k x) (point Γ σ mid k w) ↔
      (arcPosition x z < arcPosition x w ↔ σ (Γ.vert x.1) = false) := by
  classical
  choose r hr using fun v => Γ.vert_surjective v
  have inj := (point Γ σ mid k).injective
  rw [arcPosition_lt_iff_hexagonKey hΓ hr hw hz sw sz nx nw hne,
    arcPosition_lt_iff_hexagonKey (isTrivalent_map Γ σ hΓ) (r := r) hr
      ((vert_point w).trans (hw.trans (vert_point x).symm))
      ((vert_point z).trans (hz.trans (vert_point x).symm)) sw sz (inj.ne nx) (inj.ne nw)
      (inj.ne hne),
    hexagonKey_point σ hΓ hr, hexagonKey_point σ hΓ hr, hexagonKey_point σ hΓ hr, hw, hz]
  unfold hexagonKey
  have kx : cutPosition Γ r x.1 < 3 := by unfold cutPosition; split_ifs <;> omega
  have kw : cutPosition Γ r w.1 < 3 := by unfold cutPosition; split_ifs <;> omega
  have kz : cutPosition Γ r z.1 < 3 := by unfold cutPosition; split_ifs <;> omega
  cases hs : σ (Γ.vert x.1)
  · simp [flipNum]
  simp only [if_true, key_lt_iff, two_mul_reflect kx, two_mul_reflect kw, two_mul_reflect kz]
  have same : ∀ a b : Γ.SidePoint mid k, Γ.vert b.1 = Γ.vert a.1 → b.2.2.1 = a.2.2.1 → a ≠ b →
      2 * cutPosition Γ r a.1 + a.2.1.toNat = 2 * cutPosition Γ r b.1 + b.2.1.toNat →
      Γ.sidePoints mid k a.1 a.2.1 a.2.2.1 = Γ.sidePoints mid k b.1 b.2.1 b.2.2.1 ∧
        (a.2.2.2 : ℕ) ≠ b.2.2.2 := by
    intro a b hv ht hab e
    have hc : a.2.1 = b.2.1 := by
      revert e; cases a.2.1 <;> cases b.2.1 <;> simp <;> omega
    have hd := cutPosition_injective hΓ hr hv (by rw [hc] at e; omega)
    refine ⟨?_, fun h => hab (sidePoint_ext hd hc ht.symm h)⟩
    obtain ⟨da, ca, ta, ia⟩ := a
    obtain ⟨db, cb, tb, ib⟩ := b
    dsimp only at hd hc ht ⊢
    subst hd hc ht
    rfl
  have xw := imp_iff_not_or.1 (same x w hw sw hne.symm)
  have xz := imp_iff_not_or.1 (same x z hz sz nx.symm)
  have wz := imp_iff_not_or.1 (same w z (hz.trans hw.symm) (sz.trans sw.symm) nw.symm)
  have ix := x.2.2.2.isLt
  have iw := w.2.2.2.isLt
  have iz := z.2.2.2.isLt
  have bx := Bool.toNat_le x.2.1
  have bw := Bool.toNat_le w.2.1
  have bz := Bool.toNat_le z.2.1
  unfold flipNum
  simp only [if_true, Bool.true_eq_false, iff_false]
  have la : 2 * cutPosition Γ r x.1 + x.2.1.toNat < 6 := by omega
  have lb : 2 * cutPosition Γ r w.1 + w.2.1.toNat < 6 := by omega
  have lc : 2 * cutPosition Γ r z.1 + z.2.1.toNat < 6 := by omega
  generalize 2 * cutPosition Γ r x.1 + x.2.1.toNat = a, 2 * cutPosition Γ r w.1 + w.2.1.toNat = b,
    2 * cutPosition Γ r z.1 + z.2.1.toNat = c at *
  have key := @arc_reverse (ℕ ×ₗ ℕ) _ (fun u => (ofLex u).1 = 0)
    (fun u v h hv => by
      rcases Prod.Lex.toLex_lt_toLex.1 (show toLex (ofLex u) < toLex (ofLex v) from h)
        with h | h <;>
        omega)
    (toLex (a, (x.2.2.2 : ℕ))) (toLex (b, (w.2.2.2 : ℕ))) (toLex (c, (z.2.2.2 : ℕ)))
  simp only [ne_eq, toLex_inj, Prod.mk.injEq, Prod.Lex.toLex_lt_toLex, ofLex_toLex] at key
  exact key (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

variable {P : Type*} (L : PlaquetteCurves Γ P) (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))

include hσ in
/-- Reflection conjugates the steps along the curves. -/
theorem semiconj_next :
    Function.Semiconj (point Γ σ L.mid L.corner) (fun x => joinPoint (L.chord x))
      fun y => joinPoint ((point Γ σ L.mid L.corner).permCongr L.chord y) := fun x => by
  simp [Equiv.permCongr_apply, point_joinPoint hσ]

/-- The start of a curve of the reflected map: in a reflected component the curve leaves the
start for the other hexagon at the same point of the edge. -/
def turnStart (p : P) : Γ.SidePoint L.mid L.corner :=
  if σ (Γ.vert (L.start p).1) then joinPoint (L.start p) else L.start p

/-- Run backwards from the other side of its start, a curve enters exactly where it left. -/
theorem exists_iterate_join_start_iff (p : P) (x : Γ.SidePoint L.mid L.corner) :
    (∃ n, L.next^[n] (joinPoint (L.start p)) = x) ↔
      EntersAt L.chord joinPoint L.start p (L.chord x) := by
  have h := L.isCurveFamily
  constructor
  · rintro ⟨n, rfl⟩
    induction n with
    | zero =>
      change EntersAt L.chord joinPoint L.start p (L.chord (joinPoint (L.start p)))
      rw [← h.entersAt_join_iff, joinPoint_joinPoint]
      exact IsCurveFamily.entersAt_start p
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change EntersAt L.chord joinPoint L.start p (L.chord (joinPoint (L.chord _)))
      rw [← h.entersAt_join_iff, joinPoint_joinPoint]
      exact ih
  · intro hx
    have back : ∀ y, (∃ n, L.next^[n] (joinPoint (L.start p)) = L.next y) →
        ∃ n, L.next^[n] (joinPoint (L.start p)) = y := by
      rintro y ⟨n, hn⟩
      have hinj : Function.Injective L.next := h.next_injective
      have hper := Function.minimalPeriod_pos_of_mem_periodicPts
        (hinj.mem_periodicPts (joinPoint (L.start p)))
      refine ⟨n + (Function.minimalPeriod L.next (joinPoint (L.start p)) - 1), hinj ?_⟩
      rw [← Function.iterate_succ_apply' L.next,
        show (n + (Function.minimalPeriod L.next (joinPoint (L.start p)) - 1)).succ =
          n + Function.minimalPeriod L.next (joinPoint (L.start p)) by omega,
        Function.iterate_add_apply, Function.iterate_minimalPeriod, hn]
    obtain ⟨n, hn⟩ := hx
    induction n generalizing x with
    | zero =>
      refine back x ⟨0, ?_⟩
      change joinPoint (L.start p) = joinPoint (L.chord x)
      rw [← hn]
      rfl
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih (L.chord ((fun y => joinPoint (L.chord y))^[n] (L.start p)))
        (L.chord_chord _).symm
      rw [Function.iterate_succ_apply'] at hn
      refine back x ⟨m, hm.trans ?_⟩
      change L.chord _ = joinPoint (L.chord x)
      rw [← hn]
      exact (joinPoint_joinPoint _).symm

/-- The points from the turned start are the entries, or the exits, of the curve. -/
theorem exists_iterate_turnStart_iff (p : P) (x : Γ.SidePoint L.mid L.corner) :
    (∃ n, L.next^[n] (turnStart σ L p) = x) ↔ EntersAt L.chord joinPoint L.start p
      (if σ (Γ.vert (L.start p).1) then L.chord x else x) := by
  unfold turnStart
  split_ifs with hs
  · exact exists_iterate_join_start_iff L p x
  · rfl

/-- The curves on the reflected map: the points are moved by `point`; a curve is run backwards
where it is reflected and forwards elsewhere. -/
@[reducible] def curves : PlaquetteCurves (map Γ σ) P where
  trivalent := isTrivalent_map Γ σ L.trivalent
  mid := L.mid
  corner := corner Γ σ L.corner
  chord := (point Γ σ L.mid L.corner).permCongr L.chord
  start p := point Γ σ L.mid L.corner (turnStart σ L p)
  chord_chord y := by simp [Equiv.permCongr_apply, L.chord_chord]
  chord_ne y := by
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    simp [Equiv.permCongr_apply, L.chord_ne]
  chord_vert y := by
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    simp [Equiv.permCongr_apply, vert_point, L.chord_vert]
  chord_sheet y := by
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact L.chord_sheet x
  noncrossing y y' hv hs hne := by
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    obtain ⟨z, rfl⟩ := (point Γ σ L.mid L.corner).surjective y'
    simp only [vert_point, point_sheet, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hv hs ⊢
    intro h
    have nzx : z ≠ x := fun e => hne (e ▸ rfl)
    have nzw : z ≠ L.chord x := fun e => lt_irrefl _ (e ▸ h)
    have ncx : L.chord z ≠ x := fun e => nzw (by rw [← e, L.chord_chord])
    have ncw : L.chord z ≠ L.chord x := fun e => nzx (L.chord.injective e)
    have hv' : Γ.vert (L.chord z).1 = Γ.vert x.1 := (L.chord_vert z).trans hv
    have hs' : (L.chord z).2.2.1 = x.2.2.1 := (L.chord_sheet z).trans hs
    rw [arcPosition_point_lt_iff σ L.trivalent (L.chord_vert x) hv (L.chord_sheet x) hs nzx nzw
      (L.chord_ne x)] at h
    rw [arcPosition_point_lt_iff σ L.trivalent (L.chord_vert x) hv' (L.chord_sheet x) hs' ncx ncw
      (L.chord_ne x), ← h]
    refine ⟨fun e => ?_, L.noncrossing x z hv hs nzx⟩
    have := L.noncrossing x (L.chord z) hv' hs' ncx e
    rwa [L.chord_chord] at this
  start_mid p := by
    change (turnStart σ L p).2.1 = false
    rcases Bool.eq_false_or_eq_true (σ (Γ.vert (L.start p).1)) with h | h
    · rw [show turnStart σ L p = joinPoint (L.start p) from if_pos h]
      exact (joinPoint_side _).trans (L.start_mid p)
    · rw [show turnStart σ L p = L.start p from if_neg (by simp [h])]
      exact L.start_mid p
  cover y := by
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    have hn := fun n q => (((semiconj_next σ L hσ).iterate_right n).eq (turnStart σ L q)).symm
    have hiff : ∀ q, (∃ n, L.next^[n] (turnStart σ L q) = x ∨
        L.next^[n] (turnStart σ L q) = L.chord x) ↔
        ∃ n, L.next^[n] (L.start q) = x ∨ L.next^[n] (L.start q) = L.chord x := fun q => by
      rw [exists_or, exists_iterate_turnStart_iff, exists_iterate_turnStart_iff, exists_or]
      split_ifs
      · rw [L.chord_chord]
        exact or_comm
      · rfl
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hn ⊢
    simp only [hn, (point Γ σ L.mid L.corner).injective.eq_iff]
    exact (existsUnique_congr hiff).2 (L.cover x)

/-- The chords of the reflected curves. -/
theorem curves_chord (x : Γ.SidePoint L.mid L.corner) :
    (curves σ L hσ).chord (point Γ σ L.mid L.corner x) =
      point Γ σ L.mid L.corner (L.chord x) := by
  change (point Γ σ L.mid L.corner).permCongr L.chord _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- The next point of a reflected curve. -/
theorem curves_next (x : Γ.SidePoint L.mid L.corner) :
    (curves σ L hσ).next (point Γ σ L.mid L.corner x) = point Γ σ L.mid L.corner (L.next x) :=
  (semiconj_next σ L hσ x).symm

/-- The points of a reflected loop: the images of the entries of the curve where it is not
reflected, and of its exits where it is. -/
theorem point_mem_loop_curves_iff (p : P) (x : Γ.SidePoint L.mid L.corner) :
    point Γ σ L.mid L.corner x ∈ (curves σ L hσ).loop p ↔
      (if σ (Γ.vert (L.start p).1) then L.chord x else x) ∈ L.loop p := by
  rw [← PlaquetteCurves.entersAt_iff_mem_loop, ← L.entersAt_iff_mem_loop,
    ← exists_iterate_turnStart_iff σ L p x]
  refine exists_congr fun n => ?_
  change (curves σ L hσ).next^[n] (point Γ σ L.mid L.corner (turnStart σ L p)) = _ ↔ _
  have h : Function.Semiconj (point Γ σ L.mid L.corner) L.next (curves σ L hσ).next :=
    fun x => (curves_next σ L hσ x).symm
  rw [← (h.iterate_right n).eq, (point Γ σ L.mid L.corner).injective.eq_iff]

end LatticeConjectures.Reflection
