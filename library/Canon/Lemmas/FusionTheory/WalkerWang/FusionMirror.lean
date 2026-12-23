/-
The mirror of the hexagons of a fusion vertex at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionStep
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingChord

/-!
# The mirror of a fusion vertex

The mirror of a fusion vertex keeps the legs and the sheets and reverses the sense of rotation:
the corner after a leg becomes the corner before it, and the order of the points on a side is
reversed. A chord becomes, run backwards, a chord of the splitting vertex with the mirrored steps,
except that the slide at a corner passes from one chord to the next, and chords that do not cross
stay apart in the rank.

## Main definitions

* `FusionTheory.FusionVertex.leg`, `FusionTheory.FusionVertex.mirrorStop`: the mirror of a dart
  and of a point.
* `FusionTheory.FusionVertex.arrival`: the slide that is charged to a point at a corner.

## Main results

* `FusionTheory.FusionVertex.chordSteps_append_arrival`: the steps of a chord and of its mirror.
* `FusionTheory.FusionVertex.noncrossing_mirrorStop`: mirrored chords do not interleave.
-/

namespace FusionTheory

open CombinatorialMapB SplittingVertex

variable {D : Type*} {V E F : Type*} [Fintype D] [DecidableEq D]

namespace FusionVertex

variable (Γ : CombinatorialMapB D V E F) {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The leg of a dart of a fusion vertex with the root `r`. -/
def leg (r d : D) : Leg :=
  if d = r then .root else if d = Γ.rot r then .fst else .snd

/-- The mirror of a point on the boundary of a hexagon. -/
def mirrorStop (r : D) (x : Γ.SidePoint mid corner) : Stop :=
  ⟨leg Γ r (bif x.2.1 then Γ.rot x.1 else x.1), x.2.1, x.2.2.2.rev⟩

/-- The slide at a point on a corner, which the mirror passes to the other chord. -/
def arrival (x : Γ.SidePoint mid corner) : List (D ⊕ (D × Bool × Bool)) :=
  bif x.2.1 then [Sum.inl x.1] else []

variable {Γ}

omit [DecidableEq D] in
/-- A point is given by its dart, side, sheet and index. -/
theorem sidePoint_ext : ∀ {x y : Γ.SidePoint mid corner}, x.1 = y.1 → x.2.1 = y.2.1 →
    x.2.2.1 = y.2.2.1 → (x.2.2.2 : ℕ) = y.2.2.2 → x = y
  | ⟨_, _, _, i⟩, ⟨_, _, _, j⟩, h₁, h₂, h₃, h => by
    subst h₁ h₂ h₃
    obtain rfl : i = j := Fin.ext h
    rfl

variable {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}
  (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
include hΓ hr ho

/-- The steps of a chord at a fusion vertex are those of its mirror, run backwards, with the
slides at the corners charged to the arriving chord. -/
theorem chordSteps_append_arrival {x y : Γ.SidePoint L.mid L.corner}
    (hx : Γ.vert x.1 = Γ.vert r) (hy : Γ.vert y.1 = Γ.vert r)
    (h : (mirrorStop Γ r y).leg = (mirrorStop Γ r x).leg →
      ((mirrorStop Γ r y).corner || (mirrorStop Γ r x).corner) = true) :
    chordSteps Γ b L x y ++ arrival Γ y =
      arrival Γ x ++ (((⟨x.2.2.1, mirrorStop Γ r y, mirrorStop Γ r x, h⟩ : Chord).steps).map
        (mirrorStep Γ r)).reverse := by
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  dsimp only at hx hy
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with rfl | rfl | rfl <;>
    cases cx <;> cases cy <;>
    simp [chordSteps, CombinatorialMapB.legsPassed, Chord.steps, Stop.legsPassed, mirrorStop,
      arrival, leg, n1, n2, n3, n1.symm, n2.symm, n3.symm, hΓ.rot_rot_rot, ho, o1, o2, Leg.next,
      Prod.Lex.toLex_lt_toLex, Fin.val_rev, List.range_succ, pow_succ', Equiv.Perm.mul_apply,
      mirrorStep, dart] at h ⊢
  all_goals try split_ifs
  all_goals first
    | omega
    | simp [hΓ.rot_rot_rot, mirrorStep, dart, Leg.next, List.range_succ, pow_succ',
        Equiv.Perm.mul_apply]
    | exact absurd ‹true < false› (by decide)

omit ho in
/-- The rank of a mirrored point runs clockwise. -/
theorem side_mirrorStop {x : Γ.SidePoint mid corner} (hx : Γ.vert x.1 = Γ.vert r) :
    (mirrorStop Γ r x).side + (2 * (if x.1 = r then 0 else if x.1 = Γ.rot r then 1 else 2) +
      x.2.1.toNat) = 5 := by
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  obtain ⟨dx, cx, tx, ix⟩ := x
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl <;> cases cx <;>
    simp [mirrorStop, leg, Stop.side, n1, n2, n3, hΓ.rot_rot_rot]

omit ho in
/-- The legs passed between two points, in numbers of darts from the root. -/
theorem legsPassed_eq {x y : Γ.SidePoint mid corner} (hx : Γ.vert x.1 = Γ.vert r)
    (hy : Γ.vert y.1 = Γ.vert r) :
    let k := fun d => if d = r then 0 else if d = Γ.rot r then 1 else 2
    CombinatorialMapB.legsPassed x y = if k x.1 = k y.1 then
      (if y.2.1.toNat < x.2.1.toNat ∨ y.2.1.toNat = x.2.1.toNat ∧ (y.2.2.2 : ℕ) < x.2.2.2 then 3
        else 0) else (k y.1 + 3 - k x.1) % 3 := by
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with rfl | rfl | rfl <;>
    simp [CombinatorialMapB.legsPassed, n1, n2, n3, n1.symm, n2.symm, n3.symm, hΓ.rot_rot_rot,
      Prod.Lex.toLex_lt_toLex]
  all_goals cases cx <;> cases cy <;> simp

omit ho in
/-- Between two points counterclockwise is between their mirrors in the rank. -/
theorem arcPosition_lt_iff {x u w : Γ.SidePoint mid corner} (hx : Γ.vert x.1 = Γ.vert r)
    (hu : Γ.vert u.1 = Γ.vert r) (hw : Γ.vert w.1 = Γ.vert r) (sx : x.2.2.1 = w.2.2.1)
    (su : u.2.2.1 = w.2.2.1) (huw : u ≠ w)
    (h : (mirrorStop Γ r x).rank < (mirrorStop Γ r w).rank) :
    arcPosition w u < arcPosition w x ↔
      (mirrorStop Γ r x).rank < (mirrorStop Γ r u).rank ∧
        (mirrorStop Γ r u).rank < (mirrorStop Γ r w).rank := by
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  have hrev : ∀ {a e : Γ.SidePoint mid corner}, Γ.vert a.1 = Γ.vert r → Γ.vert e.1 = Γ.vert r →
      a.2.2.1 = e.2.2.1 → ((mirrorStop Γ r a).rank < (mirrorStop Γ r e).rank ↔
        (mirrorStop Γ r a).side < (mirrorStop Γ r e).side ∨
          (mirrorStop Γ r a).side = (mirrorStop Γ r e).side ∧ (e.2.2.2 : ℕ) < a.2.2.2) := by
    intro a e ha he hs
    simp only [Stop.rank, Prod.Lex.toLex_lt_toLex]
    refine or_congr_right (and_congr_right fun hside => ?_)
    have ka := side_mirrorStop hΓ hr ha
    have ke := side_mirrorStop hΓ hr he
    have hd : a.1 = e.1 ∧ a.2.1 = e.2.1 := by
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq ha with p | p | p <;>
        rcases hΓ.eq_or_eq_or_eq_of_vert_eq he with p' | p' | p' <;>
        cases hc : a.2.1 <;> cases hc' : e.2.1 <;>
        simp [p, p', n1, n2, n3, hc, hc'] at ka ke ⊢ <;> omega
    obtain ⟨da, ca, ta, ia⟩ := a
    obtain ⟨de, ce, te, ie⟩ := e
    obtain ⟨rfl, rfl⟩ := hd
    obtain rfl : ta = te := hs
    simp only [mirrorStop, Fin.val_rev]
    have := ia.isLt
    have := ie.isLt
    omega
  rw [hrev hx hw sx] at h
  rw [hrev hx hu (sx.trans su.symm), hrev hu hw su]
  have kx := side_mirrorStop hΓ hr hx
  have ku := side_mirrorStop hΓ hr hu
  have kw := side_mirrorStop hΓ hr hw
  simp only [arcPosition, legsPassed_eq hΓ hr hw hu, legsPassed_eq hΓ hr hw hx,
    Prod.Lex.toLex_lt_toLex]
  have hB : ∀ p q : Bool, (p < q ↔ p.toNat < q.toNat) ∧ (p = q ↔ p.toNat = q.toNat) := by decide
  simp only [(hB _ _).1, (hB _ _).2]
  have hne : ¬ ((mirrorStop Γ r u).side = (mirrorStop Γ r w).side ∧
      (u.2.2.2 : ℕ) = w.2.2.2) := by
    rintro ⟨e1, e2⟩
    refine huw (sidePoint_ext ?_ ?_ su e2) <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hu with p | p | p <;>
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hw with p' | p' | p' <;>
      cases hc : u.2.1 <;> cases hc' : w.2.1 <;>
      simp [p, p', n1, n2, n3, hc, hc'] at ku kw ⊢ <;> omega
  have lx := x.2.1.toNat_le
  have lu := u.2.1.toNat_le
  have lw := w.2.1.toNat_le
  generalize (if x.1 = r then 0 else if x.1 = Γ.rot r then 1 else 2) = a at *
  generalize (if u.1 = r then 0 else if u.1 = Γ.rot r then 1 else 2) = c at *
  generalize (if w.1 = r then 0 else if w.1 = Γ.rot r then 1 else 2) = d at *
  split_ifs <;> first | omega | (simp; omega)

omit ho in
/-- The mirrors of two chords of one sheet at a fusion vertex do not interleave. -/
theorem noncrossing_mirrorStop {x z : Γ.SidePoint L.mid L.corner} (hx : Γ.vert x.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) (hs : z.2.2.1 = x.2.2.1)
    (h₁ : (mirrorStop Γ r x).rank < (mirrorStop Γ r z).rank)
    (h₂ : (mirrorStop Γ r z).rank < (mirrorStop Γ r (L.chord x)).rank) :
    (mirrorStop Γ r x).rank < (mirrorStop Γ r (L.chord z)).rank ∧
      (mirrorStop Γ r (L.chord z)).rank < (mirrorStop Γ r (L.chord x)).rank := by
  have hw := (L.chord_vert x).trans hx
  have hzw : z ≠ L.chord x := fun e => lt_irrefl _ (e ▸ h₂)
  have hs' : z.2.2.1 = (L.chord x).2.2.1 := hs.trans (L.chord_sheet x).symm
  have hne : L.chord z ≠ L.chord x := fun e => lt_irrefl _ (L.chord.injective e ▸ h₁)
  have h := L.noncrossing (L.chord x) z (hz.trans hw.symm) hs' hzw
  rw [L.chord_chord] at h
  exact (arcPosition_lt_iff hΓ hr hx ((L.chord_vert z).trans hz) hw (L.chord_sheet x).symm
    ((L.chord_sheet z).trans hs') hne (h₁.trans h₂)).1
    (h ((arcPosition_lt_iff hΓ hr hx hz hw (L.chord_sheet x).symm hs' hzw (h₁.trans h₂)).2
      ⟨h₁, h₂⟩))

end FusionVertex

end FusionTheory
