import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Trace
import Canon.Published2.Mosaic.Toroidal

/-!
# Mosaics on the torus

The mosaics of `Canon.Skein.Torus.Mosaic N`, which the proofs use, are the official knot mosaics
`Published2.Mosaic.Toroidal N N` with as many rows as columns. The tiles, their smoothings and the
components of the link that a mosaic draws correspond.

## Main results

* `Published2.Links.ToroidalMosaic.tileEquiv`: the tiles, with the same connections by
  `exit_tileEquiv`.
* `Published2.Links.ToroidalMosaic.mosaicEquiv`: the mosaics.
* `Published2.Links.ToroidalMosaic.mosaicEquiv_smooth`: the smoothings of a crossing.
* `Published2.Links.ToroidalMosaic.componentSetoid_iff`: the same ends lie on one strand.
* `Published2.Links.ToroidalMosaic.numComponents_mosaicEquiv`: the number of components.
-/

namespace Published2.Links.ToroidalMosaic

open Canon.Skein.Torus (Side)
open Canon.Skein.Torus.Mosaic (cell cellHom)

/-- The number of a side of a tile, counterclockwise from the right. -/
def sideEquiv : Side ≃ Fin 4 where
  toFun a := bif a.1 then (bif a.2 then 3 else 1) else bif a.2 then 2 else 0
  invFun := ![(false, false), (true, false), (false, true), (true, true)]
  left_inv := by decide
  right_inv := by decide

/-- The same drawing on a tile. -/
def tileEquiv : Canon.Skein.Torus.Tile ≃ Published2.Mosaic.Tile where
  toFun
    | .empty => .blank
    | .straight false => .horizontal
    | .straight true => .vertical
    | .corner false false => .rightTop
    | .corner false true => .bottomRight
    | .corner true false => .topLeft
    | .corner true true => .leftBottom
    | .cross false => .horizontalOver
    | .cross true => .verticalOver
    | .turns false => .leftBottomRightTop
    | .turns true => .topLeftBottomRight
  invFun
    | .blank => .empty
    | .horizontal => .straight false
    | .vertical => .straight true
    | .rightTop => .corner false false
    | .bottomRight => .corner false true
    | .topLeft => .corner true false
    | .leftBottom => .corner true true
    | .horizontalOver => .cross false
    | .verticalOver => .cross true
    | .leftBottomRightTop => .turns false
    | .topLeftBottomRight => .turns true
  left_inv t := by
    rcases t with _ | (_ | _) | ⟨_ | _, _ | _⟩ | (_ | _) | (_ | _) <;> rfl
  right_inv t := by cases t <;> rfl

/-- A strand that enters a tile at a side leaves it at the same side in both versions. -/
theorem exit_tileEquiv (t : Canon.Skein.Torus.Tile) (a : Side) :
    (tileEquiv t).exit (sideEquiv a) = (t.partner a).map sideEquiv := by
  obtain ⟨_ | _, _ | _⟩ := a <;>
    rcases t with _ | (_ | _) | ⟨_ | _, _ | _⟩ | (_ | _) | (_ | _) <;> rfl

/-- A strand of a tile ends at the same sides in both versions. -/
theorem exit_eq_none_iff (t : Canon.Skein.Torus.Tile) (a : Side) :
    (tileEquiv t).exit (sideEquiv a) = none ↔ (t.partner a).isSome = false := by
  rw [exit_tileEquiv, Option.map_eq_none_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- Two tiles fit together at a side in both versions. -/
theorem isSome_eq_isSome_iff (t u : Canon.Skein.Torus.Tile) (a b : Side) :
    (t.partner a).isSome = (u.partner b).isSome ↔
      ((tileEquiv t).exit (sideEquiv a) = none ↔ (tileEquiv u).exit (sideEquiv b) = none) := by
  rw [exit_eq_none_iff, exit_eq_none_iff]
  cases (t.partner a).isSome <;> cases (u.partner b).isSome <;> simp

variable {N : ℕ} [NeZero N]

/-- The mosaics on the torus with `N` rows and `N` columns. The proof's mosaics have the cell of the
row `i` and the column `j` at the point `(j, -i)`, as their second coordinate runs upwards. -/
def mosaicEquiv : Canon.Skein.Torus.Mosaic N ≃ Published2.Mosaic.Toroidal N N where
  toFun D :=
    { tile i j := tileEquiv (D.tile (j, -i))
      connected_row i j := by
        have h := (isSome_eq_isSome_iff _ _ _ _).1 (D.matching (j, -i) (false, false))
        simpa [Side.vec, Side.opp, sideEquiv] using h
      connected_column i j := by
        have h := (isSome_eq_isSome_iff _ _ _ _).1 (D.matching (j, -i) (true, true))
        simpa [Side.vec, Side.opp, sideEquiv, add_comm] using h }
  invFun M :=
    { tile v := tileEquiv.symm (M.tile (-v.2) v.1)
      matching v a := by
        rw [isSome_eq_isSome_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        obtain ⟨_ | _, _ | _⟩ := a
        · simpa [Side.vec, Side.opp, sideEquiv, sub_eq_add_neg, add_comm] using
            M.connected_row (-v.2) v.1
        · simpa [Side.vec, Side.opp, sideEquiv, sub_eq_add_neg, add_comm] using
            (M.connected_row (-v.2) (v.1 - 1)).symm
        · simpa [Side.vec, Side.opp, sideEquiv, sub_eq_add_neg, add_comm] using
            (M.connected_column (-v.2 - 1) v.1).symm
        · simpa [Side.vec, Side.opp, sideEquiv, sub_eq_add_neg, add_comm] using
            M.connected_column (-v.2) v.1 }
  left_inv D := by
    ext v : 2
    simp
  right_inv M := by
    cases M
    simp

/-- **Smoothings.** The proof replaces a crossing by one of two pairs of turns; they are the two
official smoothings. -/
theorem mosaicEquiv_smooth (D : Canon.Skein.Torus.Mosaic N) (v : ZMod N × ZMod N) {o : Bool}
    (h : D.tile v = .cross o) (m : Bool) :
    mosaicEquiv (D.smooth v h m) = (mosaicEquiv D).smooth (-v.2) v.1 (o == m) := by
  have ext {M M' : Published2.Mosaic.Toroidal N N} (h : M.tile = M'.tile) : M = M' := by
    cases M; cases M'; congr
  refine ext (funext fun i => funext fun j => ?_)
  by_cases hv : (j, -i) = v
  · subst hv
    change tileEquiv ((D.smooth _ h m).tile (j, -i)) = if i = - -i ∧ j = j then
      (tileEquiv (D.tile (j, -i))).smooth (o == m) else tileEquiv (D.tile (j, -i))
    rw [D.smooth_tile_self h, h, if_pos ⟨(neg_neg i).symm, rfl⟩]
    cases o <;> cases m <;> rfl
  · change tileEquiv ((D.smooth _ h m).tile (j, -i)) = if i = -v.2 ∧ j = v.1 then
      (tileEquiv (D.tile (j, -i))).smooth (o == m) else tileEquiv (D.tile (j, -i))
    rw [D.smooth_tile_of_ne h m hv, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hv (by simp)

/-- The ends of the strands on the tiles, in both versions. -/
def portEquiv (D : Canon.Skein.Torus.Mosaic N) : D.Port ≃ (mosaicEquiv D).ConnectionPoint :=
  Equiv.subtypeEquiv
    { toFun p := (-p.1.2, p.1.1, sideEquiv p.2)
      invFun q := ((q.2.1, -q.1), sideEquiv.symm q.2.2)
      left_inv p := by simp
      right_inv q := by simp } fun p => by
    change _ ↔ (tileEquiv (D.tile (p.1.1, - -p.1.2))).exit (sideEquiv p.2) ≠ none
    rw [neg_neg, Ne, exit_eq_none_iff, Bool.not_eq_false]

theorem portEquiv_val (D : Canon.Skein.Torus.Mosaic N) (x : D.Port) :
    (portEquiv D x).1 = (-x.1.1.2, x.1.1.1, sideEquiv x.1.2) :=
  rfl

/-- The two ends of an arc lie on the same strand. -/
theorem related_rev (D : Canon.Skein.Torus.Mosaic N) (x : D.Port) :
    (mosaicEquiv D).componentSetoid (portEquiv D x) (portEquiv D x.rev) := by
  refine .rel _ _ (Or.inl ⟨rfl, rfl, ?_⟩)
  change (tileEquiv (D.tile (x.1.1.1, - -x.1.1.2))).exit (sideEquiv x.1.2) =
    some (sideEquiv x.exit)
  rw [neg_neg, exit_tileEquiv]
  exact congrArg (Option.map sideEquiv) x.partner_eq

/-- The two sides at which two tiles meet lie on the same strand. -/
theorem related_across (D : Canon.Skein.Torus.Mosaic N) {x y : D.Port}
    (h : y.1 = (x.1.1 + cellHom N x.1.2.vec, x.1.2.opp)) :
    (mosaicEquiv D).componentSetoid (portEquiv D x) (portEquiv D y) := by
  obtain ⟨⟨⟨a, b⟩, s⟩, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  subst h
  obtain ⟨_ | _, _ | _⟩ := s
  · refine .rel _ _ (.inr (.inl ⟨?_, ?_, rfl, rfl⟩)) <;>
      simp [portEquiv_val, cellHom, cell, Side.vec]
  · refine .symm _ _ (.rel _ _ (.inr (.inl ⟨?_, ?_, rfl, rfl⟩))) <;>
      simp [portEquiv_val, cellHom, cell, Side.vec]
  · refine .symm _ _ (.rel _ _ (.inr (.inr ⟨?_, ?_, rfl, rfl⟩))) <;>
      simp [portEquiv_val, cellHom, cell, Side.vec]
  · refine .rel _ _ (.inr (.inr ⟨?_, ?_, rfl, rfl⟩)) <;>
      simp [portEquiv_val, cellHom, cell, Side.vec, add_comm]

/-- Going on along a strand does not leave it. -/
theorem related_step (D : Canon.Skein.Torus.Mosaic N) (x : D.Port) :
    (mosaicEquiv D).componentSetoid (portEquiv D x) (portEquiv D (D.step x)) :=
  (mosaicEquiv D).componentSetoid.trans' (related_rev D x) (related_across D rfl)

omit [NeZero N] in
/-- The next end along a strand is across the side at which the strand leaves the tile. -/
theorem eq_step_rev (D : Canon.Skein.Torus.Mosaic N) {x y : D.Port}
    (h : y.1 = (x.1.1 + cellHom N x.1.2.vec, x.1.2.opp)) :
    y = D.step x.rev := by
  refine Subtype.ext (h.trans ?_)
  change _ = (x.1.1 + cellHom N x.rev.exit.vec, x.rev.exit.opp)
  rw [x.exit_rev]

/-- **Strands.** Two ends lie on the same strand in one version exactly if they do in the other. -/
theorem componentSetoid_iff (D : Canon.Skein.Torus.Mosaic N) (x y : D.Port) :
    (mosaicEquiv D).componentSetoid (portEquiv D x) (portEquiv D y) ↔ D.componentSetoid x y := by
  set s := (mosaicEquiv D).componentSetoid.comap (portEquiv D) with hs
  have hstep (k : ℤ) (x : D.Port) : s x ((D.step ^ k) x) := by
    induction k using Int.induction_on with
    | zero => exact s.refl' x
    | succ k ih =>
      rw [add_comm, zpow_one_add]
      exact s.trans' ih (related_step D _)
    | pred k ih =>
      refine s.trans' ih (s.symm' ?_)
      have h := related_step D ((D.step ^ (-(k : ℤ) - 1)) x)
      rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-k - 1) = -k by ring] at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle : (mosaicEquiv D).componentSetoid ≤ D.componentSetoid.comap (portEquiv D).symm := by
      refine Setoid.eqvGen_le fun p q h => ?_
      obtain ⟨x, rfl⟩ := (portEquiv D).surjective p
      obtain ⟨y, rfl⟩ := (portEquiv D).surjective q
      rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rw [portEquiv_val, portEquiv_val] at h
      obtain ⟨⟨⟨a, b⟩, s⟩, hx⟩ := x
      obtain ⟨⟨⟨a', b'⟩, s'⟩, hy⟩ := y
      simp only [neg_inj] at h
      rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h₁, h₂⟩ | ⟨h, rfl, h₁, h₂⟩
      · refine .inr ⟨0, Subtype.ext (Prod.ext rfl ?_)⟩
        change (tileEquiv (D.tile (a', - -b'))).exit (sideEquiv s) = some (sideEquiv s') at h
        rw [neg_neg, exit_tileEquiv] at h
        obtain ⟨c, hc, hc'⟩ := Option.map_eq_some_iff.1 h
        exact (Canon.Skein.Torus.Entry.exit_eq hc).trans (sideEquiv.injective hc')
      · obtain rfl := (Equiv.eq_symm_apply sideEquiv).2 h₁
        obtain rfl := (Equiv.eq_symm_apply sideEquiv).2 h₂
        refine .inr ⟨1, (eq_step_rev D (Prod.ext (Prod.ext ?_ ?_) rfl)).symm⟩ <;>
          simp [cellHom, cell, Side.vec, sideEquiv]
      · obtain rfl := (Equiv.eq_symm_apply sideEquiv).2 h₁
        obtain rfl := (Equiv.eq_symm_apply sideEquiv).2 h₂
        obtain rfl : b' = b - 1 := by linear_combination -h
        refine .inr ⟨1, (eq_step_rev D (Prod.ext (Prod.ext ?_ ?_) rfl)).symm⟩ <;>
          simp [cellHom, cell, Side.vec, sideEquiv, sub_eq_add_neg]
    simpa [Setoid.comap_rel] using hle h
  · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hstep k x
    · exact s.trans' (related_rev D x) (hstep k _)

/-- **Components.** The components of a mosaic are the same in both versions. -/
def componentEquiv (D : Canon.Skein.Torus.Mosaic N) : D.Component ≃ (mosaicEquiv D).Component :=
  Quotient.congr (portEquiv D) fun x y => (componentSetoid_iff D x y).symm

/-- The number of components of a mosaic is the same in both versions. -/
theorem numComponents_mosaicEquiv (D : Canon.Skein.Torus.Mosaic N) :
    (mosaicEquiv D).numComponents = D.numComponents :=
  (Nat.card_congr (componentEquiv D)).symm

end Published2.Links.ToroidalMosaic
