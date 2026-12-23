/-
The drawing of a cable as grids whose sides are joined by bands.
-/
import Canon.Lemmas.Khovanov.CableBound.Drawing
import Canon.Lemmas.Khovanov.CableBound.GridWord
import Canon.Lemmas.Khovanov.CableBound.PDBridge
import Canon.Lemmas.Diagram.Cable
import Mathlib.Tactic.IntervalCases

/-!
# Cables as grids

The crossings of a code are numbered and at each a dart at the top left is chosen; in a word for
the cable every crossing becomes a grid, its sides numbered `0, 1, 2, 3` from the one at the top
left, counterclockwise, and on a side `(k, j)` the lanes are counted from the corner that it
shares with the side to which the smoothing `0` joins it.  If the readings of a word are the names
along the strands of the grids that agree along the bands between the sides, then the cube of
circles of the darts that enter their crossings is drawn by the word.

## Main definitions and results

* `KhovanovB.PlatWord.lab`, `KhovanovB.PlatWord.Glue`: the names at the darts of the grids and
  the agreement along the bands.
* `KhovanovB.CableDrawing.Sides`: a code with the sides of its grids.
* `KhovanovB.CableDrawing.Sides.points`: the points of its cables.
* `KhovanovB.CableDrawing.Sides.draws`: the cube of the points is drawn by the word.
* `KhovanovB.CableDrawing.Sides.loops_cable`: the cables have no component without crossings.
-/

namespace KhovanovB

namespace PlatWord

variable {β : Type*}

/-- The name at the dart in the lane `r` of a side of a grid, with `s` crossings before the
side. -/
def lab (n : ℕ) (U V : ℕ → ℕ → ℕ → β) : ℕ × ℕ → ℕ → ℕ → β
  | (k, 0), r, s => U k (n - 1 - r) s
  | (k, 1), r, s => V k r (n - s)
  | (k, 2), r, s => U k r (n - s)
  | (k, _), r, s => V k (n - 1 - r) s

/-- The names on a side of a grid, counted along the band from the same side of its direction;
`odd` says which grids start in an odd band. -/
def bandAt (odd : ℕ → Bool) (n : ℕ) (U V : ℕ → ℕ → ℕ → β) (q : ℕ × ℕ) (p : ℕ) : β :=
  lab n U V q (if odd q.1 then n - 1 - p else p) 0

/-- The names agree along every band of the list. -/
def Glue (odd : ℕ → Bool) (links : List ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) (U V : ℕ → ℕ → ℕ → β) :
    Prop :=
  ∀ q ∈ links, ∀ p < n, bandAt odd n U V q.1 p = bandAt odd n U V q.2 p

/-- The crossings of `m` grids. -/
def gridsCode (odd : ℕ → Bool) (m n : ℕ) (U V : ℕ → ℕ → ℕ → β) : Multiset (Quad β) :=
  ∑ k ∈ Finset.range m, gridCode (odd k && n.bodd) n n (U k) (V k)

theorem lab_opp {n k j r s : ℕ} (hj : j < 4) (hr : r < n) (hs : s < n)
    (U V : ℕ → ℕ → ℕ → β) :
    lab n U V (k, (j + 2) % 4) (n - 1 - r) (n - s) = lab n U V (k, j) r s := by
  interval_cases j <;> simp [lab, show n - 1 - (n - 1 - r) = r by omega,
    show n - (n - s) = s by omega]

end PlatWord

namespace CableDrawing

open Diagram PlatWord Function
open StateCircles (Cable.pairA Cable.pairB)

/-- The number of a dart's crossing and the number of its side, counted from the dart `t`. -/
def sideFrom {K : PD} (t : K.Crossing → ZMod 4) (d : K.Dart) : ℕ × ℕ :=
  (d.1.val, (d.2 - t d.1).val)

/-- A code with the sides of the grids of its cables: which grids start in an odd band, the dart
at the top left of every crossing and the bands between the sides. -/
structure Sides (K : PD) where
  /-- Whether the grid with this number starts in an odd band. -/
  odd : ℕ → Bool
  /-- The number of the dart at the top left of a crossing. -/
  topLeft : K.Crossing → ZMod 4
  /-- The bands between the sides of the grids. -/
  links : List ((ℕ × ℕ) × (ℕ × ℕ))
  /-- There is a crossing. -/
  pos : 0 < K.numCrossings
  /-- Every component has a crossing. -/
  loops_eq : K.loops = 0
  /-- The strand at the top left passes under. -/
  isOver_topLeft : ∀ c, K.isOver (c, topLeft c) = false
  /-- The bands keep their directions along the arcs. -/
  odd_edge : ∀ d : K.Dart, (odd d.1 == odd (K.edge d).1) = (K.isOver d != K.isOver (K.edge d))
  /-- Every arc is a band. -/
  side_edge : ∀ d, (sideFrom topLeft d, sideFrom topLeft (K.edge d)) ∈ links ∨
    (sideFrom topLeft (K.edge d), sideFrom topLeft d) ∈ links
  /-- Every band is an arc. -/
  links_edge : ∀ q ∈ links, ∃ d, sideFrom topLeft d = q.1 ∧ sideFrom topLeft (K.edge d) = q.2

variable {n : ℕ} {K : PD}

namespace Sides

variable (S : Sides K)

/-- The side of a grid at a dart, as in the word. -/
def side (d : K.Dart) : ℕ × ℕ := sideFrom S.topLeft d

include S in
/-- The cable has no component without crossings. -/
theorem loops_cable (n : ℕ) : (K.cable fun _ => n).loops = 0 := by
  rw [K.loops_cable_const n, S.loops_eq, mul_zero]

/-- The crossing with a number. -/
def crossingNo (k : ℕ) : K.Crossing := ⟨k % K.numCrossings, Nat.mod_lt k S.pos⟩

/-- The dart at a side. -/
def dartOf (q : ℕ × ℕ) : K.Dart := (S.crossingNo q.1, S.topLeft (S.crossingNo q.1) + q.2)

theorem side_dartOf {k : ℕ} (hk : k < K.numCrossings) {j : ℕ} (hj : j < 4) :
    S.side (S.dartOf (k, j)) = (k, j) := by
  simp [side, sideFrom, dartOf, crossingNo, Nat.mod_eq_of_lt hk, ZMod.val_natCast,
    Nat.mod_eq_of_lt hj]

theorem dartOf_side (d : K.Dart) : S.dartOf (S.side d) = d := by
  obtain ⟨c, i⟩ := d
  have hc : S.crossingNo c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
  refine Prod.ext hc ?_
  show S.topLeft (S.crossingNo c.val) + ((i - S.topLeft c).val : ZMod 4) = i
  rw [hc, ZMod.natCast_zmod_val, add_sub_cancel]

theorem side_lt (d : K.Dart) : (S.side d).1 < K.numCrossings ∧ (S.side d).2 < 4 :=
  ⟨d.1.isLt, ZMod.val_lt (n := 4) (d.2 - S.topLeft d.1)⟩

theorem side_opp (d : K.Dart) :
    S.side (K.opp d) = ((S.side d).1, ((S.side d).2 + 2) % 4) := by
  have key : ∀ i t : ZMod 4, (i + 2 - t).val = ((i - t).val + 2) % 4 := by decide
  exact congrArg (Prod.mk d.1.val) (key _ _)

theorem isOver_dartOf (k : ℕ) : K.isOver (S.dartOf (k, 0)) = false := by
  simpa [dartOf] using S.isOver_topLeft (S.crossingNo k)

theorem side_smooth_dartOf (k : ℕ) :
    K.smooth (fun _ => false) (S.dartOf (k, 0)) = S.dartOf (k, 1) ∧
    K.smooth (fun _ => true) (S.dartOf (k, 0)) = S.dartOf (k, 3) ∧
    K.smooth (fun _ => false) (K.smooth (fun _ => true) (S.dartOf (k, 0))) = S.dartOf (k, 2) := by
  have h4 : ∀ t : ZMod 4, t - 1 = t + ((3 : ℕ) : ZMod 4) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [PD.smooth, if_pos (S.isOver_dartOf k)]
    simp [dartOf]
  · rw [PD.smooth, if_neg (by simp [S.isOver_dartOf k])]
    simp [dartOf, h4]
  · rw [K.smooth_false_smooth_true]
    simp [PD.opp, dartOf]

theorem exists_dart_of_link {q : (ℕ × ℕ) × (ℕ × ℕ)} (hq : q ∈ S.links) :
    S.side (K.edge (S.dartOf q.1)) = q.2 ∧ S.side (S.dartOf q.1) = q.1 := by
  obtain ⟨d, h1, h2⟩ := S.links_edge q hq
  rw [← h1, show sideFrom S.topLeft d = S.side d from rfl, S.dartOf_side]
  exact ⟨h2, rfl⟩

end Sides

/-- The coordinates of the darts of a cable. -/
noncomputable def coord (x : (K.cable fun _ => n).Dart) : K.Dart × Fin n × Fin n := K.cableEquiv n x

theorem bodd_rev {r : ℕ} (h : r < n) : (n - 1 - r).bodd = !(n.bodd ^^ r.bodd) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = r + t + 1 := ⟨n - r - 1, by omega⟩
  rw [show r + t + 1 - 1 - r = t by omega, Nat.bodd_succ, Nat.bodd_add]
  cases r.bodd <;> cases t.bodd <;> rfl

theorem isOver_smooth (s : K.State) (d : K.Dart) :
    K.isOver (K.smooth s d) = !K.isOver d := by
  unfold PD.smooth
  split
  · exact K.isOver_rot d.1 d.2
  · exact K.isOver_sub_one d.1 d.2

theorem smooth_fst (D : PD) (s : D.State) (d : D.Dart) : (D.smooth s d).1 = d.1 := by
  unfold PD.smooth
  split <;> rfl

theorem coord_smooth_false (x : (K.cable fun _ => n).Dart) :
    coord ((K.cable fun _ => n).smooth (fun _ => false) x) =
      Cable.pairA (K.smooth fun _ => false) n (coord x) :=
  K.cableEquiv_smooth_false n x

theorem coord_smooth_true (x : (K.cable fun _ => n).Dart) :
    coord ((K.cable fun _ => n).smooth (fun _ => true) x) =
      Cable.pairB (K.smooth fun _ => true) n (coord x) :=
  K.cableEquiv_smooth_true n x

/-- The arcs between two grids, in coordinates. -/
theorem coord_edge_of_eq_zero (x : (K.cable fun _ => n).Dart) (h : ((coord x).2.2 : ℕ) = 0) :
    coord ((K.cable fun _ => n).edge x) = (K.edge (coord x).1,
      (if K.isOver (coord x).1 = K.isOver (K.edge (coord x).1) then
        (coord x).2.1.rev else (coord x).2.1), (coord x).2.2) := by
  rw [show coord ((K.cable fun _ => n).edge x) = _ from K.cableEquiv_edge n x,
    StateCircles.Cable.edge]
  refine (dif_pos h).trans ?_
  unfold StateCircles.Cable.flip coord
  congr 2
  simp

/-- The arcs inside a grid, in coordinates. -/
theorem coord_edge_of_ne_zero (x : (K.cable fun _ => n).Dart) (h : ((coord x).2.2 : ℕ) ≠ 0) :
    (coord ((K.cable fun _ => n).edge x)).1 = K.opp (coord x).1 ∧
      ((coord ((K.cable fun _ => n).edge x)).2.1 : ℕ) = n - 1 - (coord x).2.1 ∧
      ((coord ((K.cable fun _ => n).edge x)).2.2 : ℕ) = n - (coord x).2.2 := by
  rw [show coord ((K.cable fun _ => n).edge x) = _ from K.cableEquiv_edge n x,
    StateCircles.Cable.edge]
  unfold coord at h ⊢
  rw [dif_neg h]
  refine ⟨K.smooth_false_smooth_true _, ?_, rfl⟩
  show (((K.cableEquiv n x).2.1.rev : Fin n) : ℕ) = _
  rw [Fin.val_rev]
  omega

theorem isOver_opp (d : K.Dart) : K.isOver (K.opp d) = K.isOver d := by
  rw [← K.smooth_false_smooth_true, isOver_smooth, isOver_smooth, Bool.not_not]

/-- An arc between two bands keeps the lanes counted from the same side of its direction. -/
theorem lane_edge {σ σ' o o' : Bool} (h : (σ == σ') = (o != o')) {p : ℕ} (hp : p < n) :
    (if o = o' then n - ((if σ then n - 1 - p else p) + 1) else if σ then n - 1 - p else p) =
      if σ' then n - 1 - p else p := by
  cases σ <;> cases σ' <;> cases o <;> cases o' <;> simp at h ⊢ <;> omega

theorem fst_ne_opp (x : K.Dart) : x ≠ K.opp x := fun h => by
  have : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  exact this x.2 (congrArg Prod.snd h)

/-- Every point is a mark of the cube of circles. -/
theorem exists_mark_ofPoints {D : PD} {α : Type} [Fintype α] [DecidableEq α]
    (Q : ColourCycle.Points D α) (x : α) : ∃ d, (PermCube.ofPoints Q).mark d = x := by
  rcases Q.eq_a_or_eq_b (x := x) rfl with e | e
  · exact ⟨((Q.ι x).1, false), e.symm⟩
  · exact ⟨((Q.ι x).1, true), e.symm⟩

/-- The crossing of the cube at two points on opposite darts. -/
theorem quad_ofPoints {D : PD} {α : Type} [Fintype α] [DecidableEq α]
    (Q : ColourCycle.Points D α) {c : D.Crossing} {x y : α} (hx : (Q.ι x).1 = c)
    (hy : Q.ι y = D.opp (Q.ι x)) :
    (PermCube.ofPoints Q).quad c =
      s((x, Q.perm (fun _ => false) x), (y, Q.perm (fun _ => false) y)) := by
  have hne : x ≠ y := fun e => fst_ne_opp (Q.ι x) ((congrArg Q.ι e).trans hy)
  have hyc : (Q.ι y).1 = c := by rw [hy]; exact hx
  rcases Q.eq_a_or_eq_b hx with rfl | rfl <;> rcases Q.eq_a_or_eq_b hyc with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

theorem eq_of_fst_eq (x z : (K.cable fun _ => n).Dart) (h : z.1 = x.1) :
    z = x ∨ z = (K.cable fun _ => n).smooth (fun _ => false) x ∨
      z = (K.cable fun _ => n).smooth (fun _ => true) x ∨
      z = (K.cable fun _ => n).opp x := by
  obtain ⟨c, i⟩ := x
  obtain ⟨c', j⟩ := z
  obtain rfl : c' = c := h
  unfold PD.smooth PD.opp
  have h4 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 := by decide
  rcases h4 i j with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · cases (K.cable fun _ => n).isOver (c', i) <;> simp
  · cases (K.cable fun _ => n).isOver (c', i) <;> simp
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The dart with given coordinates. -/
noncomputable def dartAt (hn : 0 < n) (d : K.Dart) (r s : ℕ) : (K.cable fun _ => n).Dart :=
  (K.cableEquiv n).symm (d, ⟨r % n, Nat.mod_lt _ hn⟩, ⟨s % n, Nat.mod_lt _ hn⟩)

theorem coord_dartAt (hn : 0 < n) {d : K.Dart} {r s : ℕ} (hr : r < n) (hs : s < n) :
    coord (dartAt hn d r s) = (d, ⟨r, hr⟩, ⟨s, hs⟩) := by
  rw [coord, dartAt, Equiv.apply_symm_apply]
  simp [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs]

theorem dartAt_coord (hn : 0 < n) (x : (K.cable fun _ => n).Dart) :
    dartAt hn (coord x).1 (coord x).2.1 (coord x).2.2 = x := by
  rw [dartAt]
  simp [Nat.mod_eq_of_lt, coord]

namespace Sides

variable (S : Sides K)

/-- Whether a dart enters its crossing. -/
noncomputable def enters (x : (K.cable fun _ => n).Dart) : Bool :=
  !((S.odd (coord x).1.1 && n.bodd) ^^ K.isOver (coord x).1 ^^
    (((coord x).2.1 : ℕ) + (coord x).2.2).bodd)

theorem enters_smooth_false (x : (K.cable fun _ => n).Dart) :
    S.enters ((K.cable fun _ => n).smooth (fun _ => false) x) = !S.enters x := by
  simp only [Sides.enters, coord_smooth_false, Cable.pairA, smooth_fst, isOver_smooth, Nat.bodd_add]
  generalize K.isOver (coord x).1 = o
  generalize (S.odd _ && n.bodd) = e
  generalize Nat.bodd ((coord x).2.1 : ℕ) = a
  generalize Nat.bodd ((coord x).2.2 : ℕ) = b
  cases o <;> cases e <;> cases a <;> cases b <;> rfl

theorem enters_smooth_true (x : (K.cable fun _ => n).Dart) :
    S.enters ((K.cable fun _ => n).smooth (fun _ => true) x) = !S.enters x := by
  simp only [Sides.enters, coord_smooth_true, Cable.pairB, smooth_fst, isOver_smooth, Nat.bodd_add,
    Fin.val_rev, Nat.sub_add_eq, Nat.sub_right_comm n _ 1,
    bodd_rev (coord x).2.1.isLt, bodd_rev (coord x).2.2.isLt]
  generalize K.isOver (coord x).1 = o
  generalize (S.odd _ && n.bodd) = e
  generalize Nat.bodd ((coord x).2.1 : ℕ) = a
  generalize Nat.bodd ((coord x).2.2 : ℕ) = b
  cases o <;> cases e <;> cases n.bodd <;> cases a <;> cases b <;> rfl

theorem enters_smooth (s : (K.cable fun _ => n).State) (x : (K.cable fun _ => n).Dart) :
    S.enters ((K.cable fun _ => n).smooth s x) = !S.enters x := by
  cases h : s x.1
  · rw [← S.enters_smooth_false, show (K.cable fun _ => n).smooth s x =
      (K.cable fun _ => n).smooth (fun _ => false) x by
      simp [PD.smooth, h]]
  · rw [← S.enters_smooth_true, show (K.cable fun _ => n).smooth s x =
      (K.cable fun _ => n).smooth (fun _ => true) x by
      simp [PD.smooth, h]]

theorem enters_rot (c : (K.cable fun _ => n).Crossing) (i : ZMod 4) :
    S.enters (n := n) (c, i + 1) = !S.enters (n := n) (c, i) := by
  rw [← S.enters_smooth (fun _ => (K.cable fun _ => n).isOver (c, i))]
  congr 1
  exact (if_pos rfl).symm

theorem enters_opp (x : (K.cable fun _ => n).Dart) :
    S.enters ((K.cable fun _ => n).opp x) = S.enters x := by
  rw [← (K.cable fun _ => n).smooth_false_smooth_true, S.enters_smooth_false, S.enters_smooth_true,
    Bool.not_not]

theorem enters_edge
    (x : (K.cable fun _ => n).Dart) : S.enters ((K.cable fun _ => n).edge x) = !S.enters x := by
  have hr := bodd_rev (coord x).2.1.isLt
  by_cases h : ((coord x).2.2 : ℕ) = 0
  · have he := S.odd_edge (coord x).1
    simp only [Sides.enters, coord_edge_of_eq_zero x h, h, Nat.add_zero, apply_ite Fin.val,
      apply_ite Nat.bodd, Fin.val_rev, Nat.sub_add_eq, Nat.sub_right_comm n _ 1, hr]
    generalize K.isOver (coord x).1 = o at he ⊢
    generalize K.isOver (K.edge (coord x).1) = o' at he ⊢
    generalize S.odd (K.edge (coord x).1).1 = e' at he ⊢
    generalize S.odd (coord x).1.1 = e at he ⊢
    generalize Nat.bodd ((coord x).2.1 : ℕ) = a
    revert he
    cases o <;> cases o' <;> cases e <;> cases e' <;> cases n.bodd <;> cases a <;> decide
  · obtain ⟨h1, h2, h3⟩ := coord_edge_of_ne_zero x h
    have hs : (n - ((coord x).2.2 : ℕ)).bodd = (n.bodd ^^ ((coord x).2.2 : ℕ).bodd) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (coord x).2.2.isLt.le
      have := congrArg Nat.bodd ht
      rw [Nat.bodd_add] at this
      rw [this, show n - ((coord x).2.2 : ℕ) = t by omega]
      cases ((coord x).2.2 : ℕ).bodd <;> cases t.bodd <;> rfl
    simp only [Sides.enters, h1, h2, h3, Nat.bodd_add, hr, hs, isOver_opp]
    simp only [PD.opp]
    generalize K.isOver (coord x).1 = o
    generalize S.odd _ = e
    generalize Nat.bodd ((coord x).2.1 : ℕ) = a
    generalize Nat.bodd ((coord x).2.2 : ℕ) = b
    cases o <;> cases e <;> cases n.bodd <;> cases a <;> cases b <;> rfl

theorem mem_range_val {x : (K.cable fun _ => n).Dart} :
    x ∈ Set.range (Subtype.val : {x : (K.cable fun _ => n).Dart // S.enters x = true} → _) ↔
      S.enters x = true :=
  ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- A point at a crossing. -/
noncomputable def pointAt (c : (K.cable fun _ => n).Crossing) :
    {x : (K.cable fun _ => n).Dart // S.enters x = true} :=
  if h : S.enters (n := n) (c, 0) = true then ⟨(c, 0), h⟩
  else ⟨(c, 0 + 1), by rw [S.enters_rot]; simpa using h⟩

theorem pointAt_fst (c : (K.cable fun _ => n).Crossing) : (S.pointAt c).1.1 = c := by
  unfold Sides.pointAt
  split <;> rfl

variable (n) in
/-- The points: the darts that enter their crossings. -/
abbrev Pt : Type := {x : (K.cable fun _ => n).Dart // S.enters x = true}

variable (n) in
/-- **The points of the cable.** -/
noncomputable def points : ColourCycle.Points (K.cable fun _ => n) (S.Pt n)
    where
  ι := Subtype.val
  ι_injective := Subtype.val_injective
  mem_iff_edge d := by
    rw [S.mem_range_val, S.mem_range_val, S.enters_edge]
    cases S.enters d <;> simp
  mem_iff_rot c i := by
    rw [S.mem_range_val, S.mem_range_val, S.enters_rot]
    cases S.enters (n := n) (c, i) <;> simp
  a := S.pointAt
  b c := ⟨(K.cable fun _ => n).opp (S.pointAt c).1, (S.enters_opp _).trans (S.pointAt c).2⟩
  a_fst := S.pointAt_fst
  b_fst := S.pointAt_fst
  a_ne_b c h := fst_ne_opp (S.pointAt c).1 (congrArg Subtype.val h)
  perm s :=
    { toFun := fun x => ⟨(K.cable fun _ => n).edge ((K.cable fun _ => n).smooth s x.1), by
        rw [S.enters_edge, S.enters_smooth, x.2]; rfl⟩
      invFun := fun x => ⟨(K.cable fun _ => n).smooth s ((K.cable fun _ => n).edge x.1), by
        rw [S.enters_smooth, S.enters_edge, x.2]; rfl⟩
      left_inv := fun x => Subtype.ext (by
        simp only [(K.cable fun _ => n).edge_edge, (K.cable fun _ => n).smooth_involutive s _])
      right_inv := fun x => Subtype.ext (by
        simp only [(K.cable fun _ => n).smooth_involutive s _, (K.cable fun _ => n).edge_edge]) }
  ι_perm _ _ := rfl

/-- The point of the arc at a dart. -/
noncomputable def point (x : (K.cable fun _ => n).Dart) : S.Pt n :=
  if h : S.enters x = true then ⟨x, h⟩
  else ⟨(K.cable fun _ => n).edge x, by rw [S.enters_edge]; simpa using h⟩

theorem point_val (x : S.Pt n) : S.point x.1 = x := dif_pos x.2

theorem point_val_of_enters {x : (K.cable fun _ => n).Dart} (h : S.enters x = true) :
    (S.point x).1 = x := by
  rw [Sides.point, dif_pos h]

theorem points_ι (x : S.Pt n) : (S.points n).ι x = x.1 := rfl

theorem point_eq_or (x : (K.cable fun _ => n).Dart) :
    (S.point x).1 = x ∨ (S.point x).1 = (K.cable fun _ => n).edge x := by
  unfold Sides.point
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem point_edge (x : (K.cable fun _ => n).Dart) :
    S.point ((K.cable fun _ => n).edge x) = S.point x := by
  apply Subtype.ext
  unfold Sides.point
  by_cases h : S.enters x = true <;> simp [S.enters_edge, h, (K.cable fun _ => n).edge_edge]

/-! ### Labellings along the arcs -/

/-- The dart of a left strand of a grid after it has crossed `b` strands. -/
noncomputable def leftDart (hn : 0 < n) (k a b : ℕ) : (K.cable fun _ => n).Dart :=
  if b < n then dartAt hn (S.dartOf (k, 0)) (n - 1 - a) b else dartAt hn (S.dartOf (k, 2)) a 0

/-- The dart of a right strand of a grid after `a` strands have crossed it. -/
noncomputable def rightDart (hn : 0 < n) (k b a : ℕ) : (K.cable fun _ => n).Dart :=
  if a < n then dartAt hn (S.dartOf (k, 3)) (n - 1 - b) a else dartAt hn (S.dartOf (k, 1)) b 0

variable {β : Type} {g : (K.cable fun _ => n).Dart → β}

/-- The names given by a labelling of the darts that is constant along arcs. -/
theorem lab_eq (hn : 0 < n) (hg : ∀ x, g ((K.cable fun _ => n).edge x) = g x) (d : K.Dart) {r s : ℕ}
    (hr : r < n) (hs : s < n) :
    lab n (fun k a b => g (S.leftDart hn k a b)) (fun k b a => g (S.rightDart hn k b a))
      (S.side d) r s =
      g (dartAt hn d r s) := by
  have hlt := S.side_lt d
  have hd := S.dartOf_side d
  have hinner : 0 < s → g (dartAt hn (K.opp d) (n - 1 - r) (n - s)) = g (dartAt hn d r s) := by
    intro h
    rw [← hg (dartAt hn d r s)]
    have hc := coord_dartAt (n := n) hn (d := d) hr hs
    obtain ⟨h1, h2, h3⟩ := coord_edge_of_ne_zero (dartAt hn d r s) (by rw [hc]; exact h.ne')
    rw [← dartAt_coord hn ((K.cable fun _ => n).edge (dartAt hn d r s)), h1, h2, h3, hc]
  have hopp := S.side_opp d
  rw [← hd]
  generalize hq : S.side d = q at hlt hd hopp ⊢
  obtain ⟨k, j⟩ := q
  have hd' := (S.dartOf_side (K.opp d)).symm
  rw [hopp] at hd'
  rw [S.side_dartOf hlt.1 hlt.2]
  obtain rfl | hs₀ := Nat.eq_zero_or_pos s
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [lab, Sides.leftDart, Sides.rightDart, hn, show n - 1 - (n - 1 - r) = r by omega]
  · have hsn : n - s < n := by omega
    have := hinner hs₀
    rw [hd', ← hd] at this
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp_all [lab, Sides.leftDart, Sides.rightDart, show n - 1 - (n - 1 - r) = r by omega]

/-- A labelling constant along arcs agrees along the bands. -/
theorem glue_of_edge (hn : 0 < n) (hg : ∀ x, g ((K.cable fun _ => n).edge x) = g x) :
    Glue S.odd S.links n (fun k a b => g (S.leftDart hn k a b))
      fun k b a => g (S.rightDart hn k b a) := by
  intro q hq p hp
  obtain ⟨he, hd⟩ := S.exists_dart_of_link hq
  generalize S.dartOf q.1 = d at he hd
  rw [← he, ← hd]
  have hp' : n - 1 - p < n := by omega
  have h1 : (S.side d).1 = d.1.val := rfl
  have h2 : (S.side (K.edge d)).1 = (K.edge d).1.val := rfl
  rw [bandAt, bandAt, h1, h2, S.lab_eq hn hg d (by split <;> omega) hn,
    S.lab_eq hn hg _ (by split <;> omega) hn]
  generalize hA : (if S.odd d.1.val = true then n - 1 - p else p) = A
  generalize hB : (if S.odd (K.edge d).1.val = true then n - 1 - p else p) = B
  have hAn : A < n := by rw [← hA]; split <;> omega
  have hc := coord_dartAt (n := n) hn (d := d) hAn hn
  have he := coord_edge_of_eq_zero (dartAt hn d A 0) (by rw [hc])
  rw [← hg (dartAt hn d A 0), ← dartAt_coord hn ((K.cable fun _ => n).edge (dartAt hn d A 0)),
    he, hc]
  congr 2
  simp only [apply_ite Fin.val, Fin.val_rev, ← hA, ← hB]
  exact lane_edge (S.odd_edge d) hp

/-- The labelling of the darts given by names that agree along the bands. -/
theorem exists_labelling (hn : 0 < n) {U V : ℕ → ℕ → ℕ → β} (h : Glue S.odd S.links n U V) :
    ∃ g : (K.cable fun _ => n).Dart → β, (∀ x, g ((K.cable fun _ => n).edge x) = g x) ∧
      (∀ k < K.numCrossings, ∀ a < n, ∀ b ≤ n, g (S.leftDart hn k a b) = U k a b) ∧
      ∀ k < K.numCrossings, ∀ b < n, ∀ a ≤ n, g (S.rightDart hn k b a) = V k b a := by
  let g := fun x : (K.cable fun _ => n).Dart =>
    lab n U V (S.side (coord x).1) (coord x).2.1 (coord x).2.2
  have hgd : ∀ k < K.numCrossings, ∀ j < 4, ∀ r < n, ∀ s < n,
      g (dartAt hn (S.dartOf (k, j)) r s) = lab n U V (k, j) r s := fun k hk j hj r hr s hs => by
    simp only [g, coord_dartAt hn hr hs, S.side_dartOf hk hj]
  refine ⟨g, fun x => ?_, fun k hk a ha b hb => ?_, fun k hk b hb a ha => ?_⟩
  · have hr := (coord x).2.1.isLt
    have hs := (coord x).2.2.isLt
    by_cases h0 : ((coord x).2.2 : ℕ) = 0
    · have key : ∀ d p, p < n → bandAt S.odd n U V (S.side d) p =
          bandAt S.odd n U V (S.side (K.edge d)) p :=
        fun d p hp => (S.side_edge d).elim (fun hl => h _ hl p hp) fun hl => (h _ hl p hp).symm
      simp only [g, coord_edge_of_eq_zero x h0, h0, apply_ite Fin.val, Fin.val_rev]
      generalize (coord x).1 = d
      generalize (coord x).2.1 = r
      have hk := key d (if S.odd d.1 then n - 1 - r else r) (by split <;> omega)
      have he := S.odd_edge d
      rw [bandAt, bandAt, show (S.side d).1 = d.1.val from rfl,
        show (S.side (K.edge d)).1 = (K.edge d).1.val from rfl] at hk
      have hr' := r.isLt
      set p := if S.odd d.1 then n - 1 - (r : ℕ) else r with hp
      have hpn : p < n := by rw [hp]; split <;> omega
      have hpr : (if S.odd d.1 then n - 1 - p else p) = r := by
        rw [hp]; cases S.odd d.1 <;> simp; omega
      have hl := lane_edge he hpn
      rw [hpr] at hl hk
      rw [hl]
      exact hk.symm
    · obtain ⟨h1, h2, h3⟩ := coord_edge_of_ne_zero x h0
      obtain ⟨hk, hj⟩ := S.side_lt (coord x).1
      simp only [g, h1, h2, h3, S.side_opp]
      exact lab_opp hj hr hs U V
  · obtain hb' | rfl := Nat.lt_or_eq_of_le hb
    · rw [Sides.leftDart, if_pos hb', hgd k hk 0 (by omega) _ (by omega) b hb']
      simp [lab, show n - 1 - (n - 1 - a) = a by omega]
    · rw [Sides.leftDart, if_neg (lt_irrefl _), hgd k hk 2 (by omega) a ha 0 hn]
      simp [lab]
  · obtain ha' | rfl := Nat.lt_or_eq_of_le ha
    · rw [Sides.rightDart, if_pos ha', hgd k hk 3 (by omega) _ (by omega) a ha']
      simp [lab, show n - 1 - (n - 1 - b) = b by omega]
    · rw [Sides.rightDart, if_neg (lt_irrefl _), hgd k hk 1 (by omega) b hb 0 hn]
      simp [lab]

/-! ### The crossings -/

/-- The crossing at which the left strand `a` of the grid `k` meets the right strand `b`. -/
noncomputable def crossingAt (z : K.Crossing × Fin n × Fin n) : (K.cable fun _ => n).Crossing :=
  ((K.cableEquiv n).symm (S.dartOf (z.1.val, 0), z.2.1.rev, z.2.2)).1

theorem crossingAt_bijective : Bijective (S.crossingAt (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z z' h => ?_, ?_⟩
  · obtain ⟨c, a, b⟩ := z
    obtain ⟨c', a', b'⟩ := z'
    set x := (K.cableEquiv n).symm (S.dartOf (c.val, 0), a.rev, b) with hx
    set x' := (K.cableEquiv n).symm (S.dartOf (c'.val, 0), a'.rev, b') with hx'
    have e : coord x = (S.dartOf (c.val, 0), a.rev, b) := Equiv.apply_symm_apply _ _
    have e' : coord x' = (S.dartOf (c'.val, 0), a'.rev, b') := Equiv.apply_symm_apply _ _
    have hc : c.val < K.numCrossings := c.isLt
    have hc' : c'.val < K.numCrossings := c'.isLt
    obtain ⟨hA, hB, hO⟩ := S.side_smooth_dartOf c.val
    have hcases := eq_of_fst_eq x x' h.symm
    rcases hcases with e1 | e1 | e1 | e1
    · rw [e1, e] at e'
      obtain ⟨hd, hab⟩ := Prod.mk.inj e'
      obtain ⟨ha, rfl⟩ := Prod.mk.inj hab
      have := congrArg S.side hd
      rw [S.side_dartOf hc (by omega), S.side_dartOf hc' (by omega)] at this
      rw [Fin.rev_inj.1 ha, Fin.ext (congrArg Prod.fst this)]
    · rw [e1, coord_smooth_false, e] at e'
      have := congrArg (fun z => S.side z.1) e'
      simp [Cable.pairA, hA, S.side_dartOf hc, S.side_dartOf hc'] at this
    · rw [e1, coord_smooth_true, e] at e'
      have := congrArg (fun z => S.side z.1) e'
      simp [Cable.pairB, hB, S.side_dartOf hc, S.side_dartOf hc'] at this
    · rw [e1, ← (K.cable fun _ => n).smooth_false_smooth_true, coord_smooth_false,
        coord_smooth_true, e] at e'
      have := congrArg (fun z => S.side z.1) e'
      simp [Cable.pairA, Cable.pairB, hO, S.side_dartOf hc, S.side_dartOf hc'] at this
  · simp [K.numCrossings_cable_const n, mul_comm]

/-- The crossing of the points at a crossing. -/
theorem quad_eq {x : (K.cable fun _ => n).Dart} (hx : S.enters x = true) :
    (PermCube.ofPoints (S.points n)).quad x.1 =
      s((S.point x, S.point ((K.cable fun _ => n).smooth (fun _ => false) x)),
        (S.point ((K.cable fun _ => n).opp x),
         S.point ((K.cable fun _ => n).smooth (fun _ => false) ((K.cable fun _ => n).opp x)))) := by
  have hopp : S.enters ((K.cable fun _ => n).opp x) = true := (S.enters_opp x).trans hx
  have key : ∀ y, S.enters y = true → (S.points n).perm (fun _ => false) (S.point y) =
      S.point ((K.cable fun _ => n).smooth (fun _ => false) y) := fun y hy => by
    apply Subtype.ext
    rw [← S.points_ι, (S.points n).ι_perm, S.points_ι, S.point_val_of_enters hy, ← S.point_edge,
      S.point_val_of_enters]
    rw [S.enters_edge, S.enters_smooth, hy]
    rfl
  rw [← key x hx, ← key _ hopp]
  refine quad_ofPoints (S.points n) ?_ ?_
  · rw [S.points_ι, S.point_val_of_enters hx]
  · rw [S.points_ι, S.points_ι, S.point_val_of_enters hopp, S.point_val_of_enters hx]

/-- The crossing of a grid read with the names of the points. -/
theorem quad_crossingAt (hn : 0 < n) (z : K.Crossing × Fin n × Fin n) :
    (PermCube.ofPoints (S.points n)).quad (S.crossingAt z) =
      quadOf ((S.odd z.1.val && n.bodd) ^^ (n - 1 - (z.2.1 : ℕ)).bodd ^^ (z.2.2 : ℕ).bodd) true
        (S.point (S.leftDart hn z.1.val z.2.1 z.2.2)) (S.point (S.rightDart hn z.1.val z.2.2 z.2.1))
        (S.point (S.rightDart hn z.1.val z.2.2 ((z.2.1 : ℕ) + 1)))
        (S.point (S.leftDart hn z.1.val z.2.1 ((z.2.2 : ℕ) + 1))) := by
  obtain ⟨c, a, b⟩ := z
  have hk : c.val < K.numCrossings := c.isLt
  set x := (K.cableEquiv n).symm (S.dartOf (c.val, 0), a.rev, b) with hx
  have e : coord x = (S.dartOf (c.val, 0), a.rev, b) := Equiv.apply_symm_apply _ _
  obtain ⟨hA, hB, hO⟩ := S.side_smooth_dartOf c.val
  have eA : coord ((K.cable fun _ => n).smooth (fun _ => false) x) =
      (S.dartOf (c.val, 1), b, a.rev) := by
    rw [coord_smooth_false, e, Cable.pairA, hA]
  have eB : coord ((K.cable fun _ => n).smooth (fun _ => true) x) =
      (S.dartOf (c.val, 3), b.rev, a) := by
    rw [coord_smooth_true, e, Cable.pairB, hB, Fin.rev_rev]
  have eO : coord ((K.cable fun _ => n).opp x) = (S.dartOf (c.val, 2), a, b.rev) := by
    rw [← (K.cable fun _ => n).smooth_false_smooth_true, coord_smooth_false, coord_smooth_true, e]
    simp [Cable.pairA, Cable.pairB, hO]
  have hlab : ∀ y d (r s : Fin n), coord y = (d, r, s) → S.point y =
      lab n (fun k a b => S.point (S.leftDart hn k a b))
        (fun k b a => S.point (S.rightDart hn k b a))
        (S.side d) r s := fun y d r s hy => by
    rw [S.lab_eq hn S.point_edge d r.isLt s.isLt]
    conv_lhs => rw [← dartAt_coord hn y, hy]
  have ha := a.isLt
  have hb := b.isLt
  have pTL : S.point x = S.point (S.leftDart hn c.val a b) := by
    rw [hlab _ _ _ _ e, S.side_dartOf hk (by omega), Fin.val_rev]
    simp [lab, show n - 1 - (n - ((a : ℕ) + 1)) = a by omega]
  have pBL : S.point ((K.cable fun _ => n).smooth (fun _ => false) x) =
      S.point (S.rightDart hn c.val b ((a : ℕ) + 1)) := by
    rw [hlab _ _ _ _ eA, S.side_dartOf hk (by omega), Fin.val_rev]
    simp [lab, show n - (n - ((a : ℕ) + 1)) = a + 1 by omega]
  have pTR : S.point ((K.cable fun _ => n).smooth (fun _ => true) x) =
      S.point (S.rightDart hn c.val b a) := by
    rw [hlab _ _ _ _ eB, S.side_dartOf hk (by omega), Fin.val_rev]
    simp [lab, show n - 1 - (n - ((b : ℕ) + 1)) = b by omega]
  have pBR : S.point ((K.cable fun _ => n).opp x) =
      S.point (S.leftDart hn c.val a ((b : ℕ) + 1)) := by
    rw [hlab _ _ _ _ eO, S.side_dartOf hk (by omega), Fin.val_rev]
    simp [lab, show n - (n - ((b : ℕ) + 1)) = b + 1 by omega]
  have hodd : S.odd (S.crossingNo c.val).val = S.odd c.val := by
    show S.odd (c.val % K.numCrossings) = _
    rw [Nat.mod_eq_of_lt hk]
  have hIn : S.enters x = !((S.odd c.val && n.bodd) ^^ (n - 1 - (a : ℕ)).bodd ^^ (b : ℕ).bodd) := by
    simp only [Sides.enters, e, S.isOver_dartOf, Fin.val_rev, Nat.bodd_add, Nat.sub_add_eq,
      Nat.sub_right_comm n _ 1]
    simp only [Sides.dartOf, hodd]
    generalize (S.odd c.val && n.bodd) = t
    generalize Nat.bodd (n - 1 - (a : ℕ)) = u
    generalize Nat.bodd (b : ℕ) = v
    cases t <;> cases u <;> cases v <;> rfl
  have hsm : (K.cable fun _ => n).smooth (fun _ => false) ((K.cable fun _ => n).opp x) =
      (K.cable fun _ => n).smooth (fun _ => true) x := by
    rw [← (K.cable fun _ => n).smooth_false_smooth_true, (K.cable fun _ => n).smooth_involutive]
  show (PermCube.ofPoints (S.points n)).quad x.1 = _
  cases ho : ((S.odd c.val && n.bodd) ^^ (n - 1 - (a : ℕ)).bodd ^^ (b : ℕ).bodd)
  · rw [ho] at hIn
    rw [S.quad_eq hIn, hsm, pTL, pBL, pBR, pTR]
    rfl
  · rw [ho] at hIn
    have hy : S.enters ((K.cable fun _ => n).smooth (fun _ => true) x) = true := by
      rw [S.enters_smooth_true, hIn]
      rfl
    have hq := S.quad_eq hy
    have h2 : (K.cable fun _ => n).opp ((K.cable fun _ => n).smooth (fun _ => true) x) =
        (K.cable fun _ => n).smooth (fun _ => false) x := by
      rw [← (K.cable fun _ => n).smooth_false_smooth_true, (K.cable fun _ => n).smooth_involutive]
    rw [smooth_fst, h2, (K.cable fun _ => n).smooth_involutive,
      (K.cable fun _ => n).smooth_false_smooth_true] at hq
    rw [hq, pTL, pBL, pBR, pTR]
    rfl

/-- The crossings of the cube are those of the reading. -/
theorem gridsCode_eq (hn : 0 < n) :
    gridsCode S.odd K.numCrossings n (fun k a b => S.point (S.leftDart hn k a b))
      (fun k b a => S.point (S.rightDart hn k b a)) = (PermCube.ofPoints (S.points n)).code := by
  have h1 : (PermCube.ofPoints (S.points n)).code =
      ∑ q : (K.cable fun _ => n).Crossing, {(PermCube.ofPoints (S.points n)).quad q} := by
    refine (Multiset.sum_map_singleton _).symm.trans ?_
    rw [PermCube.code, Multiset.map_map]
    rfl
  rw [h1, ← Fintype.sum_bijective S.crossingAt S.crossingAt_bijective _ _ (fun _ => rfl),
    Fintype.sum_prod_type, gridsCode, Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, gridCode, Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rowCode, Finset.sum_range]
  exact Finset.sum_congr rfl fun b _ => congrArg _ (S.quad_crossingAt hn (c, a, b)).symm

/-- **The cube of the points is drawn by the word** whose readings are the names along the strands
of the grids that agree along the bands. -/
theorem draws (hn : 0 < n) {w : List Piece}
    (names : ∀ {β : Type}, (ℕ → ℕ → ℕ → β) → (ℕ → ℕ → ℕ → β) → List β)
    (hreads : ∀ {β : Type} [Nonempty β] {U V : ℕ → ℕ → ℕ → β}, Glue S.odd S.links n U V →
      Reads false w [] (names U V) (gridsCode S.odd K.numCrossings n U V) [])
    (hglue : ∀ {β : Type} [Nonempty β] {N : List β} {C : Multiset (Quad β)},
      Reads false w [] N C [] → ∃ U V, Glue S.odd S.links n U V ∧ N = names U V)
    (hmap : ∀ {β γ : Type} (f : β → γ) (U V : ℕ → ℕ → ℕ → β),
      (names U V).map f = names (fun k a b => f (U k a b)) fun k b a => f (V k b a))
    (hcongr : ∀ {β : Type} {U U' V V' : ℕ → ℕ → ℕ → β},
      (∀ k < K.numCrossings, ∀ a < n, ∀ b ≤ n, U k a b = U' k a b) →
      (∀ k < K.numCrossings, ∀ b < n, ∀ a ≤ n, V k b a = V' k b a) → names U V = names U' V')
    (hmem : ∀ {β : Type} {U V : ℕ → ℕ → ℕ → β}, Glue S.odd S.links n U V → ∀ {k j r s : ℕ},
      k < K.numCrossings → j < 4 → r < n → s < n → lab n U V (k, j) r s ∈ names U V) :
    (PermCube.ofPoints (S.points n)).Draws w := by
  let x₀ := dartAt hn (S.dartOf (0, 0)) 0 0
  have : Nonempty (S.Pt n) := ⟨S.point x₀⟩
  have hG := S.glue_of_edge hn (g := S.point) S.point_edge
  have hall : ∀ x : S.Pt n, x ∈ names (fun k a b => S.point (S.leftDart hn k a b))
      fun k b a => S.point (S.rightDart hn k b a) := fun x => by
    have := S.lab_eq hn (g := S.point) S.point_edge (coord x.1).1 (coord x.1).2.1.isLt
      (coord x.1).2.2.isLt
    rw [dartAt_coord, S.point_val] at this
    rw [← this]
    obtain ⟨hk, hj⟩ := S.side_lt (coord x.1).1
    exact hmem hG hk hj (coord x.1).2.1.isLt (coord x.1).2.2.isLt
  refine ⟨fun x hx => ?_, names (fun k a b => S.point (S.leftDart hn k a b))
    (fun k b a => S.point (S.rightDart hn k b a)), ?_, hall, fun β N' C' h => ?_⟩
  · obtain ⟨d, hd⟩ := exists_mark_ofPoints (S.points n) x
    exact absurd hd (hx d)
  · rw [← S.gridsCode_eq hn]
    exact hreads (β := S.Pt n) hG
  · have hne : Nonempty β := by
      obtain ⟨e, -⟩ := (hreads hG).lengths h rfl
      rcases N' with _ | ⟨y, _⟩
      · exact absurd (hall (S.point x₀)) (by rw [List.eq_nil_of_length_eq_zero e]; simp)
      · exact ⟨y⟩
    obtain ⟨U, V, hUV, rfl⟩ := hglue h
    obtain ⟨g, hg, hU, hV⟩ := S.exists_labelling hn hUV
    have hgp : ∀ x, g (S.point x).1 = g x := fun x => by
      rcases S.point_eq_or x with e | e <;> rw [e]
      exact hg x
    refine ⟨fun x => g x.1, ?_⟩
    refine (hmap (fun x : S.Pt n => g x.1) _ _).trans ?_
    exact hcongr (fun k hk a ha b hb => (hgp _).trans (hU k hk a ha b hb))
      fun k hk b hb a ha => (hgp _).trans (hV k hk b hb a ha)

end Sides

end CableDrawing

end KhovanovB
