/-
The state of an oriented diagram code.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.State
import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.LinkPoly.AscendingWalk
import Canon.Diagram.Alternating

/-!
# The state of an oriented diagram code

An oriented code gives a state in the sense of `Canon.Lemmas.Knot.CrowellMurasugi.State`: at
every crossing the first outgoing dart points east and its counterclockwise neighbour north, and
a visit is the dart at which a strand arrives (`Knot.CrowellMurasugi.arrival`).  The state of a
planar code is flat (`Knot.CrowellMurasugi.isFlat_succPerm`).
-/

open Diagram Diagram.PD LinkPoly.Descent

namespace Knot.CrowellMurasugi

variable {D : PD} (o : D.Orientation)

/-- The two ends of a strand at a crossing are both over or both under. -/
theorem isOver_opp (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  rw [← D.rot_rot]
  exact (D.isOver_rot d.1 (d.2 + 1)).trans (by rw [D.isOver_rot d.1 d.2, Bool.not_not])

/-- The strand that heads north is the upper one. -/
def upperNorth (x : D.Crossing) : Bool := !D.isOver (D.firstOut o x)

/-- The dart at which a visit arrives at its crossing. -/
def arrival (v : D.Crossing × Bool) : D.Dart :=
  if v.2 then D.opp (D.rot (D.firstOut o v.1)) else D.opp (D.firstOut o v.1)

/-- The visit that arrives at a dart. -/
def toVisit (d : D.Dart) : D.Crossing × Bool := (d.1, decide (d ≠ D.opp (D.firstOut o d.1)))

/-- A visit arrives at a dart of its crossing. -/
theorem arrival_fst (v : D.Crossing × Bool) : (arrival o v).1 = v.1 := by
  unfold arrival
  split_ifs <;> rfl

/-- Strands arrive at the darts of the visits. -/
theorem out_arrival (v : D.Crossing × Bool) : o.out (arrival o v) = false := by
  unfold arrival
  split_ifs <;> rw [o.out_opp]
  · rw [D.out_rot_firstOut o]; rfl
  · rw [D.out_firstOut o]; rfl

/-- The visit of the dart of a visit is that visit. -/
theorem toVisit_arrival (v : D.Crossing × Bool) : toVisit o (arrival o v) = v := by
  obtain ⟨x, b⟩ := v
  have hne : D.opp (D.rot (D.firstOut o x)) ≠ D.opp (D.firstOut o x) := fun h => by
    have h' := congrArg Prod.snd ((D.opp_opp _).symm.trans ((congrArg D.opp h).trans (D.opp_opp _)))
    exact absurd h' (by simp only [PD.rot, add_eq_left]; decide)
  unfold toVisit
  rw [arrival_fst]
  cases b <;> simp [arrival, hne]

/-- Every dart at which a strand arrives is that of its visit. -/
theorem arrival_toVisit {d : D.Dart} (hd : o.out d = false) : arrival o (toVisit o d) = d := by
  by_cases h : d = D.opp (D.firstOut o d.1)
  · simp [toVisit, arrival, ← h]
  · rcases eq_or_eq_of_out_eq o (z := arrival o (d.1, false)) (z' := arrival o (d.1, true))
      (w := d) rfl rfl (fun e => absurd (congrArg (toVisit o) e) (by simp [toVisit_arrival]))
      (by rw [out_arrival, out_arrival]) (hd.trans (out_arrival o _).symm) with e | e
    · exact absurd e h
    · simpa [toVisit, h] using e.symm

/-- Different visits arrive at different darts. -/
theorem arrival_injective : Function.Injective (arrival o) :=
  Function.LeftInverse.injective (toVisit_arrival o)

/-- The next visit along the strand. -/
def succPerm : Equiv.Perm (D.Crossing × Bool) where
  toFun v := toVisit o (nextPass D (arrival o v))
  invFun v := toVisit o ((nextPass D).symm (arrival o v))
  left_inv v := by
    simp only
    rw [arrival_toVisit o (by rw [out_nextPass, out_arrival]), Equiv.symm_apply_apply,
      toVisit_arrival]
  right_inv v := by
    simp only
    rw [arrival_toVisit o (by
      rw [← out_nextPass o, Equiv.apply_symm_apply, out_arrival]), Equiv.apply_symm_apply,
      toVisit_arrival]

/-- The next visit arrives at the next dart at which the strand arrives. -/
theorem arrival_succPerm (v : D.Crossing × Bool) :
    arrival o (succPerm o v) = nextPass D (arrival o v) :=
  arrival_toVisit o (by rw [out_nextPass, out_arrival])

/-- A visit is an upper one exactly if its dart is on the over strand. -/
theorem isOver_arrival (v : D.Crossing × Bool) :
    D.isOver (arrival o v) = decide (v.2 = upperNorth o v.1) := by
  obtain ⟨x, b⟩ := v
  have hr : D.isOver (D.rot (D.firstOut o x)) = !D.isOver (D.firstOut o x) :=
    D.isOver_rot x (D.firstOut o x).2
  cases b <;> simp [arrival, upperNorth, isOver_opp, hr]

/-- The sign of a crossing of the code is the sign of the state. -/
theorem sign_eq_crossingSign (x : D.Crossing) : D.sign o x = crossingSign (upperNorth o) x := by
  have h := D.sign_eq_of_out o (D.out_firstOut o x) (D.out_rot_firstOut o x)
  rw [show (D.firstOut o x).1 = x from rfl] at h
  rw [h, crossingSign, upperNorth]
  cases D.isOver (D.firstOut o x) <;> rfl

/-- The other arriving dart of a crossing is that of the other visit. -/
theorem partner_arrival (v : D.Crossing × Bool) :
    partner o (arrival o v) = arrival o (v.1, !v.2) := by
  obtain ⟨x, b⟩ := v
  rcases eq_or_eq_partner o (d := arrival o (x, b)) (w := arrival o (x, !b))
    ((arrival_fst o (x, !b)).trans (arrival_fst o (x, b)).symm)
    ((out_arrival o _).trans (out_arrival o _).symm) with h | h
  · exact absurd (congrArg Prod.snd (arrival_injective o h)) (by simp)
  · exact h.symm

/-- The walk along a smoothing of the code is the walk of the state. -/
theorem walk_arrival (S : Finset D.Crossing) (v : D.Crossing × Bool) :
    walk o S (arrival o v) = arrival o (succ (succPerm o) S v) := by
  by_cases h : v.1 ∈ S
  · rw [walk_of_mem o (by rwa [arrival_fst]), succ_of_mem h, arrival_succPerm, partner_arrival]
  · rw [walk_of_notMem o (by rwa [arrival_fst]), succ_of_notMem h, arrival_succPerm]

/-- In an alternating code upper and lower visits alternate along every strand. -/
theorem upper_succPerm_iff (h : D.IsAlternating) (v : D.Crossing × Bool) :
    (succPerm o v).2 = upperNorth o (succPerm o v).1 ↔ v.2 ≠ upperNorth o v.1 := by
  have h1 := isOver_arrival o (succPerm o v)
  rw [arrival_succPerm, nextPass_apply, h, isOver_opp, isOver_arrival] at h1
  by_cases hv : v.2 = upperNorth o v.1 <;>
    by_cases hw : (succPerm o v).2 = upperNorth o (succPerm o v).1 <;> simp_all

/-- **The state of a planar code is flat.** -/
theorem isFlat_succPerm (h : D.IsPlanar) : IsFlat (succPerm o) := by
  intro Z hZ
  classical
  let z : D.Dart → ℚ := fun d =>
    if o.out d then Z (toVisit o (D.edge d)) else -Z (toVisit o d)
  have hz : ∀ d, z (D.edgePerm d) = -z d := by
    intro d
    show z (D.edge d) = -z d
    cases hd : o.out d <;> simp [z, hd, o.out_edge, D.edge_edge]
  -- the darts of the crossing `x`
  have hzo : ∀ x, z (D.firstOut o x) = Z (succPerm o (x, false)) ∧
      z (D.rot (D.firstOut o x)) = Z (succPerm o (x, true)) ∧
      z (D.opp (D.firstOut o x)) = -Z (x, false) ∧
      z (D.opp (D.rot (D.firstOut o x))) = -Z (x, true) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [z, D.out_firstOut o x, succPerm, arrival, nextPass_apply, D.opp_opp]
    · simp [z, D.out_rot_firstOut o x, succPerm, arrival, nextPass_apply, D.opp_opp]
    · have := toVisit_arrival o (x, false)
      simp only [arrival, Bool.false_eq_true, if_false] at this
      simp [z, o.out_opp, D.out_firstOut o x, this]
    · have := toVisit_arrival o (x, true)
      simp only [arrival, if_true] at this
      simp [z, o.out_opp, D.out_rot_firstOut o x, this]
  have hcycle : ∀ u : D.Dart → ℚ, (∀ d, u (D.rotPerm d) = u d) → ∑ d, u d * z d = 0 := by
    intro u hu
    have hu' : ∀ d, u (D.rot d) = u d := hu
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hzo x
    set i := (D.firstOut o x).2 with hi
    have hfour : ∀ f : ZMod 4 → ℚ, ∑ k, f k = f 0 + f 1 + f 2 + f 3 := fun f =>
      Fin.sum_univ_four f
    rw [← Equiv.sum_comp (Equiv.addLeft i) fun j => u (x, j) * z (x, j), hfour]
    have e0 : (x, i + (0 : ZMod 4)) = D.firstOut o x := by rw [add_zero]; rfl
    have e1 : (x, i + (1 : ZMod 4)) = D.rot (D.firstOut o x) := rfl
    have e2 : (x, i + (2 : ZMod 4)) = D.opp (D.firstOut o x) := rfl
    have e3 : (x, i + (3 : ZMod 4)) = D.opp (D.rot (D.firstOut o x)) := by
      refine Prod.ext rfl ?_
      show i + 3 = i + 1 + 2
      ring
    have u1 : u (D.rot (D.firstOut o x)) = u (D.firstOut o x) := hu' _
    have u2 : u (D.opp (D.firstOut o x)) = u (D.firstOut o x) := by
      rw [← D.rot_rot, hu', hu']
    have u3 : u (D.opp (D.rot (D.firstOut o x))) = u (D.firstOut o x) := by
      rw [← D.rot_rot, hu', hu', hu']
    show u (x, i + (0 : ZMod 4)) * z (x, i + (0 : ZMod 4)) +
      u (x, i + (1 : ZMod 4)) * z (x, i + (1 : ZMod 4)) +
      u (x, i + (2 : ZMod 4)) * z (x, i + (2 : ZMod 4)) +
      u (x, i + (3 : ZMod 4)) * z (x, i + (3 : ZMod 4)) = 0
    rw [e0, e1, e2, e3, u1, u2, u3, h0, h1, h2, h3]
    linear_combination -(u (D.firstOut o x)) * hZ x
  obtain ⟨g, hg, hgz⟩ := CombinatorialMapB.exists_face_potential D.rotPerm D.edgePerm D.edge_edge
    D.edge_ne h.numOrbits_add z hz hcycle
  have hface : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by
    have := hg (D.edge d)
    rwa [show D.edgePerm (D.edge d) = d from D.edge_edge d] at this
  have hd : ∀ d, g (D.edge d) = g d - z d := fun d => by
    have := hgz d
    show g (D.edgePerm d) = _
    linear_combination this
  refine ⟨fun v => g (arrival o v), fun x => ⟨?_, ?_, ?_⟩⟩ <;> dsimp only
  · rw [arrival_succPerm, nextPass_apply, show arrival o (x, true) = D.opp (D.rot _) from rfl,
      D.opp_opp, ← hface, D.rot_rot]
    rfl
  · show g (D.opp (D.rot (D.firstOut o x))) = g (D.opp (D.firstOut o x)) + Z (x, false)
    have h3 : D.opp (D.rot (D.firstOut o x)) = D.rot (D.opp (D.firstOut o x)) :=
      Prod.ext rfl (add_right_comm _ _ _)
    rw [h3, hface, hd, (hzo x).2.2.1]
    ring
  · rw [arrival_succPerm, nextPass_apply, show arrival o (x, false) = D.opp _ from rfl,
      D.opp_opp, ← hface]
    have h4 := hd (D.rot (D.firstOut o x))
    rw [← hface, D.rot_rot, (hzo x).2.1] at h4
    linear_combination -h4

end Knot.CrowellMurasugi
