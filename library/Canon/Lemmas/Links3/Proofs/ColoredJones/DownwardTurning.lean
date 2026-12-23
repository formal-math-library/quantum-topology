import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.ColoredJones.Tail.TurningDefs
import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Published3.ColoredJones.RotationNumber

/-!
# The turning of a component and its rotation number

A turning of a diagram code records the quarter turns of every arc when the four ends at a crossing
are drawn at right angles; each crossing may be drawn at any angle.  `Diagram.PD.strandTurn` is the
turning of a whole component.  The official rotation number counts the full turns of a component of
a downward diagram, in which both strands run downwards at every crossing.

A downward diagram has a turning, for which the components turn by four times their rotation
numbers.  Conversely, the crossings of a code with a turning and an orientation can be turned until
the strands run downwards, which does not change the turning of a component.

## Main results

* `Published3.Links.DownwardTurning.isTurning_quarterTurns`,
  `Published3.Links.DownwardTurning.strandTurn_quarterTurns`
* `Published3.Links.DownwardTurning.exists_strandTurn_eq`
-/

namespace Published3.Links.DownwardTurning

open Diagram Finset CombinatorialMapB

/-- A sum around a cycle of a permutation does not change when every point is moved on. -/
private theorem sum_sameCycle_apply {X : Type*} [Fintype X] [DecidableEq X] (f : Equiv.Perm X)
    (g : X → ℤ) (x : X) :
    ∑ y with f.SameCycle x y, g (f y) = ∑ y with f.SameCycle x y, g y :=
  sum_equiv f (fun y => by simp [Equiv.Perm.sameCycle_apply_right]) fun _ _ => rfl

section Side

variable {D : PD} (o : D.Orientation)

/-- The strand through the dart `d` when both strands at its crossing run downwards: `0` for the
one from the upper right to the lower left and `1` for the one from the upper left to the lower
right, which points a quarter turn further to the left. -/
def side (d : D.Dart) : ℤ := if o.out d = o.out (D.rot d) then 0 else 1

/-- Opposite ends belong to one strand. -/
theorem side_opp (d : D.Dart) : side o (D.opp d) = side o d := by
  have h : D.rot (D.opp d) = D.opp (D.rot d) := by simp [PD.rot, PD.opp, add_right_comm]
  simp [side, h, o.out_opp]

/-- Neighbouring ends belong to different strands. -/
theorem side_rot (d : D.Dart) : side o (D.rot d) = 1 - side o d := by
  have h : o.out (D.rot (D.rot d)) = !o.out d := by rw [D.rot_rot, o.out_opp]
  rw [side, side, h]
  cases o.out d <;> cases o.out (D.rot d) <;> simp

/-- The turns of the boundary of a region, with the corners between two strands that both leave or
both arrive counted by their strands. -/
theorem regionTurns_eq_sum (t : D.Dart → ℤ) (d : D.Dart) :
    regionTurns D o t d = ∑ e with D.nextCorner.SameCycle d e, (side o e - 2 * t e) := by
  have h := sum_sameCycle_apply D.nextCorner (side o) d
  have h' : ∀ e, (if o.out (D.edge e) = o.out (D.nextCorner e) then (1 : ℤ) else 0) =
      side o (D.nextCorner e) := fun e => by
    refine Eq.trans ?_ (side_rot o (D.edge e)).symm
    rw [side, show D.nextCorner e = D.rot (D.edge e) from rfl]
    split_ifs <;> simp
  simp only [regionTurns, h', sum_sub_distrib, h]

variable {o} {t τ φ : D.Dart → ℤ} (hφ : ∀ d, φ (D.rot d) = φ d)
  (h : ∀ d, τ d = 4 * t d + side o (D.edge d) - side o d + (φ (D.edge d) - φ d))
include hφ h

/-- The quarter turns of the boundary of a region, which is run through in the two cases with the
region on different sides. -/
private theorem cycleSum_stepTurn_eq (d : D.Dart) :
    cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) d =
      -2 * regionTurns D o t d := by
  have h1 := sum_sameCycle_apply D.nextCorner (side o) d
  have h2 := sum_sameCycle_apply D.nextCorner φ d
  have h3 : ∀ e, stepTurn D.edgePerm (fun _ => -1) τ e =
      4 * t e - side o (D.nextCorner e) - side o e + (φ (D.nextCorner e) - φ e) := fun e => by
    rw [show D.nextCorner e = D.rot (D.edge e) from rfl, side_rot, hφ, stepTurn, h]
    ring
  rw [regionTurns_eq_sum]
  change ∑ e with D.nextCorner.SameCycle d e, _ = _
  simp only [h3, sum_add_distrib, sum_sub_distrib, h1, h2, ← mul_sum]
  ring

/-- The quarter turns of a component. -/
private theorem strandTurn_eq (d : D.Dart) :
    D.strandTurn τ d = 4 * ∑ e with (D.oppPerm * D.edgePerm).SameCycle d e, t e := by
  have h1 := sum_sameCycle_apply (D.oppPerm * D.edgePerm) (side o) d
  have h2 := sum_sameCycle_apply (D.oppPerm * D.edgePerm) φ d
  have h3 : ∀ e, τ e = 4 * t e + side o ((D.oppPerm * D.edgePerm) e) - side o e +
      (φ ((D.oppPerm * D.edgePerm) e) - φ e) := fun e => by
    rw [show (D.oppPerm * D.edgePerm) e = D.opp (D.edge e) from rfl, side_opp, ← D.rot_rot, hφ, hφ,
      h]
  simp only [PD.strandTurn, h3, sum_add_distrib, sum_sub_distrib, h1, h2, ← mul_sum]
  ring

end Side

/-- The turning of a downward diagram: four quarter turns for each full turn of an arc, and one more
or less if the arc arrives on another strand than it leaves. -/
def quarterTurns (X : DownwardDiagram) (d : X.toPD.Dart) : ℤ :=
  4 * X.turns d + side X.orientation (X.toPD.edge d) - side X.orientation d

/-- The quarter turns of a downward diagram are a turning of its code. -/
theorem isTurning_quarterTurns (X : DownwardDiagram) :
    IsTurning X.toPD.rotPerm X.toPD.edgePerm (fun _ => -1) (quarterTurns X) := by
  obtain ⟨τ₀, h₀⟩ := X.toPD.exists_isTurning
  refine ⟨⟨h₀.involutive, h₀.ne, h₀.genusZero, h₀.vertex, fun d => ?_⟩, fun d => ?_⟩
  · change quarterTurns X (X.toPD.edge d) = _
    rw [quarterTurns, quarterTurns, X.turns_edge, X.toPD.edge_edge]
    ring
  · rw [cycleSum_stepTurn_eq (φ := 0) (o := X.orientation) (t := X.turns) (fun _ => rfl)
      fun d => by simp [quarterTurns]]
    rcases X.regionTurns_eq d with h | h <;> simp [h]

/-- **The turning of a component** of a downward diagram is four times its rotation number. -/
theorem strandTurn_quarterTurns (X : DownwardDiagram) (d : X.toPD.Dart) :
    X.toPD.strandTurn (quarterTurns X) d = 4 * X.rotationNumber d :=
  strandTurn_eq (φ := 0) (o := X.orientation) (fun _ => rfl) (fun d => by simp [quarterTurns]) d

/-! ### Every turning comes from a downward diagram -/

/-- The boundary of a region changes sides with the orientation an even number of times. -/
private theorem two_dvd_sum_side {D : PD} (o : D.Orientation) (d : D.Dart) :
    (2 : ℤ) ∣ ∑ e with D.nextCorner.SameCycle d e, side o e := by
  let b : D.Dart → ℤ := fun e => if o.out e then 1 else 0
  have h : ∀ e, side o (D.nextCorner e) =
      b e + b (D.nextCorner e) - 2 * (b e * b (D.nextCorner e)) := fun e => by
    rw [show D.nextCorner e = D.rot (D.edge e) from rfl, side_rot, side, o.out_edge]
    simp only [b]
    cases o.out e <;> cases o.out (D.rot (D.edge e)) <;> simp
  rw [← sum_sameCycle_apply]
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_sameCycle_apply D.nextCorner b d,
    ← two_mul]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- An odd function on the arcs of a planar code whose sums around the regions are even is modulo
two the difference of a function on the crossings. -/
private theorem exists_potential (D : PD) {z : D.Dart → ℤ} (hz : ∀ d, z (D.edge d) = -z d)
    (hface : ∀ d, (2 : ℤ) ∣ ∑ e with D.nextCorner.SameCycle d e, z e) :
    ∃ φ t : D.Dart → ℤ, (∀ d, φ (D.rot d) = φ d) ∧ (∀ d, t (D.edge d) = -t d) ∧
      ∀ d, z d = 2 * t d + (φ (D.edge d) - φ d) := by
  have hα : D.edgePerm * D.edgePerm = 1 := Equiv.ext D.edge_edge
  have euler : numOrbits ({D.nextCorner} : Set (Equiv.Perm D.Dart)) +
      numOrbits ({D.nextCorner * D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) +
        2 * numOrbits ({D.nextCorner, D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
    have h1 := D.isGenusZero
    have h2 := two_mul_numOrbits_involution D.edgePerm D.edge_edge D.edge_ne
    rw [IsGenusZero, Nat.card_eq_fintype_card] at h1
    rw [PD.nextCorner, mul_assoc, hα, mul_one, numOrbits_congr (closure_mul_pair _ _ D.edge_edge)]
    omega
  obtain ⟨g, hg, hgz⟩ := exists_face_potential (K := ZMod 2) D.nextCorner D.edgePerm D.edge_edge
    D.edge_ne euler (fun d => (z d : ZMod 2))
    (fun d => by
      change ((z (D.edge d) : ℤ) : ZMod 2) = _
      rw [hz, Int.cast_neg]) fun u hu => by
        have h2 := congrArg (Int.cast : ℤ → ZMod 2) (sum_eq_sum_cycleSum D.nextCorner (P := univ)
          (fun _ _ _ _ => mem_univ _) fun d => ((u d).val : ℤ) * z d)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
        rw [h2]
        refine sum_eq_zero fun q _ => ?_
        have h3 : cycleSum D.nextCorner (fun d => ((u d).val : ℤ) * z d) q.out =
            (u q.out).val * ∑ e with D.nextCorner.SameCycle q.out e, z e := by
          rw [mul_sum]
          exact sum_congr rfl fun e he => by
            simp only [eq_of_sameCycle hu (mem_filter.1 he).2.symm]
        rw [h3]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ((hface _).mul_left _)
  have h2 : ∀ d, (2 : ℤ) ∣ z d - (((g (D.edge d)).val : ℤ) - (g d).val) := fun d => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hgz]
    change g d - g (D.edge d) - (g (D.edge d) - g d) = 0
    generalize g d = a
    generalize g (D.edge d) = b
    revert a b
    decide
  choose t ht using h2
  refine ⟨fun d => (g d).val, t, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · have h3 := hg d
    change g (D.rot (D.edge (D.edge d))) = g d at h3
    rw [D.edge_edge] at h3
    simp only [h3]
  · have h3 := ht d
    have h4 := ht (D.edge d)
    rw [hz, D.edge_edge] at h4
    omega
  · linarith [ht d]

/-- **Every turning is that of a downward diagram**, up to turning the crossings: for every
orientation of a diagram code with a turning there is a downward diagram with this code and this
orientation, and the turning of a component is four times its rotation number. -/
theorem exists_strandTurn_eq (D : PD) (o : D.Orientation) {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    ∃ turns h₁ h₂, ∀ d, D.strandTurn τ d =
      4 * DownwardDiagram.rotationNumber ⟨D, o, turns, h₁, h₂⟩ d := by
  have hsum : ∀ d, ∑ e with D.nextCorner.SameCycle d e,
      (τ e - (side o (D.edge e) - side o e)) =
        cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) d +
          2 * ∑ e with D.nextCorner.SameCycle d e, side o e := fun d => by
    have h1 : ∀ e, τ e - (side o (D.edge e) - side o e) =
        stepTurn D.edgePerm (fun _ => -1) τ e + (side o (D.nextCorner e) + side o e) := fun e => by
      rw [show D.nextCorner e = D.rot (D.edge e) from rfl, side_rot, stepTurn]
      ring
    simp only [h1, sum_add_distrib, sum_sameCycle_apply D.nextCorner (side o) d, ← two_mul]
    rfl
  have hodd : ∀ d, τ (D.edge d) = -τ d := hτ.odd
  obtain ⟨φ, u, hφ, hu, hτu⟩ := exists_potential D
    (z := fun e => τ e - (side o (D.edge e) - side o e))
    (fun d => by rw [hodd, D.edge_edge]; ring) fun d => by
      rw [hsum]
      rcases hτ.face d with h | h <;> rw [h] <;> omega
  obtain ⟨ψ, t, hψ, ht, hut⟩ := exists_potential D hu fun d => by
    have h1 := hsum d
    obtain ⟨k, hk⟩ := two_dvd_sum_side o d
    have h2 : ∀ e, φ (D.edge e) = φ (D.nextCorner e) := fun e => (hφ (D.edge e)).symm
    simp only [hτu, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2,
      sum_sameCycle_apply D.nextCorner φ d, sub_self, add_zero, hk] at h1
    rcases hτ.face d with h | h <;> rw [h] at h1 <;> omega
  have hall : ∀ d, τ d = 4 * t d + side o (D.edge d) - side o d +
      ((φ (D.edge d) + 2 * ψ (D.edge d)) - (φ d + 2 * ψ d)) := fun d => by
    linarith [hτu d, hut d]
  have hrot : ∀ d, φ (D.rot d) + 2 * ψ (D.rot d) = φ d + 2 * ψ d := fun d => by rw [hφ, hψ]
  refine ⟨t, ht, fun d => ?_, fun d => ?_⟩
  · have h1 := cycleSum_stepTurn_eq (φ := fun d => φ d + 2 * ψ d) hrot hall d
    rcases hτ.face d with h | h <;> rw [h] at h1 <;> omega
  · exact strandTurn_eq (φ := fun d => φ d + 2 * ψ d) hrot hall d

end Published3.Links.DownwardTurning
