import Canon.Graph.EdgeList
import Canon.Lemmas.Graph.PlanarRotation
import Canon.Lemmas.LinkPoly.JonesPotts
import Mathlib.Data.Sym.Sym2.Order

/-!
# The checkerboard graph of a diagram code is planar

Let `χ` be a checkerboard colouring of the darts of a code `D : Diagram.PD`. The circles of the
state of `χ` are the vertices and the crossings the edges of the checkerboard graph (Tait graph)
of the code: the edge of a crossing joins the circles through its darts `0` and `2`. This file
shows that the graph is planar in the sense of `Graph.IsPlanar`, for every code, alternating or
not, connected or not.

The two darts of colour `true` at a crossing are the two ends of its edge. The rotation follows
an arc and then the smoothing arc of the state; its cycles are the circles of the state. The
flip is the half turn about the crossing. Rotation after flip is conjugate to the walk around
the circles of the complementary state, so the faces are the circles of that state, and the
orbits of rotation and flip are the pieces of the code. The circles of the two states are the
faces of the code, which number `n + 2 * pieces` because the code is drawn on spheres.

## Main definitions

* `Diagram.PD.trueStep`, `Diagram.PD.trueOpp`: the rotation and the flip on the darts of colour
  `true`.
* `Diagram.PD.trueDartEquiv`: the darts of colour `true` as the ends of edges, one edge for each
  crossing.

## Main statements

* `Diagram.PD.numOrbits_trueStep`, `Diagram.PD.numOrbits_trueStep_mul_trueOpp`,
  `Diagram.PD.numOrbits_trueStep_trueOpp`: the cycles of the rotation, of rotation after flip,
  and the orbits of the two.
* `Diagram.PD.numOrbits_trueStep_add`: Euler's count `V + F = E + 2 C`.
* `Graph.isPlanar_toGraph_of_isCircleLabel`: the multigraph of a list with one pair for each
  crossing, whose entries are labels of the circles through the darts `0` and `2`, is planar.
-/

namespace Diagram

namespace PD

open CombinatorialMapB

variable {D : PD} {χ : D.Dart → Bool}

/-- The smoothing of the state of a checkerboard colouring turns counterclockwise at the darts
of colour `false` and clockwise at the darts of colour `true`. -/
theorem smooth_checkerState (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) :
    D.smooth (D.checkerState χ) d = if χ d = true then (d.1, d.2 - 1) else (d.1, d.2 + 1) := by
  have h := isOver_eq_xor_checkerboard h1 h2 d
  unfold smooth checkerState
  rw [h]
  cases (D.isOver (d.1, 0) != χ (d.1, 0)) <;> cases χ d <;> rfl

/-- The smoothing of the complementary state is the smoothing of the state followed by the half
turn. -/
theorem smooth_compState (t : D.State) (d : D.Dart) :
    D.smooth (D.compState t) d = D.opp (D.smooth t d) := by
  have h := D.smooth_not_smooth t (D.smooth t d)
  rwa [D.smooth_involutive t d] at h

/-- Along an arc and then along a smoothing arc, the colour of a checkerboard colouring is
kept. -/
theorem checkerboard_smoothPerm_mul_edgePerm (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (d : D.Dart) :
    χ ((D.smoothPerm s * D.edgePerm) d) = true ↔ χ d = true := by
  rw [Equiv.Perm.mul_apply, D.edgePerm_apply, D.smoothPerm_apply, D.checkerboard_smooth h1 h2, h2,
    Bool.not_not]

/-- The walk around the circles of a state on the darts of colour `true`: along the arc, then
along the smoothing arc. -/
def trueStep (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (s : D.State) : Equiv.Perm {d : D.Dart // χ d = true} :=
  (D.smoothPerm s * D.edgePerm).subtypePerm (checkerboard_smoothPerm_mul_edgePerm h1 h2 s)

/-- The half turn on the darts of colour `true`. -/
def trueOpp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) :
    Equiv.Perm {d : D.Dart // χ d = true} :=
  D.oppPerm.subtypePerm fun d => by rw [D.oppPerm_apply, D.checkerboard_opp h1 h2]

/-- The rotation on the darts of colour `true`, on the underlying darts. -/
theorem coe_trueStep (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (s : D.State) (d : {d : D.Dart // χ d = true}) :
    (trueStep h1 h2 s d : D.Dart) = D.smooth s (D.edge d) := rfl

/-- The flip on the darts of colour `true`, on the underlying darts. -/
theorem coe_trueOpp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (d : {d : D.Dart // χ d = true}) : (trueOpp h1 h2 d : D.Dart) = D.opp d := rfl

/-- Two darts of colour `true` on one circle of a state lie on one cycle of the walk around
the circles. -/
theorem sameCycle_trueStep (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (d d' : {d : D.Dart // χ d = true})
    (h : StateCircles.circleSetoid D.edge (D.smooth s) d d') :
    (trueStep h1 h2 s).SameCycle d d' := by
  have h' := (D.circleSetoid_iff_dartCircle s d d').1 h
  exact Equiv.Perm.sameCycle_subtypePerm.2
    ((dartCircle_eq_iff_sameCycle h1 h2 s (d.2.trans d'.2.symm)).1 h')

/-- The cycles of the walk around the circles of a state, on the darts of colour `true`, are
the circles of the state. -/
theorem numOrbits_trueStep (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) :
    numOrbits ({trueStep h1 h2 s} : Set (Equiv.Perm {d : D.Dart // χ d = true})) =
      StateCircles.numCircles D.edge (D.smooth s) := by
  refine numOrbits_singleton_eq_card_of_classifier (trueStep h1 h2 s)
    (fun d => (Quotient.mk (StateCircles.circleSetoid D.edge (D.smooth s)) d.1)) (fun d => ?_)
    (fun q => ?_) fun d d' h => sameCycle_trueStep h1 h2 s d d' (Quotient.exact h)
  · refine Quotient.sound (Setoid.symm' _ ?_)
    exact Setoid.trans' _ (StateCircles.circleSetoid_apply_left D.edge (D.smooth s) d.1)
      (StateCircles.circleSetoid_apply_right D.edge (D.smooth s) (D.edge d.1))
  · induction q using Quotient.inductionOn with
    | h x =>
      by_cases hx : χ x = true
      · exact ⟨⟨x, hx⟩, rfl⟩
      · refine ⟨⟨D.smooth s x, ?_⟩, Quotient.sound (Setoid.symm' _
          (StateCircles.circleSetoid_apply_right D.edge (D.smooth s) x))⟩
        rw [D.checkerboard_smooth h1 h2]
        simpa using hx

/-- The half turn followed by the walk around the circles of a state is the walk around the
circles of the complementary state. -/
theorem trueOpp_mul_trueStep (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (t : D.State) :
    trueOpp h1 h2 * trueStep h1 h2 t = trueStep h1 h2 (D.compState t) := by
  ext1 d
  apply Subtype.ext
  rw [Equiv.Perm.mul_apply, coe_trueOpp, coe_trueStep, coe_trueStep, smooth_compState]

/-- The half turn on the darts of colour `true` is an involution. -/
theorem trueOpp_mul_self (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) : trueOpp h1 h2 * trueOpp h1 h2 = 1 := by
  ext1 d
  apply Subtype.ext
  rw [Equiv.Perm.mul_apply, coe_trueOpp, coe_trueOpp, D.opp_opp]
  rfl

/-- The cycles of the half turn followed by the walk around the circles of a state, on the
darts of colour `true`, are the circles of the complementary state. -/
theorem numOrbits_trueStep_mul_trueOpp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (t : D.State) :
    numOrbits ({trueStep h1 h2 t * trueOpp h1 h2} :
        Set (Equiv.Perm {d : D.Dart // χ d = true})) =
      StateCircles.numCircles D.edge (D.smooth (D.compState t)) := by
  rw [← numOrbits_trueStep h1 h2, ← trueOpp_mul_trueStep h1 h2 t,
    ← numOrbits_image_permCongr (trueOpp h1 h2)
      ({trueStep h1 h2 t * trueOpp h1 h2} : Set (Equiv.Perm {d : D.Dart // χ d = true})),
    Set.image_singleton]
  congr 2
  ext1 d
  have h := congrArg (fun g : Equiv.Perm {d : D.Dart // χ d = true} => g d)
    (trueOpp_mul_self h1 h2)
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h
  simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  have hsymm : (trueOpp h1 h2).symm d = trueOpp h1 h2 d := by
    rw [Equiv.symm_apply_eq, h]
  rw [hsymm, h]

/-- Around a crossing a checkerboard colouring has the value `true` at the dart `0` or at the
dart `1`. -/
theorem checkerboard_zero_or_one (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (c : D.Crossing) :
    χ (c, 0) = true ∨ χ (c, 1) = true := by
  have h := D.checkerboard_rot h1 h2 (c, 0)
  change χ (c, 0 + 1) = !χ (c, 0) at h
  rw [zero_add] at h
  rw [h]
  cases χ (c, 0) <;> simp

/-- Two darts of colour `true` at one crossing are equal or opposite. -/
theorem eq_or_eq_opp_of_checkerboard (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {d d' : D.Dart} (hd : χ d = true) (hd' : χ d' = true)
    (hc : d.1 = d'.1) : d' = d ∨ d' = D.opp d := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := hc
  have hrot : ∀ k : ZMod 4, χ (c, k + 1) = !χ (c, k) := fun k => D.checkerboard_rot h1 h2 (c, k)
  have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) →
      ∀ k, f k = (decide (k = 1 ∨ k = 3) == f 1) := by decide
  have hχ := key (fun k => χ (c, k)) hrot
  have key' : ∀ (b : Bool) (i j : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = true →
      (decide (j = 1 ∨ j = 3) == b) = true → j = i ∨ j = i + 2 := by decide
  rw [show χ (c, i) = (decide (i = 1 ∨ i = 3) == χ (c, 1)) from hχ i] at hd
  rw [show χ (c, j) = (decide (j = 1 ∨ j = 3) == χ (c, 1)) from hχ j] at hd'
  rcases key' _ i j hd hd' with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h]; rfl)

/-- The walk around the circles of a state and the half turn, on the darts of colour `true`,
have one orbit for each piece of the code. -/
theorem numOrbits_trueStep_trueOpp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) :
    numOrbits ({trueStep h1 h2 s, trueOpp h1 h2} :
        Set (Equiv.Perm {d : D.Dart // χ d = true})) = D.numPieces := by
  rw [D.numPieces_eq_card]
  generalize hS : ({trueStep h1 h2 s, trueOpp h1 h2} :
    Set (Equiv.Perm {d : D.Dart // χ d = true})) = S
  have hS1 : trueStep h1 h2 s ∈ S := hS ▸ Set.mem_insert _ _
  have hS2 : trueOpp h1 h2 ∈ S := hS ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hstep : ∀ d, MulAction.orbitRel (Subgroup.closure S) {d : D.Dart // χ d = true}
      (trueStep h1 h2 s d) d := fun d => orbitRel_closure_of_mem hS1 d
  have hopp : ∀ d, MulAction.orbitRel (Subgroup.closure S) {d : D.Dart // χ d = true}
      (trueOpp h1 h2 d) d := fun d => orbitRel_closure_of_mem hS2 d
  -- two darts of colour `true` at one crossing
  have hsame : ∀ d d' : {d : D.Dart // χ d = true}, d.1.1 = d'.1.1 →
      MulAction.orbitRel (Subgroup.closure S) {d : D.Dart // χ d = true} d d' := by
    intro d d' hc
    rcases eq_or_eq_opp_of_checkerboard h1 h2 d.2 d'.2 hc with h | h
    · rw [show d' = d from Subtype.ext h]
    · have : d' = trueOpp h1 h2 d := Subtype.ext h
      rw [this]
      exact Setoid.symm' _ (hopp d)
  -- two crossings joined by an arc
  have hadj : ∀ c c' : D.Crossing, D.Adj c c' → ∃ d d' : {d : D.Dart // χ d = true},
      d.1.1 = c ∧ d'.1.1 = c' ∧
        MulAction.orbitRel (Subgroup.closure S) {d : D.Dart // χ d = true} d d' := by
    rintro c c' ⟨i, hi⟩
    by_cases hx : χ (c, i) = true
    · refine ⟨⟨(c, i), hx⟩, trueStep h1 h2 s ⟨(c, i), hx⟩, rfl, ?_,
        Setoid.symm' _ (hstep _)⟩
      rw [coe_trueStep, D.smooth_fst]
      exact hi
    · have hy : χ (D.edge (c, i)) = true := by
        rw [h2]
        simpa using hx
      refine ⟨trueStep h1 h2 s ⟨D.edge (c, i), hy⟩, ⟨D.edge (c, i), hy⟩, ?_, hi,
        hstep _⟩
      rw [coe_trueStep, D.smooth_fst, D.edge_edge]
  refine numOrbits_eq_card_of_classifier
    (fun d => (Quotient.mk'' d.1.1 : Quotient D.pieceSetoid)) ?_ ?_ ?_
  · intro g hg d
    rw [← hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · refine Quotient.sound' ?_
      refine D.reflTransGen_adj_symm (Relation.ReflTransGen.single ⟨d.1.2, ?_⟩)
      rw [coe_trueStep, D.smooth_fst]
    · rfl
  · intro q
    induction q using Quotient.inductionOn' with
    | h c =>
      rcases checkerboard_zero_or_one h1 h2 c with h | h
      · exact ⟨⟨(c, 0), h⟩, rfl⟩
      · exact ⟨⟨(c, 1), h⟩, rfl⟩
  · intro d d' h
    have hr : Relation.ReflTransGen D.Adj d.1.1 d'.1.1 := Quotient.exact' h
    have key : ∀ c', Relation.ReflTransGen D.Adj d.1.1 c' →
        ∀ d' : {d : D.Dart // χ d = true}, d'.1.1 = c' →
          MulAction.orbitRel (Subgroup.closure S) {d : D.Dart // χ d = true} d d' := by
      intro c' hc'
      induction hc' with
      | refl => exact fun d' hd' => hsame d d' hd'.symm
      | @tail b c' _ hbc ih =>
        intro d' hd'
        obtain ⟨d₁, d₂, e₁, e₂, h12⟩ := hadj b c' hbc
        exact Setoid.trans' _ (Setoid.trans' _ (ih d₁ e₁) h12)
          (hsame d₂ d' (e₂.trans hd'.symm))
    exact key _ hr d' rfl

/-- **Euler's count on the darts of one colour.** For a checkerboard colouring of a code, the
walk around the circles of its state and the half turn, on the darts of colour `true`, have
together as many cycles as a map on a sphere: the cycles of the walk and the cycles of the walk
after the half turn number the crossings plus twice the orbits of the two. -/
theorem numOrbits_trueStep_add (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    numOrbits ({trueStep h1 h2 (D.checkerState χ)} :
          Set (Equiv.Perm {d : D.Dart // χ d = true})) +
        numOrbits ({trueStep h1 h2 (D.checkerState χ) * trueOpp h1 h2} :
          Set (Equiv.Perm {d : D.Dart // χ d = true})) =
      D.numCrossings + 2 * numOrbits ({trueStep h1 h2 (D.checkerState χ), trueOpp h1 h2} :
        Set (Equiv.Perm {d : D.Dart // χ d = true})) := by
  rw [numOrbits_trueStep, numOrbits_trueStep_mul_trueOpp, numOrbits_trueStep_trueOpp,
    ← D.numFaces_eq]
  exact (numFaces_eq_of_checkerboard h1 h2).symm

/-- The darts of colour `true` of a checkerboard colouring as the ends of edges, one edge for
each crossing: the two darts of colour `true` at a crossing are its darts `0` and `2` or its
darts `1` and `3`, and the end `false` is the first of the two. -/
def trueDartEquiv (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) :
    {d : D.Dart // χ d = true} ≃ D.Crossing × Bool where
  toFun d := (d.1.1, decide (d.1.2 = 2 ∨ d.1.2 = 3))
  invFun x := ⟨(x.1, if χ (x.1, 0) = true then (if x.2 = true then 2 else 0)
      else (if x.2 = true then 3 else 1)), by
    have hrot : ∀ k : ZMod 4, χ (x.1, k + 1) = !χ (x.1, k) := fun k =>
      D.checkerboard_rot h1 h2 (x.1, k)
    have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) →
        ∀ k, f k = (decide (k = 1 ∨ k = 3) == f 1) := by decide
    have hχ := key (fun k => χ (x.1, k)) hrot
    have key' : ∀ b b' : Bool,
        (decide ((if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = true then
              (if b' = true then (2 : ZMod 4) else 0) else (if b' = true then 3 else 1)) = 1 ∨
            (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = true then
              (if b' = true then (2 : ZMod 4) else 0) else (if b' = true then 3 else 1)) = 3)
          == b) = true := by decide
    have h0 : χ (x.1, 0) = (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == χ (x.1, 1)) :=
      hχ 0
    rw [h0]
    exact (hχ _).trans (key' _ _)⟩
  left_inv d := by
    obtain ⟨⟨c, i⟩, hd⟩ := d
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hrot : ∀ k : ZMod 4, χ (c, k + 1) = !χ (c, k) := fun k =>
      D.checkerboard_rot h1 h2 (c, k)
    have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) →
        ∀ k, f k = (decide (k = 1 ∨ k = 3) == f 1) := by decide
    have hχ := key (fun k => χ (c, k)) hrot
    have key' : ∀ (b : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = true →
        (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = true then
          (if decide (i = 2 ∨ i = 3) = true then (2 : ZMod 4) else 0)
          else (if decide (i = 2 ∨ i = 3) = true then 3 else 1)) = i := by decide
    rw [show χ (c, i) = (decide (i = 1 ∨ i = 3) == χ (c, 1)) from hχ i] at hd
    change (if χ (c, 0) = true then (if decide (i = 2 ∨ i = 3) = true then (2 : ZMod 4) else 0)
      else (if decide (i = 2 ∨ i = 3) = true then 3 else 1)) = i
    rw [show χ (c, 0) = (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == χ (c, 1)) from hχ 0]
    exact key' _ i hd
  right_inv x := by
    obtain ⟨c, b⟩ := x
    refine Prod.ext rfl ?_
    have key' : ∀ b₀ b : Bool,
        decide ((if b₀ = true then (if b = true then (2 : ZMod 4) else 0)
            else (if b = true then 3 else 1)) = 2 ∨
          (if b₀ = true then (if b = true then (2 : ZMod 4) else 0)
            else (if b = true then 3 else 1)) = 3) = b := by decide
    exact key' (χ (c, 0)) b

/-- The half turn exchanges the two ends of the edge of a crossing. -/
theorem trueDartEquiv_trueOpp (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : {d : D.Dart // χ d = true}) :
    trueDartEquiv h1 h2 (trueOpp h1 h2 d) =
      ((trueDartEquiv h1 h2 d).1, !(trueDartEquiv h1 h2 d).2) := by
  obtain ⟨⟨c, i⟩, hd⟩ := d
  refine Prod.ext rfl ?_
  have key : ∀ i : ZMod 4, decide (i + 2 = 2 ∨ i + 2 = 3) = !decide (i = 2 ∨ i = 3) := by
    decide
  exact key i

/-- The labels of the circles of the state of a checkerboard colouring at a dart of colour
`true` and at the opposite dart are the labels at the darts `0` and `2` of the crossing, in one
of the two orders. -/
theorem IsCircleLabel.sym2_eq_of_checkerboard {V : Type*} {r : D.Dart → V}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (hr : D.IsCircleLabel (D.checkerState χ) r) {d : D.Dart} (hd : χ d = true) :
    s(r d, r (D.opp d)) = s(r (d.1, 0), r (d.1, 2)) := by
  obtain ⟨c, i⟩ := d
  have hrot : ∀ k : ZMod 4, χ (c, k + 1) = !χ (c, k) := fun k =>
    D.checkerboard_rot h1 h2 (c, k)
  -- a dart of colour `false` and the next one have the same label
  have hnext : ∀ k : ZMod 4, χ (c, k) = false → r (c, k + 1) = r (c, k) := by
    intro k hk
    have h := hr.apply_smooth (c, k)
    rwa [smooth_checkerState h1 h2, if_neg (by simp [hk])] at h
  have key : ∀ f : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) →
      ∀ k, f k = (decide (k = 1 ∨ k = 3) == f 1) := by decide
  have hχ := key (fun k => χ (c, k)) hrot
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h4 i with rfl | rfl | rfl | rfl
  · rfl
  · have h0 : χ (c, 0) = false := by
      have := hrot 0
      rw [zero_add, hd] at this
      simpa using this
    have h2' : χ (c, 2) = false := by
      have := hrot 2
      have e : χ (c, 3) = true := by
        have := D.checkerboard_opp h1 h2 (c, 1)
        rw [hd] at this
        exact this
      rw [show (2 : ZMod 4) + 1 = 3 from rfl, e] at this
      simpa using this
    have e1 := hnext 0 h0
    have e2 := hnext 2 h2'
    rw [zero_add] at e1
    rw [show (2 : ZMod 4) + 1 = 3 from rfl] at e2
    change s(r (c, 1), r (c, 1 + 2)) = _
    rw [show (1 : ZMod 4) + 2 = 3 from rfl, e1, e2]
  · change s(r (c, 2), r (c, 2 + 2)) = _
    rw [show (2 : ZMod 4) + 2 = 0 from rfl]
    exact Sym2.eq_swap
  · have h2' : χ (c, 2) = false := by
      have := hrot 2
      rw [show (2 : ZMod 4) + 1 = 3 from rfl, hd] at this
      simpa using this
    have h0 : χ (c, 0) = false := by
      have := D.checkerboard_opp h1 h2 (c, 0)
      change χ (c, 0 + 2) = χ (c, 0) at this
      rw [zero_add, h2'] at this
      exact this.symm
    have e1 := hnext 0 h0
    have e2 := hnext 2 h2'
    rw [zero_add] at e1
    rw [show (2 : ZMod 4) + 1 = 3 from rfl] at e2
    change s(r (c, 3), r (c, 3 + 2)) = _
    rw [show (3 : ZMod 4) + 2 = 1 from rfl, e1, e2]
    exact Sym2.eq_swap

end PD

end Diagram

namespace Graph

open CombinatorialMapB Diagram

/-- **The checkerboard graph of a diagram code is planar.** Let `χ` be a checkerboard
colouring of a code `D`, let `r` label the circles of the state of `χ` by elements of `Fin N`,
and let `es` be a list of pairs, one for each crossing `c`, whose two entries are the labels of
the darts `0` and `2` of `c`, in one of the two orders. Then the multigraph of `es` is planar:
the darts of colour `true` are the ends of its edges, the walk around the circles of the state
is a rotation system, and Euler's count is the count of the faces of the code. -/
theorem isPlanar_toGraph_of_isCircleLabel (D : PD) {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {N : ℕ}
    {r : D.Dart → Fin N} (hr : D.IsCircleLabel (D.checkerState χ) r)
    (es : List (Fin N × Fin N)) (hlen : es.length = D.numCrossings)
    (hes : ∀ k : Fin es.length,
      s(es[k].1, es[k].2) = s(r (Fin.cast hlen k, 0), r (Fin.cast hlen k, 2))) :
    (Code.toGraph es).IsPlanar := by
  have hedge : (Code.toGraph es).edgeSet = Set.univ := rfl
  let eE : D.Crossing ≃ ↥(Code.toGraph es).edgeSet :=
    (finCongr hlen.symm).trans (Equiv.Set.univ (Fin es.length)).symm
  let e : {d : D.Dart // χ d = true} ≃ ↥(Code.toGraph es).edgeSet × Bool :=
    (PD.trueDartEquiv h1 h2).trans (Equiv.prodCongr eE (Equiv.refl Bool))
  refine isPlanar_of_dartEquiv (Code.toGraph es) Set.finite_univ e
    (PD.trueStep h1 h2 (D.checkerState χ)) (PD.trueOpp h1 h2) (fun d => r d.1) (fun d => ?_)
    (fun d => ?_) (fun d => ?_) (fun d d' hdd' => ?_) ?_
  · change (eE (PD.trueDartEquiv h1 h2 (PD.trueOpp h1 h2 d)).1,
      (PD.trueDartEquiv h1 h2 (PD.trueOpp h1 h2 d)).2) = _
    rw [PD.trueDartEquiv_trueOpp]
    rfl
  · change s(r d.1, r (D.opp d.1)) = s(es[(finCongr hlen.symm d.1.1)].1,
      es[(finCongr hlen.symm d.1.1)].2)
    rw [hes, hr.sym2_eq_of_checkerboard h1 h2 d.2]
    rfl
  · change r (D.smooth (D.checkerState χ) (D.edge d.1)) = r d.1
    rw [hr.apply_smooth]
    exact (hr _ _).2 (Setoid.symm' _
      (StateCircles.circleSetoid_apply_left D.edge (D.smooth (D.checkerState χ)) d.1))
  · exact PD.sameCycle_trueStep h1 h2 _ d d' ((hr _ _).1 hdd')
  · rw [PD.numOrbits_trueStep_add h1 h2, hedge, Set.ncard_univ, Nat.card_fin, hlen]

/-- **The checkerboard graph as an instance of the evaluation problem.** Let `χ` be a
checkerboard colouring of a code `D`, let `r` label the circles of the state of `χ` by elements
of `Fin N`, and let `es` be the list of the unordered pairs of the labels of the darts `0` and
`2` of the crossings. Then the multigraph of the list of the pairs `(u, v)`, `u ≤ v`, of ends
is planar. -/
theorem isPlanar_toGraph_map_inf_sup_of_isCircleLabel (D : PD) {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {N : ℕ}
    {r : D.Dart → Fin N} (hr : D.IsCircleLabel (D.checkerState χ) r)
    (es : List (Sym2 (Fin N))) (hlen : es.length = D.numCrossings)
    (hes : ∀ k : Fin es.length, es[k] = s(r (Fin.cast hlen k, 0), r (Fin.cast hlen k, 2))) :
    (Code.toGraph (es.map fun e : Sym2 (Fin N) => (e.inf, e.sup))).IsPlanar := by
  refine isPlanar_toGraph_of_isCircleLabel D h1 h2 hr _
    ((List.length_map _).trans hlen) fun k => ?_
  have hk : (k : ℕ) < es.length := (List.length_map (as := es) _) ▸ k.isLt
  have e1 : (es.map fun e : Sym2 (Fin N) => (e.inf, e.sup))[k] =
      (es[(k : ℕ)].inf, es[(k : ℕ)].sup) :=
    List.getElem_map _
  rw [e1]
  change s(es[(k : ℕ)].inf, es[(k : ℕ)].sup) = _
  have e2 : s(es[(k : ℕ)].inf, es[(k : ℕ)].sup) = es[(k : ℕ)] :=
    Sym2.sortEquiv.symm_apply_apply (es[(k : ℕ)])
  rw [e2]
  exact hes ⟨k, hk⟩

end Graph
