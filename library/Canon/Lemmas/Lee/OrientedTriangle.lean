/-
The oriented state across a triangle move, read off the colours of the arcs.
-/
import Canon.Lemmas.Lee.Oriented
import Canon.Lemmas.KhovanovR3.Flip
import Canon.Lemmas.Diagram.TrackedChain

/-!
# The oriented state across a triangle move

Let `Y` be an oriented diagram code that is, up to a relabelling which carries the directions,
the oriented code `X` with a strand moved across a triangle.  The arcs off the sides of the
triangle are common to the two diagrams: the arc of `X` at a dart `d` off the sides is the arc
of `Y` at the dart to which the exchange of passages and the relabelling carry `d`.  The arcs on
the sides are not.

Let `x` and `y` be alternating enhanced states of `X` and `Y` that give the same colours to the
common arcs.  At a crossing away from the triangle the four arcs are common, so the two enhanced
states have the same colours there.  At a crossing of the triangle, the arc at a dart where a
strand leaves the triangle continues a common arc that ends at one of the other two crossings:
in `X` after two passages through crossings, with a side of the triangle between them, and in
`Y` after a single passage.  Since the colour of an alternating enhanced state changes at every
passage, the two enhanced states give opposite colours to the arcs at the two darts where the
strands leave the triangle (`KhovanovB.colour_chart_two_of_triangle`,
`KhovanovB.colour_chart_three_of_triangle`).  In both cases the state of `x` at the crossing is
the oriented one if the state of `y` is (`KhovanovB.state_eq_orientedState_of_triangle`).
-/

namespace KhovanovR3

open Diagram LDart

/-- The exchange of passages of the model carries the last dart of the previous crossing to the
corner dart. -/
theorem tauL_sub_one_three : ∀ u : Fin 3, tauL (u - 1, 3) = (u, 0) := by decide

/-- The exchange of passages of the model carries the dart opposite to the next corner dart to
the dart after the corner dart. -/
theorem tauL_add_one_two : ∀ u : Fin 3, tauL (u + 1, 2) = (u, 1) := by decide

/-- The side of the triangle of the model that ends at a corner dart starts at the dart after
the previous corner dart. -/
theorem ehat_sub_one_one : ∀ u : Fin 3, ehat (u - 1, 1) = (u, 0) := by decide

/-- The side of the triangle of the model that starts at the dart after a corner dart ends at
the next corner dart. -/
theorem ehat_one : ∀ u : Fin 3, ehat (u, 1) = (u + 1, 0) := by decide

/-- The dart after a corner dart of the model is on a side of the triangle. -/
theorem inner_one : ∀ u : Fin 3, inner (u, 1) = true := by decide

/-- The dart opposite to a corner dart of the model is off the sides of the triangle. -/
theorem inner_two : ∀ u : Fin 3, inner (u, 2) = false := by decide

/-- The dart before a corner dart of the model is off the sides of the triangle. -/
theorem inner_three : ∀ u : Fin 3, inner (u, 3) = false := by decide

variable {D : PD} {a b c : D.Dart}

/-- The next dart around a crossing of the triangle, in the model. -/
theorem rot_chart (u : Fin 3) (j : ZMod 4) :
    D.rot (chart a b c (u, j)) = chart a b c (u, j + 1) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The third dart at a crossing of the triangle lies across the crossing from the corner
dart. -/
theorem chart_two_eq_opp (u : Fin 3) : chart a b c (u, 2) = D.opp (chart a b c (u, 0)) :=
  (Prod.ext rfl (add_assoc _ _ _) : D.opp (chart a b c (u, 0)) = chart a b c (u, 0 + 2)).symm

/-- The fourth dart at a crossing of the triangle lies across the crossing from the dart after
the corner dart. -/
theorem chart_three_eq_opp (u : Fin 3) : chart a b c (u, 3) = D.opp (chart a b c (u, 1)) :=
  (Prod.ext rfl (add_assoc _ _ _) : D.opp (chart a b c (u, 1)) = chart a b c (u, 1 + 2)).symm

/-- The dart opposite to a corner dart of a triangle is off the sides of the triangle. -/
theorem not_isInner_chart_two (h : IsTriangle D a b c) (u : Fin 3) :
    ¬ IsInner a b c (chart a b c (u, 2)) := by
  rw [isInner_chart_iff h, inner_two]
  exact Bool.false_ne_true

/-- The dart before a corner dart of a triangle is off the sides of the triangle. -/
theorem not_isInner_chart_three (h : IsTriangle D a b c) (u : Fin 3) :
    ¬ IsInner a b c (chart a b c (u, 3)) := by
  rw [isInner_chart_iff h, inner_three]
  exact Bool.false_ne_true

end KhovanovR3

namespace KhovanovB

open Diagram Diagram.PD KhovanovR3 LDart

section Colours

variable {D D' : PD} {a b c : D.Dart} {Φ : D.Dart → D'.Dart} {x : EnhancedState D}
  {y : EnhancedState D'}

/-- **The colours at a crossing of the triangle, at the dart opposite to the corner dart.**  Let
the map `Φ` of darts commute with the passage across the crossings, and let `x` and `y` be
alternating enhanced states of `D` and `D'` such that the arc of `D` at every dart `d` off the
sides of the triangle with corners `a`, `b`, `c` has in `x` the colour that `y` gives the arc of
`D'` at the dart to which the exchange of passages and `Φ` carry `d`.  Then `x` and `y` give
opposite colours to the arcs at the dart opposite to a corner dart and at its image under
`Φ`. -/
theorem colour_chart_two_of_triangle (hT : IsTriangle D a b c)
    (hopp : ∀ d, D'.opp (Φ d) = Φ (D.opp d)) (hx : x.IsAlternating) (hy : y.IsAlternating)
    (hcol : ∀ d : D.Dart, ¬ IsInner a b c d →
      y.colour (D'.edgeOf (Φ (D.trianglePerm a b c d))) = x.colour (D.edgeOf d)) (u : Fin 3) :
    y.colour (D'.edgeOf (Φ (chart a b c (u, 2)))) = !x.colour (D.edgeOf (chart a b c (u, 2))) := by
  -- the dart off the sides, at the previous crossing, whose arc arrives here after the move
  have h1 := hcol (chart a b c (u - 1, 3)) (not_isInner_chart_three hT (u - 1))
  rw [trianglePerm_chart hT, tauL_sub_one_three] at h1
  -- in `D`: that arc, a passage, the side of the triangle, a passage, the arc at our dart
  have e2 : chart a b c (u - 1, 3) = D.opp (chart a b c (u - 1, 1)) := chart_three_eq_opp _
  have e3 : D.edge (chart a b c (u - 1, 1)) = chart a b c (u, 0) := by
    rw [edge_chart hT (inner_one _), ehat_sub_one_one]
  have e4 : chart a b c (u, 2) = D.opp (chart a b c (u, 0)) := chart_two_eq_opp _
  have h2 : x.colour (D.edgeOf (chart a b c (u - 1, 3))) =
      x.colour (D.edgeOf (chart a b c (u, 2))) := by
    rw [e2, hx.colour_opp, ← D.edgeOf_edge (chart a b c (u - 1, 1)), e3, e4, hx.colour_opp]
  -- in `D'`: a single passage
  rw [e4, ← hopp, hy.colour_opp, h1, h2, e4]

/-- **The colours at a crossing of the triangle, at the dart before the corner dart.**  Let the
map `Φ` of darts commute with the passage across the crossings, and let `x` and `y` be
alternating enhanced states of `D` and `D'` such that the arc of `D` at every dart `d` off the
sides of the triangle with corners `a`, `b`, `c` has in `x` the colour that `y` gives the arc of
`D'` at the dart to which the exchange of passages and `Φ` carry `d`.  Then `x` and `y` give
opposite colours to the arcs at the dart before a corner dart and at its image under `Φ`. -/
theorem colour_chart_three_of_triangle (hT : IsTriangle D a b c)
    (hopp : ∀ d, D'.opp (Φ d) = Φ (D.opp d)) (hx : x.IsAlternating) (hy : y.IsAlternating)
    (hcol : ∀ d : D.Dart, ¬ IsInner a b c d →
      y.colour (D'.edgeOf (Φ (D.trianglePerm a b c d))) = x.colour (D.edgeOf d)) (u : Fin 3) :
    y.colour (D'.edgeOf (Φ (chart a b c (u, 3)))) = !x.colour (D.edgeOf (chart a b c (u, 3))) := by
  -- the dart off the sides, at the next crossing, whose arc arrives here after the move
  have h1 := hcol (chart a b c (u + 1, 2)) (not_isInner_chart_two hT (u + 1))
  rw [trianglePerm_chart hT, tauL_add_one_two] at h1
  -- in `D`: that arc, a passage, the side of the triangle, a passage, the arc at our dart
  have e2 : chart a b c (u + 1, 2) = D.opp (chart a b c (u + 1, 0)) := chart_two_eq_opp _
  have e3 : D.edge (chart a b c (u, 1)) = chart a b c (u + 1, 0) := by
    rw [edge_chart hT (inner_one _), ehat_one]
  have e4 : chart a b c (u, 3) = D.opp (chart a b c (u, 1)) := chart_three_eq_opp _
  have h2 : x.colour (D.edgeOf (chart a b c (u + 1, 2))) =
      x.colour (D.edgeOf (chart a b c (u, 3))) := by
    rw [e2, hx.colour_opp, ← e3, D.edgeOf_edge, e4, hx.colour_opp]
  -- in `D'`: a single passage
  rw [e4, ← hopp, hy.colour_opp, h1, h2, e4]

/-- **The oriented state across a triangle, for a map of darts.**  Let the map `Φ` from the
darts of `D` to the darts of `D'` commute with the rotation about the crossings and carry the
directions of an orientation `o` of `D` to those of an orientation `o'` of `D'`, and let `x` and
`y` be alternating enhanced states of `D` and `D'` such that the arc of `D` at every dart `d`
off the sides of the triangle with corners `a`, `b`, `c` has in `x` the colour that `y` gives
the arc of `D'` at the dart to which the exchange of passages and `Φ` carry `d`.  If the state
of `y` is the oriented state of `o'`, the state of `x` is the oriented state of `o`. -/
theorem EnhancedState.IsAlternating.state_eq_orientedState_of_triangle (hx : x.IsAlternating)
    (hy : y.IsAlternating) (hT : IsTriangle D a b c) (hrot : ∀ d, D'.rot (Φ d) = Φ (D.rot d))
    {o : D.Orientation} {o' : D'.Orientation} (hout : ∀ d, o'.out (Φ d) = o.out d)
    (hyo : y.state = D'.orientedState o')
    (hcol : ∀ d : D.Dart, ¬ IsInner a b c d →
      y.colour (D'.edgeOf (Φ (D.trianglePerm a b c d))) = x.colour (D.edgeOf d)) :
    x.state = D.orientedState o := by
  have hopp : ∀ d, D'.opp (Φ d) = Φ (D.opp d) := by
    intro d
    have h1 : ∀ (P : PD) (d : P.Dart), P.opp d = P.rot (P.rot d) :=
      fun P d => (Prod.ext rfl (add_assoc _ _ _) : P.rot (P.rot d) = P.opp d).symm
    rw [h1, h1, hrot, hrot]
  refine hx.state_eq_orientedState_of_colour hy hyo fun k => ?_
  by_cases hk : IsTri a b c ((k, 0) : D.Dart)
  · -- a crossing of the triangle: the colours at the two darts off the sides are exchanged
    obtain ⟨⟨u, j⟩, hu⟩ := hk
    have hk' : (chart a b c (u, 2)).1 = k := (congrArg Prod.fst hu).symm
    refine ⟨chart a b c (u, 2), Φ (chart a b c (u, 2)), true, hk', ?_, ?_, hout _, ?_⟩
    · rw [colour_chart_two_of_triangle hT hopp hx hy hcol, Bool.true_bne]
    · rw [hrot, rot_chart]
      exact (colour_chart_three_of_triangle hT hopp hx hy hcol u).trans (Bool.true_bne _).symm
    · rw [hrot, hout]
  · -- a crossing away from the triangle: the four arcs are common to the two diagrams
    have hk1 : ¬ IsTri a b c (D.rot (k, 0)) := fun h' =>
      hk (isTri_of_fst_eq (d := D.rot (k, 0)) rfl h')
    have hfix : ∀ d : D.Dart, ¬ IsTri a b c d →
        y.colour (D'.edgeOf (Φ d)) = x.colour (D.edgeOf d) := by
      intro d hd
      have h1 := hcol d fun h' => hd h'.isTri
      rwa [trianglePerm_of_not_isTri hd] at h1
    refine ⟨(k, 0), Φ (k, 0), false, rfl, ?_, ?_, hout _, ?_⟩
    · rw [hfix _ hk, Bool.false_bne]
    · rw [hrot, hfix _ hk1, Bool.false_bne]
    · rw [hrot, hout]

end Colours

variable {ι : Type*} {X Y : LabelledCode ι}

/-- **The oriented state across a triangle move, from the colours.**  Let `Y` be, up to a
relabelling that carries the directions, the code `X` with a strand moved across the triangle
with corners `a`, `b`, `c`, and let `x` and `y` be alternating enhanced states of `X` and `Y`
such that the arc of `X` at every dart `d` off the sides of the triangle has in `x` the colour
that `y` gives the arc of `Y` at the dart to which the exchange of passages and the relabelling
carry `d`.  If the state of `y` is the oriented state, so is the state of `x`. -/
theorem state_eq_orientedState_of_triangle {a b c : X.code.Dart}
    (hT : KhovanovR3.IsTriangle X.code a b c) {ρ : Equiv.Perm X.code.Dart}
    (hρ : ρ = X.code.trianglePerm a b c) {e : (X.code.conjEdge ρ).Crossing ≃ Y.code.Crossing}
    {r : (X.code.conjEdge ρ).Crossing → ZMod 4} (hiso : (X.code.conjEdge ρ).IsIsoVia Y.code e r)
    (hout : ∀ k i, Y.orient.out (e k, i + r k) = X.orient.out (k, i))
    {x : EnhancedState X.code} {y : EnhancedState Y.code} (hx : x.IsAlternating)
    (hy : y.IsAlternating) (hyo : y.state = Y.code.orientedState Y.orient)
    (hcol : ∀ d : X.code.Dart, ¬ KhovanovR3.IsInner a b c d →
      y.colour (Y.code.edgeOf (hiso.dartEquiv (ρ d))) = x.colour (X.code.edgeOf d)) :
    x.state = X.code.orientedState X.orient := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : X.code.Dart → Y.code.Dart, ∀ d, Φ d = hiso.dartEquiv d :=
    ⟨fun d => hiso.dartEquiv d, fun _ => rfl⟩
  have hrot : ∀ d, Y.code.rot (Φ d) = Φ (X.code.rot d) := fun d => by
    rw [hΦ, hΦ]
    exact hiso.rot_dartEquiv d
  have hout' : ∀ d, Y.orient.out (Φ d) = X.orient.out d := fun d => by
    rw [hΦ]
    exact hout d.1 d.2
  have hcol' : ∀ d : X.code.Dart, ¬ KhovanovR3.IsInner a b c d →
      y.colour (Y.code.edgeOf (Φ (X.code.trianglePerm a b c d))) =
        x.colour (X.code.edgeOf d) := fun d hd => by
    rw [hΦ, ← hρ]
    exact hcol d hd
  exact hx.state_eq_orientedState_of_triangle hy hT hrot hout' hyo hcol'

end KhovanovB
