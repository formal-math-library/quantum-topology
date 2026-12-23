import Canon.Lemmas.KhovanovR3.Triangle
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.FlipTriangle

section

/-!
# Moving a strand across a triangle: the circles of the two diagrams

Let `a`, `b`, `c` be the corner darts of a triangle of a diagram code `D`
(`KhovanovR3.IsTriangle`).  Moving a strand across the triangle carries the arcs of `D` along by
the exchange of passages `D.trianglePerm a b c`; the new arcs pair the darts of `D` by
`KhovanovR3.flipEdge`.  A diagram `D'` is the flipped diagram, relabelled, when a bijection `Φ`
of the darts carries this pairing to the arcs of `D'` and respects crossings, rotation and over
strands (`KhovanovR3.IsFlipVia`).

This file reads the exchange on the finite model of the triangle
(`KhovanovR3.trianglePerm_chart`), shows that `D'` again has a triangle, with corner darts the
images of the darts opposite to `a`, `b`, `c` (`KhovanovR3.IsFlipVia.isTriangle`), and compares
the circles of the states of the two diagrams: a state of `D` and a state of `D'` that agree away
from the triangle and connect the ends of the three strands in the same way have the same
circles through the darts off the triangle sides, when the darts are matched by the exchange of
passages followed by `Φ` (`KhovanovR3.IsFlipVia.onCircle_iff`).
-/

namespace KhovanovR3

open Diagram Relation LDart

variable {D : PD} {a b c : D.Dart}

theorem chart_zero (x : Fin 3) : chart a b c (x, 0) = corner a b c x := by
  show ((corner a b c x).1, (corner a b c x).2 + 0) = corner a b c x
  rw [add_zero]

theorem chart_three (x : Fin 3) : chart a b c (x, 3) = D.opp (D.rot (corner a b c x)) := by
  show ((corner a b c x).1, (corner a b c x).2 + 3) =
    ((corner a b c x).1, (corner a b c x).2 + 1 + 2)
  rw [add_assoc]
  rfl

/-- The exchange of passages of the model is the product of the six exchanges of darts. -/
theorem tauL_eq_swaps : ∀ u : LDart,
    Equiv.swap ((0, 1) : LDart) (1, 2) (Equiv.swap ((0, 3) : LDart) (1, 0)
      (Equiv.swap ((1, 1) : LDart) (2, 2) (Equiv.swap ((1, 3) : LDart) (2, 0)
        (Equiv.swap ((2, 1) : LDart) (0, 2) (Equiv.swap ((2, 3) : LDart) (0, 0) u))))) =
      tauL u := by
  decide

theorem trianglePerm_eq (D : PD) (a b c : D.Dart) :
    D.trianglePerm a b c =
      Equiv.swap (chart a b c (0, 1)) (chart a b c (1, 2)) *
      Equiv.swap (chart a b c (0, 3)) (chart a b c (1, 0)) *
      Equiv.swap (chart a b c (1, 1)) (chart a b c (2, 2)) *
      Equiv.swap (chart a b c (1, 3)) (chart a b c (2, 0)) *
      Equiv.swap (chart a b c (2, 1)) (chart a b c (0, 2)) *
      Equiv.swap (chart a b c (2, 3)) (chart a b c (0, 0)) := by
  rw [chart_zero, chart_zero, chart_zero, chart_three, chart_three, chart_three]
  rfl

/-- The exchange of passages, in the model. -/
theorem trianglePerm_chart (h : IsTriangle D a b c) (u : LDart) :
    D.trianglePerm a b c (chart a b c u) = chart a b c (tauL u) := by
  rw [trianglePerm_eq]
  simp only [Equiv.Perm.mul_apply, (chart_injective h).swap_apply]
  rw [tauL_eq_swaps]

/-- The exchange of passages fixes the darts away from the triangle. -/
theorem trianglePerm_of_not_isTri {d : D.Dart} (hd : ¬ IsTri a b c d) :
    D.trianglePerm a b c d = d := by
  have hne : ∀ u, d ≠ chart a b c u := fun u e => hd ⟨u, e⟩
  rw [trianglePerm_eq]
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
    Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
    Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]

theorem trianglePerm_trianglePerm (h : IsTriangle D a b c) (d : D.Dart) :
    D.trianglePerm a b c (D.trianglePerm a b c d) = d := by
  by_cases hd : IsTri a b c d
  · obtain ⟨u, rfl⟩ := hd
    rw [trianglePerm_chart h, trianglePerm_chart h, tauL_tauL]
  · rw [trianglePerm_of_not_isTri hd, trianglePerm_of_not_isTri hd]

theorem trianglePerm_symm_apply (h : IsTriangle D a b c) (d : D.Dart) :
    (D.trianglePerm a b c).symm d = D.trianglePerm a b c d := by
  rw [Equiv.symm_apply_eq, trianglePerm_trianglePerm h]

/-- The arcs of the diagram with a strand moved across the triangle, as a pairing of the darts
of `D`: the arcs of `D` carried along by the exchange of passages. -/
def flipEdge (D : PD) (a b c : D.Dart) (d : D.Dart) : D.Dart :=
  D.trianglePerm a b c (D.edge (D.trianglePerm a b c d))

/-- The sides of the triangle of the flipped diagram, in the model of the original triangle. -/
theorem flipEdge_chart (h : IsTriangle D a b c) {u : LDart} (hu : inner u = true) :
    flipEdge D a b c (chart a b c (sh u)) = chart a b c (sh (ehat u)) := by
  unfold flipEdge
  rw [trianglePerm_chart h, edge_chart h ((inner_tauL_sh u).trans hu), trianglePerm_chart h,
    tauL_ehat_tauL_sh u hu]

theorem isOver_opp (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  have h1 := D.isOver_rot d.1 d.2
  have h2 := D.isOver_rot d.1 (d.2 + 1)
  rw [h1, Bool.not_not, add_assoc] at h2
  exact h2

/-- A state of a diagram and a state of the diagram with the triangle flipped, which agree away
from the triangle and whose smoothings connect the ends of the three strands in the same way,
have the same circles through the darts off the sides of the triangle, the darts of the two
diagrams being matched by the exchange of passages.  Here the flipped diagram is given by its
arcs `KhovanovR3.flipEdge` on the darts of `D`. -/
theorem onCircle_iff_flipEdge (h : IsTriangle D a b c) {s s' : D.State}
    (hs : ∀ k, k ≠ a.1 → k ≠ b.1 → k ≠ c.1 → s k = s' k)
    (hκ : Corr (cutBits D a b c s) (cutBits D a b c s'))
    {x y : D.Dart} (hx : ¬ IsInner a b c x) (hy : ¬ IsInner a b c y) :
    OnCircle D s x y ↔
      EqvGen (fun u w => w = flipEdge D a b c u ∨ w = D.smooth s' u)
        (D.trianglePerm a b c x) (D.trianglePerm a b c y) := by
  have stepA : EqvGen (fun u w => w = flipEdge D a b c u ∨ w = D.smooth s' u)
        (D.trianglePerm a b c x) (D.trianglePerm a b c y) ↔
      EqvGen (fun u w => w = D.edge u ∨
        w = D.trianglePerm a b c (D.smooth s' (D.trianglePerm a b c u))) x y := by
    refine eqvGen_map_iff (D.trianglePerm a b c) (D.trianglePerm a b c).injective ?_ ?_ x y
    · rintro u w (rfl | rfl)
      · left
        unfold flipEdge
        rw [trianglePerm_trianglePerm h]
      · right
        rw [trianglePerm_trianglePerm h]
    · rintro u w (rfl | rfl)
      · refine ⟨D.trianglePerm a b c u, D.trianglePerm a b c (flipEdge D a b c u),
          (trianglePerm_trianglePerm h u).symm, (trianglePerm_trianglePerm h _).symm, Or.inl ?_⟩
        unfold flipEdge
        rw [trianglePerm_trianglePerm h]
      · exact ⟨D.trianglePerm a b c u, D.trianglePerm a b c (D.smooth s' u),
          (trianglePerm_trianglePerm h u).symm, (trianglePerm_trianglePerm h _).symm,
          Or.inr (by rw [trianglePerm_trianglePerm h])⟩
  rw [stepA]
  refine eqvGen_congr_outer h (smooth_chart s) (m' := sigF (cutBits D a b c s')) ?_
    (fun d => not_isTri_smooth s) ?_ (fun u w hu hw => eqvGen_rel_congr_of_corr hκ hu hw) hx hy
  · intro u
    rw [trianglePerm_chart h, smooth_chart, trianglePerm_chart h]
    rfl
  · intro d hd
    rw [trianglePerm_of_not_isTri hd, trianglePerm_of_not_isTri (not_isTri_smooth s' hd)]
    refine smooth_congr ?_
    rw [isTri_iff_fst] at hd
    exact hs d.1 (fun e => hd (Or.inl e)) (fun e => hd (Or.inr (Or.inl e)))
      (fun e => hd (Or.inr (Or.inr e)))

/-- The diagram `D'` is the diagram `D` with a strand moved across the triangle with corner
darts `a`, `b`, `c`, relabelled: the bijection `Φ` of the darts covers the bijection `e` of the
crossings, commutes with the rotation about the crossings, carries the arcs of the flipped
diagram to the arcs of `D'` and over strands to over strands. -/
structure IsFlipVia (D D' : PD) (a b c : D.Dart) (e : D.Crossing ≃ D'.Crossing)
    (Φ : D.Dart ≃ D'.Dart) : Prop where
  fst : ∀ d, (Φ d).1 = e d.1
  rot : ∀ d, D'.rot (Φ d) = Φ (D.rot d)
  edge : ∀ d, D'.edge (Φ d) = Φ (flipEdge D a b c d)
  isOver : ∀ d, D'.isOver (Φ d) = D.isOver d

namespace IsFlipVia

variable {D' : PD} {e : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

/-- `Φ` commutes with every rotation about the crossings. -/
theorem add (hF : IsFlipVia D D' a b c e Φ) (d : D.Dart) (i : ZMod 4) :
    (((Φ d).1, (Φ d).2 + i) : D'.Dart) = Φ (d.1, d.2 + i) := by
  have h1 : ∀ d : D.Dart, (((Φ d).1, (Φ d).2 + 1) : D'.Dart) = Φ (d.1, d.2 + 1) := hF.rot
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 0 + 1 ∨ i = 0 + 1 + 1 ∨ i = 0 + 1 + 1 + 1 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · rw [add_zero, add_zero]
  · rw [zero_add]
    exact h1 d
  · rw [zero_add, ← add_assoc, ← add_assoc]
    rw [← h1 (d.1, d.2 + 1), ← h1 d]
  · rw [zero_add, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
    rw [← h1 (d.1, d.2 + 1 + 1), ← h1 (d.1, d.2 + 1), ← h1 d]

theorem opp (hF : IsFlipVia D D' a b c e Φ) (d : D.Dart) : D'.opp (Φ d) = Φ (D.opp d) :=
  hF.add d 2

/-- `Φ` carries the smoothing of a state of `D'`, read on the crossings of `D`, to the smoothing
of that state. -/
theorem smooth (hF : IsFlipVia D D' a b c e Φ) (s' : D'.State) (d : D.Dart) :
    D'.smooth s' (Φ d) = Φ (D.smooth (s' ∘ e) d) := by
  have e1 : (D'.isOver (Φ d) = s' (Φ d).1) ↔ (D.isOver d = (s' ∘ e) d.1) := by
    rw [hF.isOver, hF.fst]
    rfl
  by_cases hc : D.isOver d = (s' ∘ e) d.1
  · have e2 : D'.smooth s' (Φ d) = ((Φ d).1, (Φ d).2 + 1) := if_pos (e1.2 hc)
    have e3 : D.smooth (s' ∘ e) d = (d.1, d.2 + 1) := if_pos hc
    rw [e2, e3, hF.add]
  · have e2 : D'.smooth s' (Φ d) = ((Φ d).1, (Φ d).2 - 1) := if_neg (fun h' => hc (e1.1 h'))
    have e3 : D.smooth (s' ∘ e) d = (d.1, d.2 - 1) := if_neg hc
    rw [e2, e3, sub_eq_add_neg, sub_eq_add_neg, hF.add]

/-- The darts of the model of the triangle of `D'`. -/
theorem chart_eq (hF : IsFlipVia D D' a b c e Φ) (u : LDart) :
    chart (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) u = Φ (chart a b c (sh u)) := by
  obtain ⟨x, i⟩ := u
  have key : ∀ d : D.Dart, (((Φ (D.opp d)).1, (Φ (D.opp d)).2 + i) : D'.Dart) =
      Φ (d.1, d.2 + (i + 2)) := by
    intro d
    rw [hF.add]
    show Φ (d.1, d.2 + 2 + i) = _
    rw [add_assoc, add_comm 2 i]
  match x with
  | 0 => exact key a
  | 1 => exact key b
  | 2 => exact key c

/-- The flipped diagram has a triangle, whose corner darts are the images of the darts opposite
to the corner darts of the original triangle. -/
theorem isTriangle (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c) :
    IsTriangle D' (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) where
  ne_ab := by
    rw [hF.fst, hF.fst]
    exact fun h' => h.ne_ab (e.injective h')
  ne_bc := by
    rw [hF.fst, hF.fst]
    exact fun h' => h.ne_bc (e.injective h')
  ne_ac := by
    rw [hF.fst, hF.fst]
    exact fun h' => h.ne_ac (e.injective h')
  edge_a := by
    have h1 := flipEdge_chart h (u := (0, 1)) (by decide)
    have e1 : chart a b c (sh (0, 1)) = D.rot (D.opp a) := by
      show ((a.1, a.2 + (1 + 2)) : D.Dart) = (a.1, a.2 + 2 + 1)
      rw [add_assoc]
      rfl
    have e2 : chart a b c (sh (ehat (0, 1))) = D.opp b := by
      show ((b.1, b.2 + (0 + 2)) : D.Dart) = (b.1, b.2 + 2)
      rw [zero_add]
    rw [hF.rot, hF.edge, ← e1, h1, e2]
  edge_b := by
    have h1 := flipEdge_chart h (u := (1, 1)) (by decide)
    have e1 : chart a b c (sh (1, 1)) = D.rot (D.opp b) := by
      show ((b.1, b.2 + (1 + 2)) : D.Dart) = (b.1, b.2 + 2 + 1)
      rw [add_assoc]
      rfl
    have e2 : chart a b c (sh (ehat (1, 1))) = D.opp c := by
      show ((c.1, c.2 + (0 + 2)) : D.Dart) = (c.1, c.2 + 2)
      rw [zero_add]
    rw [hF.rot, hF.edge, ← e1, h1, e2]
  edge_c := by
    have h1 := flipEdge_chart h (u := (2, 1)) (by decide)
    have e1 : chart a b c (sh (2, 1)) = D.rot (D.opp c) := by
      show ((c.1, c.2 + (1 + 2)) : D.Dart) = (c.1, c.2 + 2 + 1)
      rw [add_assoc]
      rfl
    have e2 : chart a b c (sh (ehat (2, 1))) = D.opp a := by
      show ((a.1, a.2 + (0 + 2)) : D.Dart) = (a.1, a.2 + 2)
      rw [zero_add]
    rw [hF.rot, hF.edge, ← e1, h1, e2]

/-- A state of the flipped diagram cuts the corners of its triangle that it cuts, read on the
crossings of `D`, in the original triangle. -/
theorem cutBits_eq (hF : IsFlipVia D D' a b c e Φ) (s' : D'.State) :
    cutBits D' (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) s' = cutBits D a b c (s' ∘ e) := by
  have key : ∀ d : D.Dart, (D'.isOver (Φ (D.opp d)) == s' (Φ (D.opp d)).1) =
      (D.isOver d == (s' ∘ e) d.1) := by
    intro d
    rw [hF.isOver, hF.fst, isOver_opp]
    rfl
  funext x
  match x with
  | 0 => exact key a
  | 1 => exact key b
  | 2 => exact key c

/-- The exchange of passages followed by `Φ` matches the darts on the sides of the two
triangles. -/
theorem isInner_iff (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c) (d : D.Dart) :
    IsInner (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) (Φ (D.trianglePerm a b c d)) ↔
      IsInner a b c d := by
  constructor
  · rintro ⟨v, hv, hd⟩
    rw [hF.chart_eq] at hd
    refine ⟨tauL (sh v), (inner_tauL_sh v).trans hv, ?_⟩
    rw [← trianglePerm_chart h, ← Φ.injective hd, trianglePerm_trianglePerm h]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨sh (tauL u), (inner_sh_tauL u).trans hu, ?_⟩
    rw [hF.chart_eq, sh_sh, trianglePerm_chart h]

/-- The circles of a state of the flipped diagram, read on the darts of `D`. -/
theorem onCircle_map_iff (hF : IsFlipVia D D' a b c e Φ) (s' : D'.State) (x y : D.Dart) :
    OnCircle D' s' (Φ x) (Φ y) ↔
      EqvGen (fun u w => w = flipEdge D a b c u ∨ w = D.smooth (s' ∘ e) u) x y := by
  refine eqvGen_map_iff Φ Φ.injective ?_ ?_ x y
  · rintro u w (rfl | rfl)
    · exact Or.inl (hF.edge u).symm
    · exact Or.inr (hF.smooth s' u).symm
  · rintro u w (rfl | rfl)
    · exact ⟨Φ.symm u, Φ.symm (D'.edge u), (Φ.apply_symm_apply u).symm,
        (Φ.apply_symm_apply _).symm, Or.inl (by
          apply Φ.injective
          rw [Φ.apply_symm_apply, ← hF.edge, Φ.apply_symm_apply])⟩
    · exact ⟨Φ.symm u, Φ.symm (D'.smooth s' u), (Φ.apply_symm_apply u).symm,
        (Φ.apply_symm_apply _).symm, Or.inr (by
          apply Φ.injective
          rw [Φ.apply_symm_apply, ← hF.smooth, Φ.apply_symm_apply])⟩

/-- A state `s` of a diagram and a state `s'` of the diagram with the triangle flipped, which
agree away from the triangle and whose smoothings connect the ends of the three strands in the
same way, have the same circles through the darts off the sides of the triangle, the darts of
the two diagrams being matched by the exchange of passages followed by `Φ`. -/
theorem onCircle_iff (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c) {s : D.State}
    {s' : D'.State} (hs : ∀ k, k ≠ a.1 → k ≠ b.1 → k ≠ c.1 → s k = s' (e k))
    (hκ : Corr (cutBits D a b c s) (cutBits D a b c (s' ∘ e)))
    {x y : D.Dart} (hx : ¬ IsInner a b c x) (hy : ¬ IsInner a b c y) :
    OnCircle D s x y ↔
      OnCircle D' s' (Φ (D.trianglePerm a b c x)) (Φ (D.trianglePerm a b c y)) := by
  rw [hF.onCircle_map_iff]
  exact onCircle_iff_flipEdge h hs hκ hx hy

end IsFlipVia

end KhovanovR3


end

section

/-
The arcs on and off the sides of a triangle of a link diagram.
-/

/-!
# The arcs on and off the sides of a triangle

Let `a`, `b`, `c` be the corner darts of a triangle of a diagram code `D`
(`KhovanovR3.IsTriangle`).  This file names the arcs on the three sides of the triangle
(`KhovanovR3.innerEdges`), a parametrisation of the other arcs by the darts off the sides and
the components without crossings (`KhovanovR3.Outer`, `KhovanovR3.outerEdge`), and the arcs of
the diagram with a strand moved across the triangle that correspond to them
(`KhovanovR3.flipOuterEdge`).  The circles of the states of the two diagrams are compared along
these common points.
-/

namespace KhovanovR3

open Diagram

variable {D D' : PD}

/-- The arcs on the three sides of the triangle with corner darts `a`, `b`, `c`. -/
def innerEdges (D : PD) (a b c : D.Dart) : Set D.Edge :=
  {x | ∃ d, IsInner a b c d ∧ x = D.edgeOf d}

/-- The points common to a diagram and to the diagram with a strand moved across a triangle: the
darts off the sides of the triangle and the components without crossings. -/
abbrev Outer (D : PD) (a b c : D.Dart) : Type :=
  {d : D.Dart // ¬ IsInner a b c d} ⊕ Fin D.loops

/-- The arc of the diagram through a common point. -/
def outerEdge (D : PD) (a b c : D.Dart) : Outer D a b c → D.Edge :=
  Sum.elim (fun d => D.edgeOf d.1) Sum.inr

/-- The arc through a common point in a diagram `D'` that is, by the bijection `Φ` of the darts,
the diagram `D` with a strand moved across the triangle: the dart is carried along by the
exchange of passages and then by `Φ`. -/
def flipOuterEdge {a b c : D.Dart} (Φ : D.Dart ≃ D'.Dart) (hl : D.loops = D'.loops) :
    Outer D a b c → D'.Edge :=
  Sum.elim (fun d => D'.edgeOf (Φ (D.trianglePerm a b c d.1))) fun i => Sum.inr (Fin.cast hl i)

end KhovanovR3


end

section

/-!
# Relabellings of a flipped triangle

A relabelling of the diagram `D.flipTriangle a b c` onto a diagram `D'`, in the sense of
`Diagram.PD.IsIsoVia`, presents `D'` as the diagram `D` with a strand moved across the triangle,
in the sense of `KhovanovR3.IsFlipVia`.  The flipped diagram is the diagram `D` with its arcs
carried along by the exchange of passages (`Diagram.PD.conjEdge`); the statement is proved for
arcs carried along by a permutation `ρ` that is only known to be equal to the exchange of
passages.
-/

namespace KhovanovR3

open Diagram

variable {D : PD} {a b c : D.Dart}

/-- A relabelling of the diagram `D` with its arcs carried along by the exchange of passages at
a triangle presents its target as `D` with a strand moved across the triangle. -/
theorem isFlipVia_of_conjEdge (h : IsTriangle D a b c) {ρ : Equiv.Perm D.Dart}
    (hρ : ρ = D.trianglePerm a b c) {D' : PD} {e : (D.conjEdge ρ).Crossing ≃ D'.Crossing}
    {r : (D.conjEdge ρ).Crossing → ZMod 4} (hiso : (D.conjEdge ρ).IsIsoVia D' e r) :
    IsFlipVia D D' a b c e hiso.dartEquiv where
  fst _ := rfl
  rot d := hiso.rot_dartEquiv d
  edge d := by
    have hp : D.ConjPlanar ρ := by
      rw [hρ]
      exact PD.conjPlanar_trianglePerm h.ne_ab h.ne_bc h.ne_ac h.edge_a h.edge_b h.edge_c
    have h1 : D'.edge (hiso.dartEquiv d) = hiso.dartEquiv (ρ (D.edge (ρ.symm d))) := by
      rw [← D.conjEdge_edge hp]
      exact hiso.edge_dartEquiv d
    have h2 : ρ (D.edge (ρ.symm d)) = flipEdge D a b c d := by
      rw [hρ, trianglePerm_symm_apply h]
      rfl
    exact h1.trans (congrArg hiso.dartEquiv h2)
  isOver d := hiso.isOver_dartEquiv d

/-- A diagram related by a relabelling to the diagram `D` with a strand moved across a triangle
is, for a suitable matching of crossings and darts, the flipped diagram in the sense of
`KhovanovR3.IsFlipVia`; it has as many components without crossings as `D`. -/
theorem exists_isFlipVia (h : IsTriangle D a b c) {D' : PD}
    (hiso : (D.flipTriangle a b c).Iso D') :
    ∃ (e : D.Crossing ≃ D'.Crossing) (Φ : D.Dart ≃ D'.Dart),
      IsFlipVia D D' a b c e Φ ∧ D.loops = D'.loops := by
  rw [D.flipTriangle_eq_conjEdge a b c] at hiso
  generalize hρ : D.trianglePerm a b c = ρ at hiso
  obtain ⟨e, r, hiso'⟩ := (PD.iso_iff _ _).1 hiso
  exact ⟨e, hiso'.dartEquiv, isFlipVia_of_conjEdge h hρ.symm hiso', hiso'.loops_eq⟩

end KhovanovR3


end
