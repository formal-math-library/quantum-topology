/-
The triangle of a planar link diagram in its cube of circles.
-/
import Canon.Lemmas.KhovanovR3.Flip
import Canon.Lemmas.KhovanovR3.TriangleCube
import Canon.Lemmas.Khovanov.BigonDiagram

/-!
# The triangle of a planar diagram in its cube of circles

Let `a`, `b`, `c` be the corner darts of a triangular face of a planar diagram code `D`
(`KhovanovR3.IsTriangle`).  The cube of circles of `D` has as points the arcs of `D`, as circles
of a state `s` the circles `D.Circle s`, and as marked points of a crossing `k` the arcs through
the darts `(k, 0)` and `(k, 2)`.  In this cube the three crossings of the triangle, taken in an
order in which the corner dart of the first lies on the overcrossing strand and the corner dart
of the second on the undercrossing strand, form a triangle in the sense of
`KhovanovR3.IsTriangleCube`, with the arcs on the sides of the triangle
(`KhovanovR3.innerEdges`) as inner points: a state that resolves the first crossing by `1`, the
second by `0` and the third as its corner dart prescribes cuts all three corners, so that the
three sides form a circle of their own.

## Main results

* `KhovanovR3.circleOf_edgeOf_eq_iff`: the arcs through two darts lie on one circle of a state
  exactly when the darts do;
* `KhovanovR3.edgeOf_mem_sides_iff`: the arc through a dart is a side of the triangle exactly
  when the dart lies on a side;
* `KhovanovR3.isInner_corner_iff`: the darts on the sides of the triangle at one of its
  crossings are the corner dart and the next one;
* `KhovanovR3.isTriangleCube_of_isTriangle`: the triangle of the cube of circles.
-/

namespace KhovanovR3

open Diagram Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes LDart

variable {D : PD} {a b c : D.Dart}

/-- The arcs through two darts lie on one circle of a state exactly when the darts do. -/
theorem circleOf_edgeOf_eq_iff (D : PD) (s : D.State) (d d' : D.Dart) :
    D.circleOf s (D.edgeOf d) = D.circleOf s (D.edgeOf d') ↔ OnCircle D s d d' := by
  rw [PD.circleOf_edgeOf, PD.circleOf_edgeOf, PD.dartCircle_eq_iff, onCircle_iff_circleRel]

/-- The arc through a dart is a side of the triangle exactly when the dart lies on a side. -/
theorem edgeOf_mem_sides_iff (h : IsTriangle D a b c) (d : D.Dart) :
    D.edgeOf d ∈ innerEdges D a b c ↔ IsInner a b c d := by
  constructor
  · rintro ⟨d', hd', he⟩
    rcases (edgeOf_eq_edgeOf_iff d d').1 he with rfl | rfl
    · exact hd'
    · exact (isInner_edge_iff h d).1 hd'
  · intro hd
    exact ⟨d, hd, rfl⟩

/-- The darts on the sides of the triangle at one of its crossings are the corner dart and the
next dart counterclockwise. -/
theorem isInner_corner_iff (h : IsTriangle D a b c) (x : Fin 3) (i : ZMod 4) :
    IsInner a b c ((corner a b c x).1, i) ↔
      i = (corner a b c x).2 ∨ i = (corner a b c x).2 + 1 := by
  constructor
  · rintro ⟨⟨y, i'⟩, hu, hd⟩
    have h1 : (corner a b c x).1 = (corner a b c y).1 := (Prod.ext_iff.1 hd).1
    have hxy : x = y := corner_fst_injective h h1
    subst hxy
    have h2 : i = (corner a b c x).2 + i' := (Prod.ext_iff.1 hd).2
    have hi : i' = 0 ∨ i' = 1 := by
      unfold LDart.inner at hu
      simpa using hu
    rcases hi with rfl | rfl
    · exact Or.inl (by rw [h2, add_zero])
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · refine ⟨(x, 0), rfl, ?_⟩
      show _ = ((corner a b c x).1, (corner a b c x).2 + 0)
      rw [add_zero]
    · exact ⟨(x, 1), rfl, rfl⟩

/-- Exactly one of the two marked arcs of a crossing of the triangle is a side of the
triangle. -/
theorem sides_marked (h : IsTriangle D a b c) (x : Fin 3) :
    (D.edgeOf ((corner a b c x).1, 0) ∈ innerEdges D a b c ∧
        D.edgeOf ((corner a b c x).1, 2) ∉ innerEdges D a b c) ∨
      (D.edgeOf ((corner a b c x).1, 2) ∈ innerEdges D a b c ∧
        D.edgeOf ((corner a b c x).1, 0) ∉ innerEdges D a b c) := by
  rw [edgeOf_mem_sides_iff h, edgeOf_mem_sides_iff h, isInner_corner_iff h, isInner_corner_iff h]
  have key : ∀ j : ZMod 4, ((0 = j ∨ 0 = j + 1) ∧ ¬ (2 = j ∨ 2 = j + 1)) ∨
      ((2 = j ∨ 2 = j + 1) ∧ ¬ (0 = j ∨ 0 = j + 1)) := by decide
  exact key _

/-- **The triangle of a planar diagram, in its cube of circles.**  Let `a`, `b`, `c` be the
corner darts of a triangular face of a planar diagram, and let the corners be listed so that the
corner dart of the first lies on the overcrossing strand of its crossing and the corner dart of
the second on the undercrossing strand.  Then the three crossings form a triangle of the cube of
circles of the diagram, the inner points being the arcs on the sides of the triangle: they form
a circle of their own in the states that resolve the first crossing by `1`, the second by `0`
and the third by `1` exactly when its corner dart lies on the overcrossing strand. -/
theorem isTriangleCube_of_isTriangle (h : IsTriangle D a b c) (hD : D.IsPlanar)
    {x₁ x₂ x₃ : Fin 3} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ho1 : D.isOver (corner a b c x₁) = true) (ho2 : D.isOver (corner a b c x₂) = false) :
    IsTriangleCube D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      (corner a b c x₁).1 (corner a b c x₂).1 (corner a b c x₃).1 (D.isOver (corner a b c x₃))
      (innerEdges D a b c) := by
  have hinj := corner_fst_injective h
  have hall : ∀ x : Fin 3, x = x₁ ∨ x = x₂ ∨ x = x₃ := by
    have key : ∀ y₁ y₂ y₃ : Fin 3, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ∀ x : Fin 3, x = y₁ ∨ x = y₂ ∨ x = y₃ := by decide
    exact key x₁ x₂ x₃ h12 h13 h23
  refine ⟨D.circleOf_surjective, fun e => h12 (hinj e), fun e => h13 (hinj e),
    fun e => h23 (hinj e), ?_, ?_, sides_marked h x₁, sides_marked h x₂, sides_marked h x₃, ?_,
    fun s k hs => mergeOrSplit_of_forall D.circleOf _ _
      (fun s k hs => hD.circleOf_merge_or_split s k hs) s _ k hs rfl⟩
  · exact ⟨D.edgeOf ((corner a b c x₁).1, (corner a b c x₁).2), (edgeOf_mem_sides_iff h _).2
      ((isInner_corner_iff h x₁ _).2 (Or.inl rfl))⟩
  · -- the states that cut all three corners
    intro s hs1 hs2 hs3
    have hcut : ∀ x : Fin 3, cutBits D a b c s x = true := by
      intro x
      show (D.isOver (corner a b c x) == s (corner a b c x).1) = true
      rcases hall x with rfl | rfl | rfl
      · rw [ho1, hs1]
        rfl
      · rw [ho2, hs2]
        rfl
      · rw [hs3]
        exact beq_self_eq_true _
    rintro w ⟨d, hd, rfl⟩ y
    refine PD.edge_cases D (motive := fun y => D.circleOf s (D.edgeOf d) = D.circleOf s y ↔
      y ∈ innerEdges D a b c) (fun d' => ?_) (fun i => ?_) y
    · rw [circleOf_edgeOf_eq_iff, edgeOf_mem_sides_iff h,
        onCircle_inner_iff h s (hcut 0) (hcut 1) (hcut 2) hd]
    · constructor
      · intro e
        exact absurd e (D.dartCircle_ne_loopCircle s d i)
      · rintro ⟨d', -, e⟩
        exact absurd e Sum.inr_ne_inl
  · -- the other crossings
    intro k hk1 hk2 hk3
    have hout : ∀ i : ZMod 4, ¬ IsInner a b c ((k, i) : D.Dart) := by
      rintro i ⟨u, -, hu⟩
      have h1 : k = (corner a b c u.1).1 := (Prod.ext_iff.1 hu).1
      rcases hall u.1 with e | e | e
      · exact hk1 (e ▸ h1)
      · exact hk2 (e ▸ h1)
      · exact hk3 (e ▸ h1)
    exact ⟨fun hp => hout 0 ((edgeOf_mem_sides_iff h _).1 hp),
      fun hq => hout 2 ((edgeOf_mem_sides_iff h _).1 hq)⟩

end KhovanovR3
