/-
The circles of the states of two diagrams that differ by a move of a strand across a triangle.
-/
import Canon.Lemmas.KhovanovR3.EdgeTransfer
import Canon.Lemmas.KhovanovR3.Flip
import Canon.Lemmas.KhovanovR3.TriangleDiagram

/-!
# The circles of two diagrams that differ by a move across a triangle

Let `a`, `b`, `c` be the corner darts of a triangle of a diagram code `D`
(`KhovanovR3.IsTriangle`), and let `D'` be the diagram with a strand moved across the triangle,
relabelled by a bijection `e` of the crossings and a bijection `Φ` of the darts
(`KhovanovR3.IsFlipVia`).  The arcs of `D` off the sides of the triangle and the components
without crossings correspond to arcs of `D'` (`KhovanovR3.outerEdge`,
`KhovanovR3.flipOuterEdge`).  This file shows that, along these common points, the circles of a
state of `D` match the circles of a state of `D'` (`KhovanovR3.Matches`) whenever the two states
agree away from the triangle, connect the ends of the three strands in the same way, and do not
close the triangle into a circle of its own.

## Main results

* `KhovanovR3.outerEdge_notMem`, `KhovanovR3.exists_outerEdge_eq`,
  `KhovanovR3.IsFlipVia.flipOuterEdge_notMem`, `KhovanovR3.IsFlipVia.exists_flipOuterEdge_eq`:
  the common points are the arcs that are not sides of the triangle, in both diagrams;
* `KhovanovR3.IsFlipVia.matches_outerEdge`: the general statement;
* `KhovanovR3.IsFlipVia.matches_of_cuts_eq_one`: a state that cuts exactly one corner matches the
  same state of the other diagram;
* `KhovanovR3.IsFlipVia.matches_kept`, `KhovanovR3.IsFlipVia.matches_open`: the two families of
  states that survive the cancellation of the triangle in the cube of circles: with the corners
  listed as in `KhovanovR3.isTriangleCube_of_isTriangle`, the states `(0, 1, b₃)` match
  themselves, and the states in which the third crossing is resolved by `!b₃` match the states
  with the resolutions of the first two crossings exchanged.
-/

namespace KhovanovR3

open Diagram Function LDart

variable {D D' : PD} {a b c : D.Dart} {e : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

/-- A smoothing that leaves some corner uncut does not cut all three corners. -/
theorem not_all_cut_of_eq_false {κ : Fin 3 → Bool} {x : Fin 3} (hx : κ x = false) :
    ¬ (κ 0 = true ∧ κ 1 = true ∧ κ 2 = true) := by
  rintro ⟨h0, h1, h2⟩
  match x, hx with
  | 0, hx => exact Bool.noConfusion (hx.symm.trans h0)
  | 1, hx => exact Bool.noConfusion (hx.symm.trans h1)
  | 2, hx => exact Bool.noConfusion (hx.symm.trans h2)

/-- The number of corners that a smoothing cuts, with the corners listed in any order. -/
theorem cuts_eq_of_ne : ∀ (κ : Fin 3 → Bool) (x₁ x₂ x₃ : Fin 3), x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
    cuts κ = (κ x₁).toNat + (κ x₂).toNat + (κ x₃).toNat :=
  forall_kappa (by decide)

/-- A smoothing that cuts exactly one corner does not cut all three. -/
theorem not_all_cut_of_cuts_eq_one {κ : Fin 3 → Bool} (h : cuts κ = 1) :
    ¬ (κ 0 = true ∧ κ 1 = true ∧ κ 2 = true) := by
  rintro ⟨h0, h1, h2⟩
  unfold cuts at h
  rw [h0, h1, h2] at h
  exact absurd h (by decide)

/-- Unless a state cuts all three corners of the triangle, every circle of the state passes
through an arc off the sides of the triangle or is a component without crossings. -/
theorem exists_outerEdge_circleOf (h : IsTriangle D a b c) (s : D.State)
    (hκ : ¬ (cutBits D a b c s 0 = true ∧ cutBits D a b c s 1 = true ∧
      cutBits D a b c s 2 = true)) (x : D.Edge) :
    ∃ y : Outer D a b c, D.circleOf s x = D.circleOf s (outerEdge D a b c y) := by
  refine PD.edge_cases D (motive := fun x => ∃ y : Outer D a b c,
    D.circleOf s x = D.circleOf s (outerEdge D a b c y)) (fun d => ?_)
    (fun i => ⟨Sum.inr i, rfl⟩) x
  by_cases hd : IsInner a b c d
  · obtain ⟨y, hy, hdy⟩ := exists_outer_onCircle h s hκ hd
    exact ⟨Sum.inl ⟨y, hy⟩, (circleOf_edgeOf_eq_iff D s d y).2 hdy⟩
  · exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩

/-- An arc through a common point is not a side of the triangle. -/
theorem outerEdge_notMem (h : IsTriangle D a b c) (y : Outer D a b c) :
    outerEdge D a b c y ∉ innerEdges D a b c := by
  rcases y with ⟨d, hd⟩ | i
  · exact fun hmem => hd ((edgeOf_mem_sides_iff h d).1 hmem)
  · rintro ⟨d, -, hd⟩
    exact absurd hd Sum.inr_ne_inl

/-- Every arc that is not a side of the triangle passes through a common point. -/
theorem exists_outerEdge_eq (h : IsTriangle D a b c) {x : D.Edge}
    (hx : x ∉ innerEdges D a b c) : ∃ y, outerEdge D a b c y = x := by
  revert hx
  refine PD.edge_cases D (motive := fun x => x ∉ innerEdges D a b c →
    ∃ y, outerEdge D a b c y = x) (fun d hd => ?_) (fun i _ => ⟨Sum.inr i, rfl⟩) x
  exact ⟨Sum.inl ⟨d, fun hin => hd ((edgeOf_mem_sides_iff h d).2 hin)⟩, rfl⟩

namespace IsFlipVia

/-- Unless a state of the flipped diagram cuts all three corners of its triangle, every circle of
the state passes through an arc that corresponds to an arc of `D` off the sides of the triangle,
or is a component without crossings. -/
theorem exists_flipOuterEdge_circleOf (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) (s' : D'.State)
    (hκ : ¬ (cutBits D a b c (s' ∘ e) 0 = true ∧ cutBits D a b c (s' ∘ e) 1 = true ∧
      cutBits D a b c (s' ∘ e) 2 = true)) (x : D'.Edge) :
    ∃ y : Outer D a b c, D'.circleOf s' x = D'.circleOf s' (flipOuterEdge Φ hl y) := by
  have hback : ∀ d' : D'.Dart,
      Φ (D.trianglePerm a b c (D.trianglePerm a b c (Φ.symm d'))) = d' := by
    intro d'
    rw [trianglePerm_trianglePerm h, Φ.apply_symm_apply]
  refine PD.edge_cases D' (motive := fun x => ∃ y : Outer D a b c,
    D'.circleOf s' x = D'.circleOf s' (flipOuterEdge Φ hl y)) (fun d' => ?_) (fun i => ?_) x
  · by_cases hd : IsInner a b c (D.trianglePerm a b c (Φ.symm d'))
    · have hin : IsInner (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) d' := by
        have := (hF.isInner_iff h _).2 hd
        rwa [hback] at this
      obtain ⟨y', hy', hdy'⟩ := exists_outer_onCircle (hF.isTriangle h) s'
        (by rw [hF.cutBits_eq]; exact hκ) hin
      have hy : ¬ IsInner a b c (D.trianglePerm a b c (Φ.symm y')) := by
        intro hy
        have := (hF.isInner_iff h _).2 hy
        rw [hback] at this
        exact hy' this
      refine ⟨Sum.inl ⟨_, hy⟩, ?_⟩
      show D'.circleOf s' (D'.edgeOf d') = D'.circleOf s' (D'.edgeOf
        (Φ (D.trianglePerm a b c (D.trianglePerm a b c (Φ.symm y')))))
      rw [hback]
      exact (circleOf_edgeOf_eq_iff D' s' d' y').2 hdy'
    · refine ⟨Sum.inl ⟨_, hd⟩, ?_⟩
      show D'.circleOf s' (D'.edgeOf d') = D'.circleOf s' (D'.edgeOf
        (Φ (D.trianglePerm a b c (D.trianglePerm a b c (Φ.symm d')))))
      rw [hback]
  · exact ⟨Sum.inr (Fin.cast hl.symm i), rfl⟩

/-- The arc of the flipped diagram through a common point is not a side of its triangle. -/
theorem flipOuterEdge_notMem (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) (y : Outer D a b c) :
    flipOuterEdge Φ hl y ∉ innerEdges D' (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) := by
  rcases y with ⟨d, hd⟩ | i
  · intro hmem
    exact hd ((hF.isInner_iff h d).1 ((edgeOf_mem_sides_iff (hF.isTriangle h) _).1 hmem))
  · rintro ⟨d, -, hd⟩
    exact absurd hd Sum.inr_ne_inl

/-- Every arc of the flipped diagram that is not a side of its triangle passes through a common
point. -/
theorem exists_flipOuterEdge_eq (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) {x : D'.Edge}
    (hx : x ∉ innerEdges D' (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c))) :
    ∃ y : Outer D a b c, flipOuterEdge Φ hl y = x := by
  revert hx
  refine PD.edge_cases D' (motive := fun x =>
    x ∉ innerEdges D' (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) →
      ∃ y : Outer D a b c, flipOuterEdge Φ hl y = x) (fun d' hd' => ?_)
    (fun i _ => ⟨Sum.inr (Fin.cast hl.symm i), rfl⟩) x
  have hback : Φ (D.trianglePerm a b c (D.trianglePerm a b c (Φ.symm d'))) = d' := by
    rw [trianglePerm_trianglePerm h, Φ.apply_symm_apply]
  have hd : ¬ IsInner a b c (D.trianglePerm a b c (Φ.symm d')) := by
    intro hin
    have := (hF.isInner_iff h _).2 hin
    rw [hback] at this
    exact hd' ((edgeOf_mem_sides_iff (hF.isTriangle h) d').2 this)
  refine ⟨Sum.inl ⟨_, hd⟩, ?_⟩
  show D'.edgeOf (Φ (D.trianglePerm a b c (D.trianglePerm a b c (Φ.symm d')))) = D'.edgeOf d'
  rw [hback]

/-- **The circles of the two diagrams match.**  Let a state `s` of a diagram and a state `s'` of
the diagram with a strand moved across the triangle agree away from the triangle and connect the
ends of the three strands in the same way, and let neither of them cut all three corners.  Then
the circles of `s` and of `s'` match along the arcs off the sides of the triangle and the
components without crossings. -/
theorem matches_outerEdge (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) {s : D.State} {s' : D'.State}
    (hs : ∀ k, k ≠ a.1 → k ≠ b.1 → k ≠ c.1 → s k = s' (e k))
    (hκ : Corr (cutBits D a b c s) (cutBits D a b c (s' ∘ e)))
    (hcut : ¬ (cutBits D a b c s 0 = true ∧ cutBits D a b c s 1 = true ∧
      cutBits D a b c s 2 = true))
    (hcut' : ¬ (cutBits D a b c (s' ∘ e) 0 = true ∧ cutBits D a b c (s' ∘ e) 1 = true ∧
      cutBits D a b c (s' ∘ e) 2 = true)) :
    Matches (outerEdge D a b c) (flipOuterEdge Φ hl) (D.circleOf s) (D'.circleOf s') := by
  refine ⟨exists_outerEdge_circleOf h s hcut, hF.exists_flipOuterEdge_circleOf h hl s' hcut', ?_⟩
  rintro (⟨x, hx⟩ | i) (⟨y, hy⟩ | j)
  · show D.circleOf s (D.edgeOf x) = D.circleOf s (D.edgeOf y) ↔
      D'.circleOf s' (D'.edgeOf (Φ (D.trianglePerm a b c x))) =
        D'.circleOf s' (D'.edgeOf (Φ (D.trianglePerm a b c y)))
    rw [circleOf_edgeOf_eq_iff, circleOf_edgeOf_eq_iff]
    exact hF.onCircle_iff h hs hκ hx hy
  · constructor
    · intro hh
      exact absurd hh (D.dartCircle_ne_loopCircle s x j)
    · intro hh
      exact absurd hh (D'.dartCircle_ne_loopCircle s' _ _)
  · constructor
    · intro hh
      exact absurd hh.symm (D.dartCircle_ne_loopCircle s y i)
    · intro hh
      exact absurd hh.symm (D'.dartCircle_ne_loopCircle s' _ _)
  · show D.loopCircle s i = D.loopCircle s j ↔
      D'.loopCircle s' (Fin.cast hl i) = D'.loopCircle s' (Fin.cast hl j)
    rw [(D.loopCircle_injective s).eq_iff, (D'.loopCircle_injective s').eq_iff,
      (Fin.cast_injective hl).eq_iff]

/-- The same, with the state of the flipped diagram given as a state of `D` carried over by the
bijection of the crossings. -/
theorem matches_comp_symm (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) {s t : D.State}
    (hs : ∀ k, k ≠ a.1 → k ≠ b.1 → k ≠ c.1 → s k = t k)
    (hκ : Corr (cutBits D a b c s) (cutBits D a b c t))
    (hcut : ¬ (cutBits D a b c s 0 = true ∧ cutBits D a b c s 1 = true ∧
      cutBits D a b c s 2 = true))
    (hcut' : ¬ (cutBits D a b c t 0 = true ∧ cutBits D a b c t 1 = true ∧
      cutBits D a b c t 2 = true)) :
    Matches (outerEdge D a b c) (flipOuterEdge Φ hl) (D.circleOf s)
      (D'.circleOf (t ∘ e.symm)) := by
  have ht : (t ∘ e.symm) ∘ e = t := by
    funext k
    show t (e.symm (e k)) = t k
    rw [e.symm_apply_apply]
  refine hF.matches_outerEdge h hl (fun k h1 h2 h3 => ?_) (by rw [ht]; exact hκ) hcut
    (by rw [ht]; exact hcut')
  show s k = t (e.symm (e k))
  rw [e.symm_apply_apply]
  exact hs k h1 h2 h3

/-- A state that cuts exactly one corner of the triangle has the same circles, along the arcs off
the sides of the triangle, as the same state of the diagram with a strand moved across the
triangle. -/
theorem matches_of_cuts_eq_one (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) {s : D.State} (hs : cuts (cutBits D a b c s) = 1) :
    Matches (outerEdge D a b c) (flipOuterEdge Φ hl) (D.circleOf s)
      (D'.circleOf (s ∘ e.symm)) :=
  hF.matches_comp_symm h hl (fun _ _ _ _ => rfl) (corr_self_of_cuts_eq_one _ hs)
    (not_all_cut_of_cuts_eq_one hs) (not_all_cut_of_cuts_eq_one hs)

section Corners

variable {x₁ x₂ x₃ : Fin 3}

/-- **The states that are kept.**  List the corners of the triangle so that the corner dart of
the first lies on the overcrossing strand and the corner dart of the second on the undercrossing
strand.  A state that resolves the first crossing by `0`, the second by `1` and the third so as
to cut its corner has the same circles, along the arcs off the sides of the triangle, as the same
state of the diagram with a strand moved across the triangle. -/
theorem matches_kept (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ho1 : D.isOver (corner a b c x₁) = true) (ho2 : D.isOver (corner a b c x₂) = false)
    {s : D.State} (hs1 : s (corner a b c x₁).1 = false) (hs2 : s (corner a b c x₂).1 = true)
    (hs3 : s (corner a b c x₃).1 = D.isOver (corner a b c x₃)) :
    Matches (outerEdge D a b c) (flipOuterEdge Φ hl) (D.circleOf s)
      (D'.circleOf (s ∘ e.symm)) := by
  refine hF.matches_of_cuts_eq_one h hl ?_
  rw [cuts_eq_of_ne _ x₁ x₂ x₃ h12 h13 h23]
  have e1 : cutBits D a b c s x₁ = false := by
    show (D.isOver (corner a b c x₁) == s (corner a b c x₁).1) = false
    rw [ho1, hs1]
    rfl
  have e2 : cutBits D a b c s x₂ = false := by
    show (D.isOver (corner a b c x₂) == s (corner a b c x₂).1) = false
    rw [ho2, hs2]
    rfl
  have e3 : cutBits D a b c s x₃ = true := by
    show (D.isOver (corner a b c x₃) == s (corner a b c x₃).1) = true
    rw [hs3]
    exact beq_self_eq_true _
  rw [e1, e2, e3]
  rfl

/-- **The open layer.**  List the corners of the triangle so that the corner dart of the first
lies on the overcrossing strand and the corner dart of the second on the undercrossing strand.
A state that resolves the third crossing so as not to cut its corner has the same circles, along
the arcs off the sides of the triangle, as the state of the diagram with a strand moved across
the triangle in which the resolutions of the first two crossings are exchanged. -/
theorem matches_open (hF : IsFlipVia D D' a b c e Φ) (h : IsTriangle D a b c)
    (hl : D.loops = D'.loops) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ho1 : D.isOver (corner a b c x₁) = true) (ho2 : D.isOver (corner a b c x₂) = false)
    {s : D.State} (hs3 : s (corner a b c x₃).1 = !D.isOver (corner a b c x₃)) :
    Matches (outerEdge D a b c) (flipOuterEdge Φ hl) (D.circleOf s)
      (D'.circleOf ((s ∘ Equiv.swap (corner a b c x₁).1 (corner a b c x₂).1) ∘ e.symm)) := by
  have hinj := corner_fst_injective h
  have hk12 : (corner a b c x₁).1 ≠ (corner a b c x₂).1 := fun e => h12 (hinj e)
  have hk13 : (corner a b c x₃).1 ≠ (corner a b c x₁).1 := fun e => h13 (hinj e).symm
  have hk23 : (corner a b c x₃).1 ≠ (corner a b c x₂).1 := fun e => h23 (hinj e).symm
  have hall : ∀ x : Fin 3, x = x₁ ∨ x = x₂ ∨ x = x₃ := by
    have key : ∀ y₁ y₂ y₃ : Fin 3, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        ∀ x : Fin 3, x = y₁ ∨ x = y₂ ∨ x = y₃ := by decide
    exact key x₁ x₂ x₃ h12 h13 h23
  -- the cut bits of the two states
  have e1 : cutBits D a b c s x₁ = s (corner a b c x₁).1 := by
    show (D.isOver (corner a b c x₁) == s (corner a b c x₁).1) = _
    rw [ho1]
    cases s (corner a b c x₁).1 <;> rfl
  have e2 : cutBits D a b c s x₂ = !s (corner a b c x₂).1 := by
    show (D.isOver (corner a b c x₂) == s (corner a b c x₂).1) = _
    rw [ho2]
    cases s (corner a b c x₂).1 <;> rfl
  have e3 : cutBits D a b c s x₃ = false := by
    show (D.isOver (corner a b c x₃) == s (corner a b c x₃).1) = false
    rw [hs3]
    cases D.isOver (corner a b c x₃) <;> rfl
  have f1 : cutBits D a b c (s ∘ Equiv.swap (corner a b c x₁).1 (corner a b c x₂).1) x₁ =
      s (corner a b c x₂).1 := by
    show (D.isOver (corner a b c x₁) == s (Equiv.swap _ _ (corner a b c x₁).1)) = _
    rw [Equiv.swap_apply_left, ho1]
    cases s (corner a b c x₂).1 <;> rfl
  have f2 : cutBits D a b c (s ∘ Equiv.swap (corner a b c x₁).1 (corner a b c x₂).1) x₂ =
      !s (corner a b c x₁).1 := by
    show (D.isOver (corner a b c x₂) == s (Equiv.swap _ _ (corner a b c x₂).1)) = _
    rw [Equiv.swap_apply_right, ho2]
    cases s (corner a b c x₁).1 <;> rfl
  have f3 : cutBits D a b c (s ∘ Equiv.swap (corner a b c x₁).1 (corner a b c x₂).1) x₃ =
      false := by
    show (D.isOver (corner a b c x₃) == s (Equiv.swap _ _ (corner a b c x₃).1)) = false
    rw [Equiv.swap_apply_of_ne_of_ne hk13 hk23, hs3]
    cases D.isOver (corner a b c x₃) <;> rfl
  obtain ⟨p, hp⟩ : ∃ p, s (corner a b c x₁).1 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, s (corner a b c x₂).1 = q := ⟨_, rfl⟩
  rw [hp] at e1 f2
  rw [hq] at e2 f1
  have hc := cuts_eq_of_ne (cutBits D a b c s) x₁ x₂ x₃ h12 h13 h23
  have hc' := cuts_eq_of_ne (cutBits D a b c (s ∘ Equiv.swap (corner a b c x₁).1
    (corner a b c x₂).1)) x₁ x₂ x₃ h12 h13 h23
  rw [e1, e2, e3] at hc
  rw [f1, f2, f3] at hc'
  have hsame : p = q → cutBits D a b c (s ∘ Equiv.swap (corner a b c x₁).1
      (corner a b c x₂).1) = cutBits D a b c s := by
    intro hpq
    funext x
    rcases hall x with rfl | rfl | rfl
    · rw [e1, f1, hpq]
    · rw [e2, f2, hpq]
    · rw [e3, f3]
  refine hF.matches_comp_symm h hl (fun k h1 h2 h3 => ?_) ?_ (not_all_cut_of_eq_false e3)
    (not_all_cut_of_eq_false f3)
  · -- away from the triangle
    have hk : ∀ x, k ≠ (corner a b c x).1 := by
      intro x
      match x with
      | 0 => exact h1
      | 1 => exact h2
      | 2 => exact h3
    show s k = s (Equiv.swap _ _ k)
    rw [Equiv.swap_apply_of_ne_of_ne (hk x₁) (hk x₂)]
  · -- the two smoothings connect the ends of the strands in the same way
    cases p <;> cases q
    · rw [hsame rfl]
      exact corr_self_of_cuts_eq_one _ hc
    · exact (corr_of_cuts_eq_zero _ _ hc (by rw [hc']; decide)).1
    · exact (corr_of_cuts_eq_zero _ _ hc' (by rw [hc]; decide)).2
    · rw [hsame rfl]
      exact corr_self_of_cuts_eq_one _ hc

end Corners

end IsFlipVia

end KhovanovR3
