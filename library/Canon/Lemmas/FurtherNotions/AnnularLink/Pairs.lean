/-
Annular diagrams with one new curve between neighbouring outer points.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.ShadedFactor

/-!
# Elementary annular diagrams

The annular diagram with radial curves and one new curve between neighbouring outer points, in every
period, and the relations between two of these diagrams, their reflections and the turned circle.

## Main definitions

* `FurtherNotions.AnnularLink.newPair m i`: the new curve joins the outer points `i` and `i + 1`.

## Main results

* `FurtherNotions.AnnularLink.newPair_newPair`, `FurtherNotions.AnnularLink.joinPair_newPair`: elementary
  diagrams away from each other commute.
* `FurtherNotions.AnnularLink.joinPair_zigzag`: a zigzag is a radial curve.
* `FurtherNotions.AnnularLink.joinPair_circle`: a new curve with joined ends is a circle.
* `FurtherNotions.AnnularLink.turn_newPair`, `FurtherNotions.AnnularLink.turn_newPair_last`: the turned
  circle moves new curves.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL Sum

variable {n p s m : ℕ}

section Paths

variable {E : Diagram p s} {D : Diagram n p}

/-- A curve of the inner diagram that returns stays a curve of the composite. -/
theorem comp_inl_inl {a b : Point n} (h : D.arc (inl a) = inl b) :
    (E.comp D).arc (inl a) = inl b :=
  (Gluing.eq_arc_of_walk (k := 0) (by simp [Gluing.walk, Gluing.start, h])).symm

/-- A curve that crosses the middle circle once, from the inner circle. -/
theorem comp_inl_inr {a : Point n} {u : Point p} {t : Point s} (h : D.arc (inl a) = inr u)
    (h' : E.arc (inl u) = inr t) : (E.comp D).arc (inl a) = inr t :=
  (Gluing.eq_arc_of_walk (k := 1) (by simp [Gluing.walk, Gluing.start, Gluing.step, h, h'])).symm

/-- A curve of the outer diagram that returns stays a curve of the composite. -/
theorem comp_inr_inr {t t' : Point s} (h : E.arc (inr t) = inr t') :
    (E.comp D).arc (inr t) = inr t' :=
  (Gluing.eq_arc_of_walk (k := 0) (by simp [Gluing.walk, Gluing.start, h])).symm

/-- A curve that turns back inside the middle circle, from the outer circle. -/
theorem comp_inr_turn {t t' : Point s} {u v : Point p} (h : E.arc (inr t) = inl u)
    (h' : D.arc (inr u) = inr v) (h'' : E.arc (inl v) = inr t') :
    (E.comp D).arc (inr t) = inr t' :=
  (Gluing.eq_arc_of_walk (k := 2)
    (by simp [Gluing.walk, Gluing.start, Gluing.step, h, h', h''])).symm

/-- A curve that turns back outside the middle circle, from the inner circle. -/
theorem comp_inl_turn {a b : Point n} {u v : Point p} (h : D.arc (inl a) = inr u)
    (h' : E.arc (inl u) = inl v) (h'' : D.arc (inr v) = inl b) :
    (E.comp D).arc (inl a) = inl b :=
  (Gluing.eq_arc_of_walk (k := 2)
    (by simp [Gluing.walk, Gluing.start, Gluing.step, h, h', h''])).symm

/-- A curve that crosses the middle circle three times. -/
theorem comp_inl_zigzag {a : Point n} {u v w : Point p} {t : Point s} (h : D.arc (inl a) = inr u)
    (h' : E.arc (inl u) = inl v) (h'' : D.arc (inr v) = inr w) (h''' : E.arc (inl w) = inr t) :
    (E.comp D).arc (inl a) = inr t :=
  (Gluing.eq_arc_of_walk (k := 3)
    (by simp [Gluing.walk, Gluing.start, Gluing.step, h, h', h'', h'''])).symm

end Paths

/-- If no curve through the middle circle turns back twice, the gluing makes no closed curve. -/
theorem circles_eq_zero {E : Diagram p s} {D : Diagram n p}
    (h : ∀ u v w, E.arc (inl u) = inl v → D.arc (inr v) = inr w → (E.arc (inl w)).isRight) :
    E.circles D = 0 ∧ (E.comp D).loops = D.loops + E.loops := by
  have hc : ∀ i, ¬ Gluing.IsClosedAt E D i := fun i hi => by
    obtain ⟨k, b, hb⟩ : ∃ k b, Gluing.walk E D k (inr ((0, i), true)) = inl b := by
      rcases hu : E.arc (inl (0, i)) with v | t
      · rcases hv : D.arc (inr v) with b | w
        · exact ⟨2, inl b, by simp [Gluing.walk, Gluing.step, hu, hv]⟩
        · obtain ⟨t, ht⟩ := Sum.isRight_iff.1 (h _ _ _ hu hv)
          exact ⟨3, inr t, by simp [Gluing.walk, Gluing.step, hu, hv, ht]⟩
      · exact ⟨1, inr t, by simp [Gluing.walk, Gluing.step, hu]⟩
    rw [Gluing.IsClosedAt, Winding.walk_eq_of_inl E D hb] at hi
    exact absurd hi nofun
  have h₁ : Gluing.essentialCircles E D = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hc i hi.1)
  have h₂ : Gluing.contractibleCircles E D = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hc i hi.1)
  exact ⟨h₂, congrArg (D.loops + E.loops + ·) h₁⟩

/-- Two diagrams agree if they have the same curve at one end of each curve. -/
theorem diagram_ext {D D' : Diagram n p} (hl : D.loops = D'.loops)
    (h : ∀ x, D.arc x = D'.arc x ∨ ∃ y, D.arc y = x ∧ D'.arc y = x) : D = D' := by
  refine Diagram.ext (funext fun x => ?_) hl
  rcases h x with h | ⟨y, rfl, h'⟩
  · exact h
  · rw [D.arc_arc, ← h', D'.arc_arc]

/-- The points of a circle without the new points `i` and `i + 1`, renumbered. -/
def skip (i : ℕ) (x : Point m) : Point (m + 2) :=
  (x.1, ⟨if x.2.1 < i then x.2.1 else x.2.1 + 2, by split_ifs <;> omega⟩)

/-- The point numbered `i` of the period `q`. -/
def place (i : ℕ) (h : i < m) (q : ℤ) : Point m :=
  (q, ⟨i, h⟩)

/-- A point is one of two neighbours or comes from the circle without them. -/
theorem skip_cases {i : ℕ} (h : i ≤ m) (y : Point (m + 2)) :
    (∃ x, y = skip i x) ∨ y = place i (by omega) y.1 ∨ y = place (i + 1) (by omega) y.1 := by
  obtain ⟨q, k, hk⟩ := y
  by_cases h₁ : k < i
  · exact Or.inl ⟨(q, ⟨k, by omega⟩), by simp [skip, h₁]⟩
  · by_cases h₂ : k < i + 2
    · rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · refine Or.inl ⟨(q, ⟨k - 2, by omega⟩), ?_⟩
      simp only [skip, Prod.mk.injEq, Fin.mk.injEq, true_and]
      split_ifs <;> omega

/-- Radial curves and, in each period, one new curve between the neighbouring outer points
numbered `i` and `i + 1`. -/
def newPair (m i : ℕ) (h : i ≤ m) : Diagram m (m + 2) where
  arc
    | inl (q, k) =>
      if k.1 < i then inr (q, ⟨k.1, by omega⟩) else inr (q, ⟨k.1 + 2, by omega⟩)
    | inr (q, k) =>
      if h₁ : k.1 < i then inl (q, ⟨k.1, by omega⟩)
      else if h₂ : k.1 = i then inr (q, ⟨i + 1, by omega⟩)
      else if h₃ : k.1 = i + 1 then inr (q, ⟨i, by omega⟩)
      else inl (q, ⟨k.1 - 2, by omega⟩)
  arc_arc x := by
    rcases x with ⟨q, k, hk⟩ | ⟨q, k, hk⟩ <;> dsimp only <;> split_ifs <;> dsimp only <;>
      split_ifs <;> first | omega | simp <;> omega
  arc_ne x := by
    rcases x with ⟨q, k, hk⟩ | ⟨q, k, hk⟩ <;> dsimp only <;> split_ifs <;> simp <;> omega
  arc_translate c x := by
    rcases x with ⟨q, k, hk⟩ | ⟨q, k, hk⟩ <;>
      simp only [Boundary.translate, Point.translate, Sum.map_inr, Sum.map_inl] <;>
      split_ifs <;> rfl
  noncrossing x y := by
    rcases x with ⟨q, k⟩ | ⟨q, k⟩ <;> rcases y with ⟨r, l⟩ | ⟨r, l⟩ <;> dsimp only <;>
      split_ifs <;> simp [Boundary.Before, Point.pos_lt_pos_iff] <;> omega
  loops := 0
  loops_eq_zero _ _ := rfl

section Arcs

variable {i : ℕ} (h : i ≤ m)

/-- The radial curves start at the inner points. -/
theorem newPair_inl (x : Point m) : (newPair m i h).arc (inl x) = inr (skip i x) := by
  obtain ⟨q, k⟩ := x
  by_cases hk : k.1 < i <;> simp [newPair, skip, hk]

/-- The radial curves end at the old outer points. -/
theorem newPair_skip (x : Point m) : (newPair m i h).arc (inr (skip i x)) = inl x := by
  rw [← newPair_inl h, (newPair m i h).arc_arc]

/-- The new curve starts at the point numbered `i`. -/
theorem newPair_fst (q : ℤ) : (newPair m i h).arc (inr (place i (by omega) q)) =
    inr (place (i + 1) (by omega) q) := by
  simp [newPair, place]

/-- The new curve ends at the point numbered `i + 1`. -/
theorem newPair_snd (q : ℤ) : (newPair m i h).arc (inr (place (i + 1) (by omega) q)) =
    inr (place i (by omega) q) := by
  simp [newPair, place]

/-- The radial curves of the reflected new pair, from the inner circle. -/
theorem adjoint_newPair_skip (x : Point m) :
    (newPair m i h).adjoint.arc (inl (skip i x)) = inr x := by
  simp [Diagram.adjoint, newPair_skip]

/-- The radial curves of the reflected new pair, from the outer circle. -/
theorem adjoint_newPair_inr (x : Point m) :
    (newPair m i h).adjoint.arc (inr x) = inl (skip i x) := by
  simp [Diagram.adjoint, newPair_inl]

/-- The returning curve of the reflected new pair. -/
theorem adjoint_newPair_fst (q : ℤ) :
    (newPair m i h).adjoint.arc (inl (place i (by omega) q)) =
      inl (place (i + 1) (by omega) q) := by
  simp [Diagram.adjoint, newPair_fst]

/-- The returning curve of the reflected new pair, read backwards. -/
theorem adjoint_newPair_snd (q : ℤ) :
    (newPair m i h).adjoint.arc (inl (place (i + 1) (by omega) q)) =
      inl (place i (by omega) q) := by
  simp [Diagram.adjoint, newPair_snd]

end Arcs

/-! ### Two new pairs -/

section Relations

variable {i j : ℕ}

/-- Two renumberings exchange their order. -/
theorem skip_skip (hij : i ≤ j) (x : Point m) :
    skip (j + 2) (skip i x) = skip i (skip j x) := by
  obtain ⟨q, k⟩ := x
  simp only [skip, Prod.mk.injEq, Fin.mk.injEq, true_and]
  split_ifs <;> omega

/-- The points before the new ones keep their numbers. -/
theorem skip_place_lt {k : ℕ} (hk : k < i) (hk' : k < m) (q : ℤ) :
    skip i (place k hk' q) = place k (by omega) q := by
  simp [skip, place, hk]

/-- The points after the new ones are renumbered. -/
theorem skip_place_ge {k : ℕ} (hk : i ≤ k) (hk' : k < m) (q : ℤ) :
    skip i (place k hk' q) = place (k + 2) (by omega) q := by
  simp [skip, place, not_lt.2 hk]

section Above

variable (h : i ≤ m) (D : Diagram n m)

/-- A new pair glued outside a diagram keeps the curves that start inside. -/
theorem newPair_comp_inl (a : Point n) :
    ((newPair m i h).comp D).arc (inl a) = Sum.map id (skip i) (D.arc (inl a)) := by
  rcases ha : D.arc (inl a) with b | u
  · exact comp_inl_inl ha
  · exact comp_inl_inr ha (newPair_inl h u)

/-- A new pair glued outside a diagram keeps the curves that start outside. -/
theorem newPair_comp_skip (u : Point m) :
    ((newPair m i h).comp D).arc (inr (skip i u)) = Sum.map id (skip i) (D.arc (inr u)) := by
  rcases hu : D.arc (inr u) with b | v
  · have hb : D.arc (inl b) = inr u := by rw [← hu, D.arc_arc]
    have := newPair_comp_inl h D b
    rw [hb] at this
    rw [← show ((newPair m i h).comp D).arc (inl b) = inr (skip i u) from this, Diagram.arc_arc]
    rfl
  · exact comp_inr_turn (newPair_skip h u) hu (newPair_inl h v)

/-- The new curve of a new pair glued outside a diagram. -/
theorem newPair_comp_fst (q : ℤ) :
    ((newPair m i h).comp D).arc (inr (place i (by omega) q)) =
      inr (place (i + 1) (by omega) q) :=
  comp_inr_inr (newPair_fst h q)

/-- The new curve of a new pair glued outside a diagram, read backwards. -/
theorem newPair_comp_snd (q : ℤ) :
    ((newPair m i h).comp D).arc (inr (place (i + 1) (by omega) q)) =
      inr (place i (by omega) q) :=
  comp_inr_inr (newPair_snd h q)

/-- A new pair glued outside a diagram makes no closed curve. -/
theorem newPair_comp_circles :
    (newPair m i h).circles D = 0 ∧ ((newPair m i h).comp D).loops = D.loops :=
  circles_eq_zero fun u v w hu => by rw [newPair_inl] at hu; exact absurd hu nofun

end Above

/-- Two new pairs can be put in in either order. -/
theorem newPair_newPair (hij : i ≤ j) (hj : j ≤ m) :
    (newPair (m + 2) (j + 2) (by omega)).comp (newPair m i (by omega)) =
      (newPair (m + 2) i (by omega)).comp (newPair m j hj) := by
  refine diagram_ext ?_ fun x => Or.inl ?_
  · rw [(newPair_comp_circles _ _).2, (newPair_comp_circles _ _).2]
    rfl
  rcases x with a | y
  · rw [newPair_comp_inl, newPair_comp_inl, newPair_inl, newPair_inl]
    exact congrArg inr (skip_skip hij a)
  · rcases skip_cases (show j + 2 ≤ m + 2 by omega) y with ⟨z, rfl⟩ | hy | hy
    · rw [newPair_comp_skip]
      rcases skip_cases (show i ≤ m by omega) z with ⟨x, rfl⟩ | hz | hz
      · rw [skip_skip hij, newPair_comp_skip, newPair_skip, newPair_skip]
        rfl
      · rw [hz, newPair_fst, skip_place_lt (by omega), newPair_comp_fst, Sum.map_inr,
          skip_place_lt (by omega)]
      · rw [hz, newPair_snd, skip_place_lt (by omega), newPair_comp_snd, Sum.map_inr,
          skip_place_lt (by omega)]
    · have e := skip_place_ge hij (show j < m + 2 by omega) y.1
      rw [hy, newPair_comp_fst, ← e, newPair_comp_skip, newPair_fst, Sum.map_inr,
        skip_place_ge (by omega)]
    · have e := skip_place_ge (show i ≤ j + 1 by omega) (show j + 1 < m + 2 by omega) y.1
      rw [hy, newPair_comp_snd, ← e, newPair_comp_skip, newPair_snd, Sum.map_inr,
        skip_place_ge (by omega)]

/-- A curve of a reflected new pair with both ends on the inner circle. -/
theorem adjoint_newPair_inl (h : i ≤ m) {u v : Point (m + 2)}
    (huv : (newPair m i h).adjoint.arc (inl u) = inl v) :
    u = place i (by omega) u.1 ∧ v = place (i + 1) (by omega) u.1 ∨
      u = place (i + 1) (by omega) u.1 ∧ v = place i (by omega) u.1 := by
  rcases skip_cases h u with ⟨x, rfl⟩ | hu | hu
  · rw [adjoint_newPair_skip] at huv
    exact absurd huv nofun
  · rw [hu, adjoint_newPair_fst] at huv
    exact Or.inl ⟨hu, (inl.inj huv).symm⟩
  · rw [hu, adjoint_newPair_snd] at huv
    exact Or.inr ⟨hu, (inl.inj huv).symm⟩

/-- A new pair can be put in after two points on its right are joined, as well as before. -/
theorem joinPair_newPair (hij : i ≤ j) (hj : j ≤ m) :
    (newPair (m + 2) (j + 2) (by omega)).adjoint.comp (newPair (m + 2) i (by omega)) =
        (newPair m i (by omega)).comp (newPair m j hj).adjoint ∧
      (newPair (m + 2) (j + 2) (by omega)).adjoint.circles (newPair (m + 2) i (by omega)) = 0 := by
  have hi : i ≤ m + 2 := by omega
  have hj' : j + 2 ≤ m + 2 := by omega
  have e₀ : ∀ q, skip i (place j (by omega) q : Point (m + 2)) = place (j + 2) (by omega) q :=
    skip_place_ge hij _
  have e₁ : ∀ q, skip i (place (j + 1) (by omega) q : Point (m + 2)) =
      place (j + 3) (by omega) q := skip_place_ge (by omega) _
  have hc := circles_eq_zero (E := (newPair (m + 2) (j + 2) hj').adjoint)
    (D := newPair (m + 2) i hi) fun u v w hu hv => by
      exfalso
      rcases adjoint_newPair_inl hj' hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [← e₁, newPair_skip] at hv
        exact absurd hv nofun
      · rw [← e₀, newPair_skip] at hv
        exact absurd hv nofun
  have key : ∀ z : Point m,
      ((newPair (m + 2) (j + 2) hj').adjoint.comp (newPair (m + 2) i hi)).arc (inl (skip j z)) =
          inr (skip i z) ∧
        ((newPair m i (by omega)).comp (newPair m j hj).adjoint).arc (inl (skip j z)) =
          inr (skip i z) := fun z =>
    ⟨comp_inl_inr (newPair_inl hi _) (by rw [← skip_skip hij, adjoint_newPair_skip]),
      by rw [newPair_comp_inl, adjoint_newPair_skip]; rfl⟩
  have key' : ∀ q,
      ((newPair (m + 2) (j + 2) hj').adjoint.comp (newPair (m + 2) i hi)).arc
          (inl (place j (by omega) q)) = inl (place (j + 1) (by omega) q) ∧
        ((newPair m i (by omega)).comp (newPair m j hj).adjoint).arc
          (inl (place j (by omega) q)) = inl (place (j + 1) (by omega) q) := fun q =>
    ⟨comp_inl_turn (newPair_inl hi _) (by rw [e₀, adjoint_newPair_fst])
        (by rw [← e₁, newPair_skip]),
      by rw [newPair_comp_inl, adjoint_newPair_fst]; rfl⟩
  have key'' : ∀ q,
      ((newPair (m + 2) (j + 2) hj').adjoint.comp (newPair (m + 2) i hi)).arc
          (inr (place i (by omega) q)) = inr (place (i + 1) (by omega) q) ∧
        ((newPair m i (by omega)).comp (newPair m j hj).adjoint).arc
          (inr (place i (by omega) q)) = inr (place (i + 1) (by omega) q) := fun q =>
    ⟨comp_inr_turn (adjoint_newPair_inr hj' _)
        (by rw [skip_place_lt (by omega), newPair_fst])
        (by rw [← skip_place_lt (i := j + 2) (by omega), adjoint_newPair_skip]),
      newPair_comp_fst _ _ q⟩
  refine ⟨diagram_ext (hc.2.trans ?_) fun x => ?_, hc.1⟩
  · rw [(newPair_comp_circles _ _).2]
    rfl
  rcases x with y | y
  · rcases skip_cases hj y with ⟨z, rfl⟩ | hy | hy
    · exact Or.inl ((key z).1.trans (key z).2.symm)
    · rw [hy]
      exact Or.inl ((key' _).1.trans (key' _).2.symm)
    · rw [hy]
      exact Or.inr ⟨_, key' _⟩
  · rcases skip_cases (show i ≤ m by omega) y with ⟨z, rfl⟩ | hy | hy
    · exact Or.inr ⟨_, key z⟩
    · rw [hy]
      exact Or.inl ((key'' _).1.trans (key'' _).2.symm)
    · rw [hy]
      exact Or.inr ⟨_, key'' _⟩

/-- Only the number of the point `i` depends on the side on which the new pair lies. -/
theorem skip_succ {x : Point m} (hx : x.2.1 ≠ i) : skip (i + 1) x = skip i x := by
  obtain ⟨q, k, hk⟩ := x
  have hk' : k ≠ i := hx
  simp only [skip, Prod.mk.injEq, Fin.mk.injEq, true_and]
  split_ifs <;> omega

/-- A zigzag is a radial curve. -/
theorem joinPair_zigzag (hi : i + 1 ≤ m) :
    (newPair m (i + 1) hi).adjoint.comp (newPair m i (by omega)) = Diagram.id m ∧
      (newPair m (i + 1) hi).adjoint.circles (newPair m i (by omega)) = 0 := by
  have hi' : i ≤ m := by omega
  have e : ∀ q, skip i (place i hi q) = place (i + 1 + 1) (by omega) q := skip_place_ge le_rfl _
  have e' : ∀ q, skip (i + 1) (place i hi q) = place i (by omega) q :=
    skip_place_lt (Nat.lt_succ_self i) _
  have hc := circles_eq_zero (E := (newPair m (i + 1) hi).adjoint) (D := newPair m i hi')
    fun u v w hu hv => by
      rcases adjoint_newPair_inl hi hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [← e, newPair_skip] at hv
        exact absurd hv nofun
      · rw [newPair_snd] at hv
        rw [← inr.inj hv, ← e', adjoint_newPair_skip]
        rfl
  have key : ∀ a, ((newPair m (i + 1) hi).adjoint.comp (newPair m i hi')).arc (inl a) = inr a := by
    intro a
    by_cases ha : a.2.1 = i
    · obtain ⟨q, rfl⟩ : ∃ q, a = place i hi q := ⟨a.1, Prod.ext rfl (Fin.ext ha)⟩
      exact comp_inl_zigzag (newPair_inl hi' _) (by rw [e, adjoint_newPair_snd])
        (newPair_snd hi' _) (by rw [← e', adjoint_newPair_skip])
    · exact comp_inl_inr (newPair_inl hi' _) (by rw [← skip_succ ha, adjoint_newPair_skip])
  refine ⟨diagram_ext hc.2 fun x => ?_, hc.1⟩
  rcases x with a | a
  · exact Or.inl (key a)
  · exact Or.inr ⟨inl a, key a, rfl⟩

/-- A new pair that is joined again bounds a disc. -/
theorem joinPair_circle (h : i ≤ m) :
    (newPair m i h).adjoint.comp (newPair m i h) = Diagram.id m ∧
      (newPair m i h).adjoint.circles (newPair m i h) = 1 := by
  let E := (newPair m i h).adjoint
  let D := newPair m i h
  have hi : i < m + 2 := by omega
  have hi' : i + 1 < m + 2 := by omega
  have hstep : Gluing.step E D (place i hi 0, true) = inr (place (i + 1) hi' 0, false) := by
    simp [Gluing.step, E, adjoint_newPair_fst]
  have hstep' : Gluing.step E D (place (i + 1) hi' 0, false) = inr (place i hi 0, true) := by
    simp [Gluing.step, D, newPair_snd]
  have hwalk : ∀ k, Gluing.walk E D k (inr (place i hi 0, true)) = inr (place i hi 0, true) ∨
      Gluing.walk E D k (inr (place i hi 0, true)) = inr (place (i + 1) hi' 0, false) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Gluing.walk_succ]
      rcases ih with ih | ih <;> rw [ih]
      · exact Or.inr hstep
      · exact Or.inl hstep'
  have hcases : ∀ k : Fin (m + 2), Gluing.IsClosedAt E D k → k = ⟨i, hi⟩ ∨ k = ⟨i + 1, hi'⟩ := by
    intro k hk
    rcases skip_cases h (0, k) with ⟨x, hx⟩ | hx | hx
    · have hb : Gluing.walk E D 1 (inr ((0, k), true)) = inl (inr x) := by
        simp [Gluing.walk, Gluing.step, E, hx, adjoint_newPair_skip]
      rw [Gluing.IsClosedAt, Winding.walk_eq_of_inl E D hb] at hk
      exact absurd hk nofun
    · exact Or.inl (Prod.ext_iff.1 hx).2
    · exact Or.inr (Prod.ext_iff.1 hx).2
  have hfirst : ¬ Gluing.IsFirstAt E D ⟨i + 1, hi'⟩ := fun hf => by
    have h₁ := hf ⟨1, by omega⟩
    have h₂ : Gluing.walk E D 1 (inr ((0, ⟨i + 1, hi'⟩), true)) = inr (place i hi 0, false) := by
      show Gluing.step E D (place (i + 1) hi' 0, true) = _
      simp [Gluing.step, E, adjoint_newPair_snd]
    rw [h₂] at h₁
    simp [place] at h₁
  have hclosed : Gluing.IsClosedAt E D ⟨i, hi⟩ := by
    rcases hwalk (2 * (m + 2)) with hw | hw <;>
      exact (congrArg Sum.isRight hw).trans rfl
  have hreturns : Gluing.ReturnsAt E D ⟨i, hi⟩ := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [show ((⟨1, by omega⟩ : Fin (2 * (m + 2))) : ℕ) + 1 = 1 + 1 from rfl, Gluing.walk_succ]
    exact (congrArg (Sum.elim inl (Gluing.step E D)) hstep).trans hstep'
  have hfirst' : Gluing.IsFirstAt E D ⟨i, hi⟩ := fun k => by
    rcases hwalk k with hw | hw <;> rw [show ((0 : ℤ), (⟨i, hi⟩ : Fin (m + 2))) = place i hi 0
      from rfl, hw] <;> simp [place]
  have hcirc : Gluing.contractibleCircles E D = 1 := by
    rw [Gluing.contractibleCircles, Finset.card_eq_one]
    refine ⟨⟨i, hi⟩, Finset.ext fun k => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hc, -, hf⟩
      rcases hcases k hc with rfl | rfl
      · rfl
      · exact absurd hf hfirst
    · rintro rfl
      exact ⟨Finset.mem_univ _, hclosed, hreturns, hfirst'⟩
  have hess : Gluing.essentialCircles E D = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => ?_)
    rcases hcases k hk.1 with rfl | rfl
    · exact hk.2.1 hreturns
    · exact hfirst hk.2.2
  have key : ∀ a, (E.comp D).arc (inl a) = inr a := fun a =>
    comp_inl_inr (newPair_inl h a) (adjoint_newPair_skip h a)
  refine ⟨diagram_ext (congrArg (D.loops + E.loops + ·) hess) fun x => ?_, hcirc⟩
  rcases x with a | a
  · exact Or.inl (key a)
  · exact Or.inr ⟨inl a, key a, rfl⟩

end Relations

/-! ### Turning the outer circle -/

section Turning

variable {i : ℕ}

/-- The next point of the same period. -/
theorem place_shift_one {k : ℕ} (hk : k + 1 < m) (q : ℤ) :
    (place k (by omega) q : Point m).shift 1 = place (k + 1) hk q :=
  Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos, place, add_assoc])

/-- The point after the last one of a period. -/
theorem place_shift_last (q : ℤ) :
    (place m (by omega) q : Point (m + 1)).shift 1 = place 0 (by omega) (q + 1) :=
  Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos, place]; ring)

/-- Renumbering commutes with the step to the next point. -/
theorem skip_shift (hi : i + 1 ≤ m) (x : Point m) :
    (skip i x).shift 1 = skip (i + 1) (x.shift 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q, k, hk⟩ := x
  rw [show ((q, ⟨k, hk⟩) : Point (r + 1)) = place k hk q from rfl]
  rcases Nat.lt_or_ge k i with h₁ | h₁
  · rw [skip_place_lt h₁, place_shift_one (by omega), place_shift_one (by omega),
      skip_place_lt (by omega)]
  · rw [skip_place_ge h₁]
    rcases Nat.lt_or_ge k r with h₂ | h₂
    · rw [place_shift_one (by omega), place_shift_one (by omega), skip_place_ge (by omega)]
    · obtain rfl : k = r := by omega
      rw [place_shift_last, place_shift_last, skip_place_lt (by omega)]

/-- Turning the outer circle makes no closed curve. -/
theorem rotation_comp_circles (D : Diagram n m) (c : ℤ) :
    (Diagram.rotation m c).circles D = 0 ∧ ((Diagram.rotation m c).comp D).loops = D.loops :=
  circles_eq_zero fun _ _ _ hu => absurd hu nofun

/-- A new pair turned by one point is a new pair at the next place. -/
theorem turn_newPair (hi : i + 1 ≤ m) :
    (Diagram.rotation (m + 2) 1).comp (newPair m i (by omega)) =
      (newPair m (i + 1) hi).comp (Diagram.rotation m 1) := by
  have hi' : i ≤ m := by omega
  refine diagram_ext ?_ fun x => ?_
  · rw [(newPair_comp_circles _ _).2, (rotation_comp_circles _ _).2]
    rfl
  have key : ∀ a, ((Diagram.rotation (m + 2) 1).comp (newPair m i hi')).arc (inl a) =
        inr ((skip i a).shift 1) ∧
      ((newPair m (i + 1) hi).comp (Diagram.rotation m 1)).arc (inl a) =
        inr ((skip i a).shift 1) := fun a =>
    ⟨comp_inl_inr (newPair_inl hi' a) (Diagram.rotation_arc_inl _ _), by
      rw [newPair_comp_inl, Diagram.rotation_arc_inl, skip_shift hi]; rfl⟩
  have key' : ∀ q, ((Diagram.rotation (m + 2) 1).comp (newPair m i hi')).arc
        (inr (place (i + 1) (by omega) q)) = inr (place (i + 1 + 1) (by omega) q) ∧
      ((newPair m (i + 1) hi).comp (Diagram.rotation m 1)).arc
        (inr (place (i + 1) (by omega) q)) = inr (place (i + 1 + 1) (by omega) q) := fun q =>
    ⟨comp_inr_turn (Diagram.rotation_arc_inr _ _) (by
        rw [← place_shift_one (show i + 1 < m + 2 by omega), Point.shift_shift, add_neg_cancel,
          Point.shift_zero, newPair_fst]) (by
        rw [Diagram.rotation_arc_inl, place_shift_one (by omega)]), newPair_comp_fst _ _ q⟩
  rcases x with a | y
  · exact Or.inl ((key a).1.trans (key a).2.symm)
  · obtain ⟨z, rfl⟩ : ∃ z : Point (m + 2), y = z.shift 1 :=
      ⟨y.shift (-1), by rw [Point.shift_shift, neg_add_cancel, Point.shift_zero]⟩
    rcases skip_cases hi' z with ⟨a, rfl⟩ | hz | hz
    · exact Or.inr ⟨_, key a⟩
    · rw [hz, place_shift_one (by omega)]
      exact Or.inl ((key' _).1.trans (key' _).2.symm)
    · rw [hz, place_shift_one (by omega)]
      exact Or.inr ⟨_, key' _⟩

/-- A new pair at the last place, turned forwards by one point, is one at the first place, turned
backwards by one point: the new curve lies across the cut between the periods. -/
theorem turn_newPair_last :
    (Diagram.rotation (m + 2) 1).comp (newPair m m le_rfl) =
      (Diagram.rotation (m + 2) (-1)).comp (newPair m 0 (Nat.zero_le m)) := by
  refine diagram_ext ?_ fun x => ?_
  · rw [(rotation_comp_circles _ _).2, (rotation_comp_circles _ _).2]
    rfl
  have e : ∀ a : Point m, (skip m a).shift 1 = (skip 0 a).shift (-1) := fun a => by
    obtain ⟨q, k, hk⟩ := a
    rw [show ((q, ⟨k, hk⟩) : Point m) = place k hk q from rfl, skip_place_lt hk,
      skip_place_ge (Nat.zero_le k), place_shift_one (by omega),
      ← place_shift_one (show k + 1 + 1 < m + 2 by omega), Point.shift_shift, add_neg_cancel,
      Point.shift_zero]
  have e₁ : ∀ q : ℤ, (place (m + 1) (by omega) q : Point (m + 2)) =
      (place 0 (by omega) (q + 1)).shift (-1) := fun q => by
    rw [← place_shift_last, Point.shift_shift, add_neg_cancel, Point.shift_zero]
  have e₂ : ∀ q : ℤ, (place 0 (by omega) q : Point (m + 2)) =
      (place 1 (by omega) q).shift (-1) := fun q => by
    rw [← place_shift_one (show 0 + 1 < m + 2 by omega), Point.shift_shift, add_neg_cancel,
      Point.shift_zero]
  have key : ∀ a, ((Diagram.rotation (m + 2) 1).comp (newPair m m le_rfl)).arc (inl a) =
        inr ((skip m a).shift 1) ∧
      ((Diagram.rotation (m + 2) (-1)).comp (newPair m 0 (Nat.zero_le m))).arc (inl a) =
        inr ((skip m a).shift 1) := fun a =>
    ⟨comp_inl_inr (newPair_inl le_rfl a) (Diagram.rotation_arc_inl _ _), by
      rw [e]; exact comp_inl_inr (newPair_inl _ a) (Diagram.rotation_arc_inl _ _)⟩
  have key' : ∀ q, ((Diagram.rotation (m + 2) 1).comp (newPair m m le_rfl)).arc
        (inr (place (m + 1) (by omega) q)) = inr (place 0 (by omega) (q + 1)) ∧
      ((Diagram.rotation (m + 2) (-1)).comp (newPair m 0 (Nat.zero_le m))).arc
        (inr (place (m + 1) (by omega) q)) = inr (place 0 (by omega) (q + 1)) := fun q =>
    ⟨comp_inr_turn (Diagram.rotation_arc_inr _ _) (by
        rw [← place_shift_one (show m + 1 < m + 2 by omega), Point.shift_shift, add_neg_cancel,
          Point.shift_zero, newPair_fst]) (by
        rw [Diagram.rotation_arc_inl, place_shift_last]),
      comp_inr_turn (Diagram.rotation_arc_inr _ _) (by
        rw [e₁, Point.shift_shift, neg_neg, neg_add_cancel, Point.shift_zero,
          newPair_fst]) (by
        rw [Diagram.rotation_arc_inl, ← e₂])⟩
  rcases x with a | y
  · exact Or.inl ((key a).1.trans (key a).2.symm)
  · obtain ⟨z, rfl⟩ : ∃ z : Point (m + 2), y = z.shift 1 :=
      ⟨y.shift (-1), by rw [Point.shift_shift, neg_add_cancel, Point.shift_zero]⟩
    rcases skip_cases le_rfl z with ⟨a, rfl⟩ | hz | hz
    · exact Or.inr ⟨_, key a⟩
    · rw [hz, place_shift_one (by omega)]
      exact Or.inl ((key' _).1.trans (key' _).2.symm)
    · rw [hz, place_shift_last]
      exact Or.inr ⟨_, key' _⟩

end Turning

end FurtherNotions.AnnularLink
