import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

/-!
# The circles of two matchings

The matchings of the arc algebra are the crossingless matchings, and the circles of the closed
vertical flat tangle `W(c) Vert a` are the classes of the `2n` points under the arcs of `a` and `c`.
-/

open TangleB

namespace KhovanovArc

variable {n : ℕ}

namespace Matching

/-- A matching as an involution of the points. -/
def toCrossingless (a : Matching n) : CrossinglessMatching n where
  pair := a.partner
  involutive := a.partner_partner
  pair_ne := a.partner_ne
  noncrossing i j hij hja haij := by
    refine a.2.2.2 (Sum.inr (a.partner j)) (Sum.inr (a.partner i)) ?_ ?_ ?_
    all_goals simp only [a.apply_inr, a.partner_partner, TemperleyLiebB.boundaryPos, zero_add]
    all_goals rw [Fin.lt_def] at hij hja haij
    all_goals have := (a.partner i).isLt
    all_goals have := (a.partner j).isLt
    all_goals omega

/-- An involution without crossings as a matching. -/
def ofCrossingless (a : CrossinglessMatching n) : Matching n :=
  ⟨Sum.elim (fun j => j.elim0) fun i => Sum.inr (a.pair i), by
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | i)
      · exact j.elim0
      · simp [a.involutive i]
    · rintro (j | i)
      · exact j.elim0
      · exact fun h => a.pair_ne i (Sum.inr_injective h)
    · rintro (i | i) (j | j)
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      intro h1 h2 h3
      simp only [Sum.elim_inr, TemperleyLiebB.boundaryPos, zero_add] at h1 h2 h3
      have := i.isLt
      have := j.isLt
      have := (a.pair i).isLt
      have := (a.pair j).isLt
      refine a.noncrossing (a.pair j) (a.pair i) ?_ ?_ ?_
      · rw [Fin.lt_def]; omega
      · rw [a.involutive, Fin.lt_def]; omega
      · rw [a.involutive, a.involutive, Fin.lt_def]; omega⟩

/-- The matchings of the arc algebra are the crossingless matchings. -/
def equivCrossingless : Matching n ≃ CrossinglessMatching n where
  toFun := toCrossingless
  invFun := ofCrossingless
  left_inv a := by
    apply Subtype.ext
    funext p
    rcases p with j | i
    · exact j.elim0
    · exact (a.apply_inr i).symm
  right_inv _ := CrossinglessMatching.ext rfl

end Matching

/-- The place of a point of the vertical flat tangle among the `2n` points. -/
def index : Point (vertical n) → Fin (2 * n)
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => Sum.elim id id p
  | Sum.inr l => l.elim0

/-- The bottom point of the vertical flat tangle at a place. -/
def bottomPoint (i : Fin (2 * n)) : Point (vertical n) :=
  Sum.inl (Sum.inr (Sum.inl i))

variable (f : (vertical n).Dart → (vertical n).Dart)

/-- The two ends of a vertical segment lie on one circle. -/
theorem circleSetoid_bottom_top (i : Fin (2 * n)) :
    circleSetoid (vertical n) f (bottomPoint i) (Sum.inl (Sum.inr (Sum.inr i))) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- A point lies on the circle of the bottom point with its index. -/
theorem circleSetoid_index (p : Point (vertical n)) :
    circleSetoid (vertical n) f (bottomPoint (index p)) p := by
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · exact Relation.EqvGen.refl _
  · exact circleSetoid_bottom_top f i
  · exact l.elim0

/-- Following one step in a closure of the vertical flat tangle stays on a circle of the two
matchings. -/
theorem linked_circles (a c : Matching n) {p q : Point (vertical n)}
    (h : Linked (vertical n) (closing (vertical n) (verticalState n) a c) p q) :
    (a.toCrossingless.circles c.toCrossingless) (index p) (index q) := by
  rcases p with (x | i | i) | l <;> rcases q with (y | j | j) | l' <;>
    first
      | exact x.1.elim0 | exact y.1.elim0 | exact l.elim0 | exact l'.elim0 | skip
  all_goals rcases h with h | h
  all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at h
  all_goals subst h
  all_goals first
    | exact Relation.EqvGen.refl _
    | exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    | exact Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Points on one circle of two matchings lie on one circle of the closed vertical tangle. -/
theorem circleSetoid_of_circles (a c : Matching n) {i j : Fin (2 * n)}
    (h : (a.toCrossingless.circles c.toCrossingless) i j) :
    circleSetoid (vertical n) (closing (vertical n) (verticalState n) a c)
      (bottomPoint i) (bottomPoint j) := by
  induction h with
  | rel i j h =>
    rcases h with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · exact Relation.EqvGen.trans _ _ _ (circleSetoid_bottom_top _ i)
        (Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inr (c.partner i)))) _
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
          (Relation.EqvGen.symm _ _ (circleSetoid_bottom_top _ _)))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The circles of the vertical closure are the circles of the two matchings. -/
def circleEquiv (a c : Matching n) : Circle (vertical n) (verticalState n) a c ≃
    Quotient (a.toCrossingless.circles c.toCrossingless) where
  toFun := Quotient.lift (fun p => Quotient.mk _ (index p)) fun p q h => Quotient.sound (by
    induction (h : circleSetoid (vertical n) _ p q) with
    | rel p q h => exact linked_circles a c h
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')
  invFun := Quotient.lift (fun i => Quotient.mk _ (bottomPoint i)) fun _ _ h =>
    Quotient.sound (circleSetoid_of_circles a c h)
  left_inv := Quotient.ind fun p => Quotient.sound (circleSetoid_index _ p)
  right_inv := Quotient.ind fun _ => rfl

/-- A step of the closure by `c` on both lines stays on a circle of the closure by `c` and `d`. -/
theorem circleSetoid_of_linked_corner (c d : Matching n) {p q : Point (vertical n)}
    (h : Linked (vertical n) (closing (vertical n) (verticalState n) c c) p q) :
    circleSetoid (vertical n) (closing (vertical n) (verticalState n) c d) p q := by
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (circleSetoid_index _ p))
    (Relation.EqvGen.trans _ _ _ (circleSetoid_of_circles c d ?_) (circleSetoid_index _ q))
  have hc : ∀ {i j}, (c.toCrossingless.circles c.toCrossingless) i j →
      (c.toCrossingless.circles d.toCrossingless) i j := fun {i j} hij => by
    induction hij with
    | rel i j h => exact Relation.EqvGen.rel _ _ (Or.inl (h.elim id id))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  exact hc (linked_circles c c h)

/-- In a contraction against a corner each component of the surface is a single outgoing circle. -/
theorem pieceOfSecond_bijective {f g : (vertical n).Dart → (vertical n).Dart}
    (h : ∀ p q, Linked (vertical n) f p q → circleSetoid (vertical n) g p q) :
    Function.Bijective (pieceOfSecond (vertical n) f g) := by
  refine ⟨Quotient.ind fun p => Quotient.ind fun q e => Quotient.sound ?_,
    Quotient.ind fun p => ⟨Quotient.mk _ p, rfl⟩⟩
  have e' : pieceSetoid (vertical n) f g p q := Quotient.exact e
  induction e' with
  | rel p q h' => exact h'.elim (h p q) (Relation.EqvGen.rel _ _)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ h' ih => exact Relation.EqvGen.symm _ _ (ih (Quotient.sound h'))
  | trans _ _ _ h1 h2 ih ih' =>
    exact Relation.EqvGen.trans _ _ _ (ih (Quotient.sound h1)) (ih' (Quotient.sound h2))

end KhovanovArc
