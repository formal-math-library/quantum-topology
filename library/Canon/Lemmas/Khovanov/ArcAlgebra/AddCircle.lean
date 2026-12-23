/-
The bimodule of a flat tangle with one more circle.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionLocality

/-!
# Adding a circle to a flat tangle

Adding a closed component without crossings to a tangle diagram code adds one circle to every
closure of every resolution.  Both arc algebras leave its label alone, so the bimodule becomes
two copies of the old one, the label `X` raising the degree by one and `1` lowering it by one.

## Main definitions and results

* `TangleB.PD.withCircle D`: the code with one more closed component.
* `KhovanovArc.withCircleGenEquiv`: a labelling of the larger code is one of the smaller code and
  a label of the new circle.
* `KhovanovArc.degree_withCircle`, `KhovanovArc.leftMul_withCircle`,
  `KhovanovArc.rightMul_withCircle`.
-/

noncomputable section

open TangleB Finset
open scoped Classical

namespace TangleB.PD

variable {a b : ℕ}

/-- The code with one more closed component without crossings. -/
def withCircle (D : PD a b) : PD a b where
  numCrossings := D.numCrossings
  edge := D.edge
  edge_edge := D.edge_edge
  edge_ne := D.edge_ne
  oddOver := D.oddOver
  loops := D.loops + 1
  planar := D.planar

end TangleB.PD

namespace KhovanovArc

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State)

/-- The resolution of the larger code with the same choices. -/
abbrev withCircleState : D.withCircle.State := s

/-- A point of the code as a point of the larger code. -/
def oldPoint : Point D → Point D.withCircle
  | Sum.inl x => Sum.inl x
  | Sum.inr l => Sum.inr (Fin.castSucc l)

/-- The point of the new closed component. -/
def newPoint : Point D.withCircle :=
  Sum.inr (Fin.last D.loops)

/-- Every point of the larger code is old or new. -/
theorem eq_oldPoint_or_newPoint (x : Point D.withCircle) :
    (∃ y, x = oldPoint D y) ∨ x = newPoint D := by
  rcases x with x | l
  · exact .inl ⟨Sum.inl x, rfl⟩
  · induction l using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨Sum.inr i, rfl⟩

variable (a : Matching n) (c : Matching m)

/-- The circle of a point of the larger code: an old circle, or `none` for the new one. -/
def circleOfPoint : Point D.withCircle → Option (Circle D s a c)
  | Sum.inl x => some (Quotient.mk _ (Sum.inl x))
  | Sum.inr l => Fin.lastCases none (fun i => some (Quotient.mk _ (Sum.inr i))) l

/-- The circle of an old point is its circle. -/
theorem circleOfPoint_oldPoint (y : Point D) :
    circleOfPoint D s a c (oldPoint D y) = some (Quotient.mk _ y) := by
  rcases y with x | l
  · rfl
  · exact Fin.lastCases_castSucc (motive := fun _ => Option (Circle D s a c)) l

/-- The new point has the new circle. -/
theorem circleOfPoint_newPoint : circleOfPoint D s a c (newPoint D) = none := by
  exact Fin.lastCases_last (motive := fun _ => Option (Circle D s a c))

/-- The closures of the larger code by two matchings are those of the code and one more circle. -/
def withCircleEquiv :
    Circle D.withCircle (withCircleState D s) a c ≃ Option (Circle D s a c) where
  toFun := Quotient.lift (circleOfPoint D s a c) fun p q h => by
    induction h with
    | rel p q h =>
      rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
      exact congrArg some (Quotient.sound (.rel _ _ h))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  invFun o := o.elim (Quotient.mk _ (newPoint D)) (Quotient.map (oldPoint D) fun p q h => by
    induction h with
    | rel p q h =>
      rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
      exact .rel _ _ h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih')
  left_inv := fun C => Quotient.inductionOn C fun x => by
    rcases eq_oldPoint_or_newPoint D x with ⟨y, rfl⟩ | rfl
    · simp only [Quotient.lift_mk, circleOfPoint_oldPoint]
      rfl
    · simp only [Quotient.lift_mk, circleOfPoint_newPoint]
      rfl
  right_inv o := by
    rcases o with _ | C
    · exact circleOfPoint_newPoint D s a c
    · exact Quotient.inductionOn C fun y => circleOfPoint_oldPoint D s a c y

/-- A labelling of the larger code is a labelling of the code and a label of the new circle. -/
def withCircleGenEquiv :
    Generator D s × Bool ≃ Generator D.withCircle (withCircleState D s) where
  toFun x := ⟨x.1.1, fun C => (withCircleEquiv D s x.1.1.1 x.1.1.2 C).elim x.2 x.1.2⟩
  invFun v := (⟨v.1, fun C => v.2 ((withCircleEquiv D s v.1.1 v.1.2).symm (some C))⟩,
    v.2 ((withCircleEquiv D s v.1.1 v.1.2).symm none))
  left_inv x := by
    refine Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun C => ?_))) ?_
    · show ((withCircleEquiv D s _ _) ((withCircleEquiv D s _ _).symm (some C))).elim x.2 x.1.2 = _
      rw [Equiv.apply_symm_apply]
      rfl
    · show ((withCircleEquiv D s _ _) ((withCircleEquiv D s _ _).symm none)).elim x.2 x.1.2 = _
      rw [Equiv.apply_symm_apply]
      rfl
  right_inv v := by
    refine Sigma.ext rfl (heq_of_eq (funext fun C => ?_))
    show ((withCircleEquiv D s v.1.1 v.1.2) C).elim _ _ = v.2 C
    conv_rhs => rw [← (withCircleEquiv D s v.1.1 v.1.2).symm_apply_apply C]
    cases (withCircleEquiv D s v.1.1 v.1.2) C <;> rfl

/-- The degree of a labelling is a sum over its circles. -/
theorem degree_eq_sum {D : PD (2 * n) (2 * m)} {s : D.State} (v : Generator D s) :
    v.degree = (∑ C, if v.2 C = true then (1 : ℤ) else -1) + n := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Generator.degree]
  simp [sub_eq_add_neg]

/-- The new label adds one to the degree when it is `X` and subtracts one when it is `1`. -/
theorem degree_withCircle (v : Generator D s) (t : Bool) :
    (withCircleGenEquiv D s (v, t)).degree = v.degree + if t = true then 1 else -1 := by
  rw [degree_eq_sum, degree_eq_sum v]
  have h : (∑ C : Circle D.withCircle (withCircleState D s) v.1.1 v.1.2,
      if (withCircleEquiv D s v.1.1 v.1.2 C).elim t v.2 = true then (1 : ℤ) else -1) =
      (if t = true then 1 else -1) + ∑ C, if v.2 C = true then (1 : ℤ) else -1 :=
    (Equiv.sum_comp (withCircleEquiv D s v.1.1 v.1.2)
      fun o => if o.elim t v.2 = true then (1 : ℤ) else -1).trans (Fintype.sum_option _)
  refine (congrArg (· + (n : ℤ)) h).trans ?_
  ring

/-- The points of the two codes correspond outside the new one. -/
theorem pointsMatch_withCircle :
    PointsMatch (D := D.withCircle) (D' := D) (withCircleState D s) s (oldPoint D) id
      {newPoint D} ∅ a c where
  cover x hx := ((eq_oldPoint_or_newPoint D x).resolve_right hx).imp fun _ h => by rw [h]
  cover' x _ := ⟨x, rfl⟩
  iff y y' := by
    rw [← (withCircleEquiv D s a c).injective.eq_iff]
    show circleOfPoint D s a c (oldPoint D y) = circleOfPoint D s a c (oldPoint D y') ↔ _
    rw [circleOfPoint_oldPoint, circleOfPoint_oldPoint]
    exact Option.some_inj
  ends e := ⟨endPoint D e, rfl, rfl⟩

/-- The new circle passes through no end point. -/
theorem circleAt_newPoint_ne (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    circleAt D.withCircle (withCircleState D s) a c (newPoint D) ≠
      circleAt D.withCircle (withCircleState D s) a c (endPoint D.withCircle e) := fun h => by
  have h' := congrArg (withCircleEquiv D s a c) h
  change circleOfPoint D s a c (newPoint D) = circleOfPoint D s a c (Sum.inl (Sum.inr e)) at h'
  rw [circleOfPoint_newPoint] at h'
  exact Option.some_ne_none _ h'.symm

/-- The label at an old point. -/
theorem label_oldPoint (v : Generator D s) (t : Bool) (y : Point D) :
    (withCircleEquiv D s v.1.1 v.1.2 (circleAt D.withCircle (withCircleState D s) v.1.1 v.1.2
      (oldPoint D y))).elim t v.2 = v.2 (circleAt D s v.1.1 v.1.2 y) := by
  show (circleOfPoint D s _ _ (oldPoint D y)).elim t v.2 = _
  rw [circleOfPoint_oldPoint]
  rfl

/-- The label at the new point. -/
theorem label_newPoint (v : Generator D s) (t : Bool) :
    (withCircleEquiv D s v.1.1 v.1.2 (circleAt D.withCircle (withCircleState D s) v.1.1 v.1.2
      (newPoint D))).elim t v.2 = t := by
  show (circleOfPoint D s _ _ (newPoint D)).elim t v.2 = _
  rw [circleOfPoint_newPoint]
  rfl

/-- The left action leaves the new label alone. -/
theorem leftCoeff_withCircle (h : Generator (vertical m) (verticalState m)) (v w : Generator D s)
    (t t' : Bool) :
    leftCoeff D.withCircle (withCircleState D s) h (withCircleGenEquiv D s (v, t))
        (withCircleGenEquiv D s (w, t')) =
      if t' = t then leftCoeff D s h v w else 0 := by
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := h
  obtain ⟨⟨a, c'⟩, ℓ₂⟩ := v
  obtain ⟨⟨a', d'⟩, ℓ'⟩ := w
  show (if e : c' = c ∧ a' = a ∧ d' = d then _ else 0) =
    if t' = t then (if e : c' = c ∧ a' = a ∧ d' = d then _ else 0) else 0
  by_cases e : c' = c ∧ a' = a ∧ d' = d
  · rw [dif_pos e, dif_pos e]
    obtain ⟨rfl, rfl, rfl⟩ := e
    by_cases ht : t' = t
    · subst ht
      rw [if_pos rfl]
      exact leftSurfaceCoeff_transfer (pointsMatch_withCircle D s a' c')
        (pointsMatch_withCircle D s a' d')
        (fun y => (label_oldPoint D s ⟨(a', c'), ℓ₂⟩ t' y).symm)
        (fun y => (label_oldPoint D s ⟨(a', d'), ℓ'⟩ t' y).symm)
        (fun x hx => by
          obtain rfl := hx
          exact (label_newPoint D s ⟨(a', c'), ℓ₂⟩ t').trans
            (label_newPoint D s ⟨(a', d'), ℓ'⟩ t').symm)
        fun x hx => hx.elim
    · rw [if_neg ht]
      by_contra hne
      exact ht ((label_newPoint D s ⟨(a', d'), ℓ'⟩ t').symm.trans
        ((eq_of_leftSurfaceCoeff_ne_zero hne (circleAt_newPoint_ne D s a' c')).symm.trans
          (label_newPoint D s ⟨(a', c'), ℓ₂⟩ t)))
  · rw [dif_neg e, dif_neg e, ite_self]

/-- The right action leaves the new label alone. -/
theorem rightCoeff_withCircle (v : Generator D s) (h : Generator (vertical n) (verticalState n))
    (w : Generator D s) (t t' : Bool) :
    rightCoeff D.withCircle (withCircleState D s) (withCircleGenEquiv D s (v, t)) h
        (withCircleGenEquiv D s (w, t')) =
      if t' = t then rightCoeff D s v h w else 0 := by
  obtain ⟨⟨a, b⟩, ℓ₁⟩ := h
  obtain ⟨⟨b', c⟩, ℓ₂⟩ := v
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  show (if e : b = b' ∧ a' = a ∧ c' = c then _ else 0) =
    if t' = t then (if e : b = b' ∧ a' = a ∧ c' = c then _ else 0) else 0
  by_cases e : b = b' ∧ a' = a ∧ c' = c
  · rw [dif_pos e, dif_pos e]
    obtain ⟨rfl, rfl, rfl⟩ := e
    by_cases ht : t' = t
    · subst ht
      rw [if_pos rfl]
      exact rightSurfaceCoeff_transfer (pointsMatch_withCircle D s b c')
        (pointsMatch_withCircle D s a' c')
        (fun y => (label_oldPoint D s ⟨(b, c'), ℓ₂⟩ t' y).symm)
        (fun y => (label_oldPoint D s ⟨(a', c'), ℓ'⟩ t' y).symm)
        (fun x hx => by
          obtain rfl := hx
          exact (label_newPoint D s ⟨(b, c'), ℓ₂⟩ t').trans
            (label_newPoint D s ⟨(a', c'), ℓ'⟩ t').symm)
        fun x hx => hx.elim
    · rw [if_neg ht]
      by_contra hne
      exact ht ((label_newPoint D s ⟨(a', c'), ℓ'⟩ t').symm.trans
        ((eq_of_rightSurfaceCoeff_ne_zero hne (circleAt_newPoint_ne D s b c')).symm.trans
          (label_newPoint D s ⟨(b, c'), ℓ₂⟩ t)))
  · rw [dif_neg e, dif_neg e, ite_self]

/-- On each of the two copies the left action is the old one. -/
theorem leftMul_withCircle (x : ArcAlgebra m)
    (f : Generator D.withCircle (withCircleState D s) → ℤ) (t : Bool) (w : Generator D s) :
    leftMul D.withCircle (withCircleState D s) x f (withCircleGenEquiv D s (w, t)) =
      leftMul D s x (fun g => f (withCircleGenEquiv D s (g, t))) w := by
  show ∑ p, ∑ q, x p * f q * leftCoeff _ _ p q _ = ∑ p, ∑ g, x p * f _ * leftCoeff D s p g w
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (withCircleGenEquiv D s), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_eq_single t fun t' h => by rw [leftCoeff_withCircle, if_neg (Ne.symm h), mul_zero],
    leftCoeff_withCircle, if_pos rfl]

/-- On each of the two copies the right action is the old one. -/
theorem rightMul_withCircle (f : Generator D.withCircle (withCircleState D s) → ℤ)
    (y : ArcAlgebra n) (t : Bool) (w : Generator D s) :
    rightMul D.withCircle (withCircleState D s) f y (withCircleGenEquiv D s (w, t)) =
      rightMul D s (fun g => f (withCircleGenEquiv D s (g, t))) y w := by
  show ∑ q, ∑ p, f q * y p * rightCoeff _ _ q p _ = ∑ g, ∑ p, f _ * y p * rightCoeff D s g p w
  rw [← Equiv.sum_comp (withCircleGenEquiv D s), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_eq_single t fun t' h => Finset.sum_eq_zero fun p _ => by
    rw [rightCoeff_withCircle, if_neg (Ne.symm h), mul_zero]]
  exact Finset.sum_congr rfl fun p _ => by rw [rightCoeff_withCircle, if_pos rfl]

end KhovanovArc
