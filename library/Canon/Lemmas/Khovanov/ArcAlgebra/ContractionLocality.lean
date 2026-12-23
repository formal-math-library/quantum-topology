/-
The contraction maps of flat-tangle bimodules depend only on the end points.
-/
import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceLocality

/-!
# Locality of the contraction maps

The left and the right contraction map of a resolution touch only the circles through the end
points of the tangle: a circle through no end point keeps its label, and two resolutions, of one
or of two codes, whose closures join the end points in the same way have equal matrix entries.

## Main results

* `KhovanovArc.eq_of_leftSurfaceCoeff_ne_zero`, `KhovanovArc.eq_of_rightSurfaceCoeff_ne_zero`.
* `KhovanovArc.leftSurfaceCoeff_transfer`, `KhovanovArc.rightSurfaceCoeff_transfer`: equality of
  the entries of two resolutions whose points correspond outside spectator circles.
-/

open TangleB

namespace KhovanovArc

variable {m n : ℕ}

/-- An end point as a point of a code. -/
def endPoint (D : PD (2 * n) (2 * m)) (e : Fin (2 * n) ⊕ Fin (2 * m)) : Point D :=
  Sum.inl (Sum.inr e)

/-- The circle through a point in a closure of a resolution. -/
def circleAt (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) (x : Point D) :
    Circle D s a c :=
  Quotient.mk (circleSetoid D (closing D s a c)) x

/-- Two points are joined by an arc of the code or of the resolution. -/
def OpenLinked (D : PD (2 * n) (2 * m)) (s : D.State) : Point D → Point D → Prop
  | Sum.inl x, Sum.inl y => y = D.edge x ∨ ∃ k, x = Sum.inl k ∧ y = Sum.inl (D.smooth s k)
  | _, _ => False

variable {D : PD (2 * n) (2 * m)} {s : D.State}

/-- Points joined in the resolution are on one circle of every closure. -/
theorem circleAt_eq_of_open {x y : Point D} (h : Relation.EqvGen (OpenLinked D s) x y)
    (a : Matching n) (c : Matching m) : circleAt D s a c x = circleAt D s a c y := by
  refine Quotient.sound (Relation.EqvGen.mono (fun p q hpq => ?_) _ _ h)
  rcases p with p | p <;> rcases q with q | q <;> try exact hpq.elim
  rcases hpq with hpq | ⟨k, rfl, rfl⟩
  · exact Or.inl hpq
  · exact Or.inr rfl

/-- A component of the resolution without end points is a circle of every closure. -/
theorem open_of_circleAt_eq {x y : Point D}
    (hx : ∀ e, ¬ Relation.EqvGen (OpenLinked D s) x (endPoint D e)) {a : Matching n}
    {c : Matching m} (h : circleAt D s a c x = circleAt D s a c y) :
    Relation.EqvGen (OpenLinked D s) x y := by
  have key : ∀ p q, Relation.EqvGen (Linked D (closing D s a c)) p q →
      (Relation.EqvGen (OpenLinked D s) x p ↔ Relation.EqvGen (OpenLinked D s) x q) := by
    intro p q hpq
    induction hpq with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel p q hpq =>
      rcases p with p | p <;> rcases q with q | q <;> try exact hpq.elim
      have step : q = D.edge p ∨ (∃ k, p = Sum.inl k ∧ q = Sum.inl (D.smooth s k)) →
          (Relation.EqvGen (OpenLinked D s) x (Sum.inl p) ↔
            Relation.EqvGen (OpenLinked D s) x (Sum.inl q)) := fun h =>
        ⟨fun h' => h'.trans _ _ _ (.rel _ _ h), fun h' => h'.trans _ _ _ (.symm _ _ (.rel _ _ h))⟩
      rcases hpq with hpq | hpq
      · exact step (Or.inl hpq)
      · rcases p with k | (i | j)
        · exact step (Or.inr ⟨k, rfl, hpq⟩)
        all_goals
          subst hpq
          exact iff_of_false (hx _) (hx _)
  exact (key x y (Quotient.exact h)).1 (.refl _)

/-- **The circles of two closures of a resolution form a surface** that is a cylinder away from
the end points. -/
theorem isSurface (D : PD (2 * n) (2 * m)) (s : D.State) (a a' : Matching n) (c c' : Matching m) :
    IsSurface (circleAt D s a c) (circleAt D s a' c')
      (fun x => Quotient.mk (pieceSetoid D (closing D s a c) (closing D s a' c')) x)
      (endPoint D) where
  surj_fst := Quotient.mk_surjective
  surj_snd := Quotient.mk_surjective
  surj_piece := Quotient.mk_surjective
  piece x y := by
    constructor
    · intro h
      refine Relation.EqvGen.mono (fun p q hpq => ?_) _ _ (Quotient.exact h)
      exact hpq.imp (fun h => Quotient.sound (.rel _ _ h)) fun h => Quotient.sound (.rel _ _ h)
    · intro h
      refine Quotient.sound ?_
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
      | rel p q hpq =>
        rcases hpq with hpq | hpq
        · exact Relation.EqvGen.mono (fun _ _ => Or.inl) _ _ (Quotient.exact hpq)
        · exact Relation.EqvGen.mono (fun _ _ => Or.inr) _ _ (Quotient.exact hpq)
  dichotomy x := by
    by_cases h : ∃ e, Relation.EqvGen (OpenLinked D s) x (endPoint D e)
    · obtain ⟨e, he⟩ := h
      exact Or.inl ⟨e, circleAt_eq_of_open he a c, circleAt_eq_of_open he a' c'⟩
    · exact Or.inr fun e => ⟨fun he => h ⟨e, open_of_circleAt_eq (fun e' h' => h ⟨e', h'⟩) he⟩,
        fun he => h ⟨e, open_of_circleAt_eq (fun e' h' => h ⟨e', h'⟩) he⟩⟩
  inner x y hx := by
    have hopen : ∀ e, ¬ Relation.EqvGen (OpenLinked D s) x (endPoint D e) :=
      fun e he => hx e (circleAt_eq_of_open he a c)
    exact ⟨fun h => circleAt_eq_of_open (open_of_circleAt_eq hopen h) a' c',
      fun h => circleAt_eq_of_open (open_of_circleAt_eq hopen h) a c⟩

/-- An end point over a point of the vertical flat tangle, at the top line. -/
def topEnd : Point (vertical m) → Fin (2 * n) ⊕ Fin (2 * m)
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => Sum.inr (Sum.elim id id p)
  | Sum.inr l => l.elim0

/-- An end point over a point of the vertical flat tangle, at the bottom line. -/
def bottomEnd : Point (vertical n) → Fin (2 * n) ⊕ Fin (2 * m)
  | Sum.inl (Sum.inl x) => x.1.elim0
  | Sum.inl (Sum.inr p) => Sum.inl (Sum.elim id id p)
  | Sum.inr l => l.elim0

/-- The end point of a circle of the vertical closure, at the top line. -/
noncomputable def circleTopEnd {c d : Matching m}
    (C : Circle (vertical m) (verticalState m) c d) : Fin (2 * n) ⊕ Fin (2 * m) :=
  topEnd (Quotient.out C)

/-- The end point of a circle of the vertical closure, at the bottom line. -/
noncomputable def circleBottomEnd {a a' : Matching n}
    (C : Circle (vertical n) (verticalState n) a a') : Fin (2 * n) ⊕ Fin (2 * m) :=
  bottomEnd (Quotient.out C)

/-- The saddles at the top line, counted on the end points. -/
theorem topSaddles_eq (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) (k : Piece D f g) :
    topSaddles D f g k = (((Finset.univ : Finset (Fin (2 * m))).map
      (Function.Embedding.inr (α := Fin (2 * n)))).filter fun e =>
        Quotient.mk (pieceSetoid D f g) (endPoint D e) = k).card / 2 := by
  rw [topSaddles, Finset.filter_map, Finset.card_map]
  rfl

/-- The saddles at the bottom line, counted on the end points. -/
theorem bottomSaddles_eq (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart) (k : Piece D f g) :
    bottomSaddles D f g k = (((Finset.univ : Finset (Fin (2 * n))).map
      (Function.Embedding.inl (β := Fin (2 * m)))).filter fun e =>
        Quotient.mk (pieceSetoid D f g) (endPoint D e) = k).card / 2 := by
  rw [bottomSaddles, Finset.filter_map, Finset.card_map]
  rfl

/-- The entry of the left contraction, with the incoming circles of the algebra attached at their
end points. -/
theorem leftSurfaceCoeff_eq (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n)
    (c d : Matching m) (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool)
    (ℓ₂ : Circle D s a c → Bool) (ℓ' : Circle D s a d → Bool) :
    let f := closing D s a c
    let g := closing D s a d
    let ι : Circle (vertical m) (verticalState m) c d ⊕ Circle D s a c → Piece D f g :=
      Sum.elim (fun C => Quotient.mk _ (endPoint D (circleTopEnd C))) (pieceOfFirst D f g)
    leftSurfaceCoeff D s a c d ℓ₁ ℓ₂ ℓ' =
      surfaceCoeff ι (pieceOfSecond D f g)
        (genusOfSaddles ι (pieceOfSecond D f g) (topSaddles D f g)) (Sum.elim ℓ₁ ℓ₂) ℓ' := by
  intro f g ι
  have h : Sum.elim (Quotient.map (toTop D) fun _ _ h => toTop_piece D s a c d h)
      (pieceOfFirst D f g) = ι := by
    funext C
    rcases C with C | C
    · show Quotient.map (toTop D) _ C = _
      obtain ⟨p, hp⟩ : ∃ p, p = Quotient.out C := ⟨_, rfl⟩
      conv_lhs => rw [← Quotient.out_eq C, ← hp]
      show Quotient.mk _ (toTop D p) = Quotient.mk _ (endPoint D (topEnd (Quotient.out C)))
      rw [← hp]
      rcases p with (x | q) | l
      · exact x.1.elim0
      · rfl
      · exact l.elim0
    · rfl
  exact congrArg (fun J => surfaceCoeff J (pieceOfSecond D f g)
    (genusOfSaddles J (pieceOfSecond D f g) (topSaddles D f g)) (Sum.elim ℓ₁ ℓ₂) ℓ') h

/-- The entry of the right contraction, with the incoming circles of the algebra first and
attached at their end points. -/
theorem rightSurfaceCoeff_eq (D : PD (2 * n) (2 * m)) (s : D.State) (a a' : Matching n)
    (c : Matching m) (ℓ₁ : Circle D s a' c → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool) (ℓ' : Circle D s a c → Bool) :
    let f := closing D s a' c
    let g := closing D s a c
    let ι : Circle (vertical n) (verticalState n) a a' ⊕ Circle D s a' c → Piece D f g :=
      Sum.elim (fun C => Quotient.mk _ (endPoint D (circleBottomEnd C))) (pieceOfFirst D f g)
    rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ ℓ' =
      surfaceCoeff ι (pieceOfSecond D f g)
        (genusOfSaddles ι (pieceOfSecond D f g) (bottomSaddles D f g)) (Sum.elim ℓ₂ ℓ₁) ℓ' := by
  intro f g ι
  have h : (Quotient.map (toBottom D) fun _ _ h => toBottom_piece D s a a' c h :
      Circle (vertical n) (verticalState n) a a' → Piece D f g) =
      fun C => Quotient.mk _ (endPoint D (circleBottomEnd C)) := by
    funext C
    obtain ⟨p, hp⟩ : ∃ p, p = Quotient.out C := ⟨_, rfl⟩
    conv_lhs => rw [← Quotient.out_eq C, ← hp]
    show Quotient.mk _ (toBottom D p) = Quotient.mk _ (endPoint D (bottomEnd (Quotient.out C)))
    rw [← hp]
    rcases p with (x | q) | l
    · exact x.1.elim0
    · rfl
    · exact l.elim0
  refine (congrArg (fun J => surfaceCoeff (Sum.elim (pieceOfFirst D f g) J) (pieceOfSecond D f g)
    (genusOfSaddles (Sum.elim (pieceOfFirst D f g) J) (pieceOfSecond D f g) (bottomSaddles D f g))
    (Sum.elim ℓ₁ ℓ₂) ℓ') h).trans ?_
  exact surfaceCoeff_swap _ _ _ _ _ _ _

/-- **A circle through no end point keeps its label** under the left contraction. -/
theorem eq_of_leftSurfaceCoeff_ne_zero {a : Matching n} {c d : Matching m}
    {ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool} {ℓ₂ : Circle D s a c → Bool}
    {ℓ' : Circle D s a d → Bool} (hne : leftSurfaceCoeff D s a c d ℓ₁ ℓ₂ ℓ' ≠ 0) {x : Point D}
    (hx : ∀ e, circleAt D s a c x ≠ circleAt D s a c (endPoint D e)) :
    ℓ₂ (circleAt D s a c x) = ℓ' (circleAt D s a d x) := by
  rw [leftSurfaceCoeff_eq] at hne
  exact (isSurface D s a a c d).eq_of_surfaceCoeff_ne_zero (fun _ => rfl) (fun _ => rfl)
    (topSaddles_eq D _ _) hne hx

/-- **A circle through no end point keeps its label** under the right contraction. -/
theorem eq_of_rightSurfaceCoeff_ne_zero {a a' : Matching n} {c : Matching m}
    {ℓ₁ : Circle D s a' c → Bool} {ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool}
    {ℓ' : Circle D s a c → Bool} (hne : rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ ℓ' ≠ 0) {x : Point D}
    (hx : ∀ e, circleAt D s a' c x ≠ circleAt D s a' c (endPoint D e)) :
    ℓ₁ (circleAt D s a' c x) = ℓ' (circleAt D s a c x) := by
  rw [rightSurfaceCoeff_eq] at hne
  exact (isSurface D s a' a c c).eq_of_surfaceCoeff_ne_zero (fun _ => rfl) (fun _ => rfl)
    (bottomSaddles_eq D _ _) hne hx

/-- The points of two resolutions correspond, for the closure by `a` and `c`, along two maps from
common points: outside the spectators every point is on the circle of a common point, the maps
keep the relation of lying on one circle, and every end point is on the circle of a common point
in both. -/
structure PointsMatch {D' : PD (2 * n) (2 * m)} {Y : Type*} (s : D.State) (t : D'.State)
    (φ : Y → Point D) (φ' : Y → Point D') (O : Set (Point D)) (O' : Set (Point D'))
    (a : Matching n) (c : Matching m) : Prop where
  cover : ∀ x, x ∉ O → ∃ y, circleAt D s a c x = circleAt D s a c (φ y)
  cover' : ∀ x, x ∉ O' → ∃ y, circleAt D' t a c x = circleAt D' t a c (φ' y)
  iff : ∀ y y', circleAt D s a c (φ y) = circleAt D s a c (φ y') ↔
    circleAt D' t a c (φ' y) = circleAt D' t a c (φ' y')
  ends : ∀ e, ∃ y, circleAt D s a c (endPoint D e) = circleAt D s a c (φ y) ∧
    circleAt D' t a c (endPoint D' e) = circleAt D' t a c (φ' y)

variable {D' : PD (2 * n) (2 * m)} {t : D'.State} {Y : Type*} {φ : Y → Point D}
  {φ' : Y → Point D'} {O : Set (Point D)} {O' : Set (Point D')}

/-- Corresponding resolutions join the end points in the same way. -/
theorem PointsMatch.end_iff {a : Matching n} {c : Matching m}
    (h : PointsMatch s t φ φ' O O' a c) (e e' : Fin (2 * n) ⊕ Fin (2 * m)) :
    circleAt D s a c (endPoint D e) = circleAt D s a c (endPoint D e') ↔
      circleAt D' t a c (endPoint D' e) = circleAt D' t a c (endPoint D' e') := by
  obtain ⟨y, h1, h2⟩ := h.ends e
  obtain ⟨y', h1', h2'⟩ := h.ends e'
  rw [h1, h1', h2, h2']
  exact h.iff y y'

/-- Labellings that agree on corresponding points agree at the end points. -/
theorem PointsMatch.label_end {a : Matching n} {c : Matching m}
    (h : PointsMatch s t φ φ' O O' a c) {ℓ : Circle D s a c → Bool} {L : Circle D' t a c → Bool}
    (hL : ∀ y, L (circleAt D' t a c (φ' y)) = ℓ (circleAt D s a c (φ y)))
    (e : Fin (2 * n) ⊕ Fin (2 * m)) :
    ℓ (circleAt D s a c (endPoint D e)) = L (circleAt D' t a c (endPoint D' e)) := by
  obtain ⟨y, h1, h2⟩ := h.ends e
  rw [h1, h2, hL]

/-- **The left contraction is local.**  If the points of two resolutions correspond for both
closures, the labels agree at common points and the spectators keep their labels, the entries of
the two left contractions are equal. -/
theorem leftSurfaceCoeff_transfer {a : Matching n} {c d : Matching m}
    (hc : PointsMatch s t φ φ' O O' a c) (hd : PointsMatch s t φ φ' O O' a d)
    {ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool} {ℓ₂ : Circle D s a c → Bool}
    {ℓ' : Circle D s a d → Bool} {L₂ : Circle D' t a c → Bool} {L' : Circle D' t a d → Bool}
    (h₂ : ∀ y, L₂ (circleAt D' t a c (φ' y)) = ℓ₂ (circleAt D s a c (φ y)))
    (h' : ∀ y, L' (circleAt D' t a d (φ' y)) = ℓ' (circleAt D s a d (φ y)))
    (hO : ∀ w ∈ O, ℓ₂ (circleAt D s a c w) = ℓ' (circleAt D s a d w))
    (hO' : ∀ w ∈ O', L₂ (circleAt D' t a c w) = L' (circleAt D' t a d w)) :
    leftSurfaceCoeff D s a c d ℓ₁ ℓ₂ ℓ' = leftSurfaceCoeff D' t a c d ℓ₁ L₂ L' := by
  rw [leftSurfaceCoeff_eq, leftSurfaceCoeff_eq]
  exact (isSurface D s a a c d).surfaceCoeff_transfer (fun _ => rfl) (fun _ => rfl)
    (topSaddles_eq D _ _) (isSurface D' t a a c d) (fun _ => rfl) (fun _ => rfl)
    (topSaddles_eq D' _ _) hc.end_iff hd.end_iff (hc.label_end h₂) (hd.label_end h')
    ⟨(isSurface D' t a a c d).inner_eq_of_points hO' hc.cover' hc.ends hc.iff h₂ h',
      (isSurface D s a a c d).inner_eq_of_points hO hc.cover
        (fun e => (hc.ends e).imp fun _ h => h.symm) (fun y y' => (hc.iff y y').symm)
        (fun y => (h₂ y).symm) fun y => (h' y).symm⟩

/-- **The right contraction is local.**  If the points of two resolutions correspond for both
closures, the labels agree at common points and the spectators keep their labels, the entries of
the two right contractions are equal. -/
theorem rightSurfaceCoeff_transfer {a a' : Matching n} {c : Matching m}
    (ha' : PointsMatch s t φ φ' O O' a' c) (ha : PointsMatch s t φ φ' O O' a c)
    {ℓ₁ : Circle D s a' c → Bool} {ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool}
    {ℓ' : Circle D s a c → Bool} {L₁ : Circle D' t a' c → Bool} {L' : Circle D' t a c → Bool}
    (h₁ : ∀ y, L₁ (circleAt D' t a' c (φ' y)) = ℓ₁ (circleAt D s a' c (φ y)))
    (h' : ∀ y, L' (circleAt D' t a c (φ' y)) = ℓ' (circleAt D s a c (φ y)))
    (hO : ∀ w ∈ O, ℓ₁ (circleAt D s a' c w) = ℓ' (circleAt D s a c w))
    (hO' : ∀ w ∈ O', L₁ (circleAt D' t a' c w) = L' (circleAt D' t a c w)) :
    rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ ℓ' = rightSurfaceCoeff D' t a a' c L₁ ℓ₂ L' := by
  rw [rightSurfaceCoeff_eq, rightSurfaceCoeff_eq]
  exact (isSurface D s a' a c c).surfaceCoeff_transfer (fun _ => rfl) (fun _ => rfl)
    (bottomSaddles_eq D _ _) (isSurface D' t a' a c c) (fun _ => rfl) (fun _ => rfl)
    (bottomSaddles_eq D' _ _) ha'.end_iff ha.end_iff (ha'.label_end h₁) (ha.label_end h')
    ⟨(isSurface D' t a' a c c).inner_eq_of_points hO' ha'.cover' ha'.ends ha'.iff h₁ h',
      (isSurface D s a' a c c).inner_eq_of_points hO ha'.cover
        (fun e => (ha'.ends e).imp fun _ h => h.symm) (fun y y' => (ha'.iff y y').symm)
        (fun y => (h₁ y).symm) fun y => (h' y).symm⟩

end KhovanovArc
