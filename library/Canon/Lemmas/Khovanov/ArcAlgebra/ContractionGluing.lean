import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionSurface
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceCoeff

/-!
# Gluing contraction and saddle cobordisms

Two orders of contracting, or of contracting and making saddles, give glued surfaces with the same
components and the same numbers of saddles, hence the same matrices.

## Main results

* `KhovanovArc.sum_leftSurfaceCoeff_left`, `…_rightSurfaceCoeff_right`, `…_left_right`: the three
  associativity laws on matrices.
* `KhovanovArc.sum_saddleSurfaceCoeff_left`, `…_right`, `…_comm`: saddles and contractions, and
  two saddles.
-/

noncomputable section

open TangleB Finset EdgeProduct
open scoped Classical

namespace KhovanovArc

variable {m n : ℕ} {D : PD (2 * n) (2 * m)}

/-- The components of the surface through several closures. -/
def spanSetoid (D : PD (2 * n) (2 * m)) (fs : List (D.Dart → D.Dart)) : Setoid (Point D) :=
  Relation.EqvGen.setoid fun p q => ∃ f ∈ fs, Linked D f p q

local instance (priority := high) spanFintype (fs : List (D.Dart → D.Dart)) :
    Fintype (Quotient (spanSetoid D fs)) :=
  Fintype.ofFinite _

/-- Points in one piece of two listed maps are in one class of the span of the list. -/
theorem spanSetoid_of_piece {fs : List (D.Dart → D.Dart)} {f g : D.Dart → D.Dart} (hf : f ∈ fs)
    (hg : g ∈ fs) : pieceSetoid D f g ≤ spanSetoid D fs := fun p q h =>
  Relation.EqvGen.mono (fun _ _ => Or.rec (fun h => ⟨f, hf, h⟩) fun h => ⟨g, hg, h⟩) p q h

/-- The component in a larger surface. -/
def pieceToSpan (fs : List (D.Dart → D.Dart)) {f g : D.Dart → D.Dart} (hf : f ∈ fs)
    (hg : g ∈ fs) : Piece D f g → Quotient (spanSetoid D fs) :=
  Quotient.map id fun _ _ h => spanSetoid_of_piece hf hg h

/-- Every class of the span comes from a piece. -/
theorem pieceToSpan_surjective (fs : List (D.Dart → D.Dart)) {f g : D.Dart → D.Dart}
    (hf : f ∈ fs) (hg : g ∈ fs) : Function.Surjective (pieceToSpan fs hf hg) := fun c =>
  Quotient.inductionOn c fun p => ⟨Quotient.mk _ p, rfl⟩

/-- Components of a glued surface that are joined by the steps are generated. -/
theorem eqvGen_of_steps {fs : List (D.Dart → D.Dart)} {f g : D.Dart → D.Dart} (hf : f ∈ fs)
    (hg : g ∈ fs) {E : Piece D f g → Piece D f g → Prop}
    (step : ∀ h ∈ fs, ∀ p q, Linked D h p q →
      Relation.EqvGen E (Quotient.mk _ p) (Quotient.mk _ q))
    (γ γ' : Piece D f g) (h : pieceToSpan fs hf hg γ = pieceToSpan fs hf hg γ') :
    Relation.EqvGen E γ γ' := by
  induction γ using Quotient.inductionOn with
  | h p =>
    induction γ' using Quotient.inductionOn with
    | h q =>
      have hpq : spanSetoid D fs p q := Quotient.exact h
      clear h
      induction hpq with
      | rel p q h => obtain ⟨k, hk, h⟩ := h; exact step k hk p q h
      | refl p => exact .refl _
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- A link of a closure is one that does not depend on the matchings, or an arc of the matching
below, or one of the matching above. -/
theorem linked_closing_cases {s : D.State} {a : Matching n} {c : Matching m} {p q : Point D}
    (h : Linked D (closing D s a c) p q) :
    (∀ a' c', Linked D (closing D s a' c') p q) ∨
      (∃ i, p = Sum.inl (Sum.inr (Sum.inl i)) ∧ q = Sum.inl (Sum.inr (Sum.inl (a.partner i))) ∧
        ∀ s' c', Linked D (closing D s' a c') p q) ∨
      ∃ j, p = Sum.inl (Sum.inr (Sum.inr j)) ∧ q = Sum.inl (Sum.inr (Sum.inr (c.partner j))) ∧
        ∀ s' a', Linked D (closing D s' a' c) p q := by
  rcases p with p | p <;> rcases q with q | q <;> try exact h.elim
  rcases h with h | h
  · exact .inl fun _ _ => .inl h
  rcases p with x | i | j
  · exact .inl fun _ _ => .inr h
  · exact .inr (.inl ⟨i, rfl, congrArg Sum.inl h, fun _ _ => .inr h⟩)
  · exact .inr (.inr ⟨j, rfl, congrArg Sum.inl h, fun _ _ => .inr h⟩)

/-- Linked points of the first closure are in one component. -/
theorem eqvGen_of_linked_first {f g : D.Dart → D.Dart} {E : Piece D f g → Piece D f g → Prop}
    {p q : Point D} (h : Linked D f p q) :
    Relation.EqvGen E (Quotient.mk _ p) (Quotient.mk _ q) := by
  rw [Quotient.sound (s := pieceSetoid D f g) (Relation.EqvGen.rel p q (Or.inl h))]
  exact .refl _

/-- Linked points of the second closure are in one component. -/
theorem eqvGen_of_linked_second {f g : D.Dart → D.Dart} {E : Piece D f g → Piece D f g → Prop}
    {p q : Point D} (h : Linked D g p q) :
    Relation.EqvGen E (Quotient.mk _ p) (Quotient.mk _ q) := by
  rw [Quotient.sound (s := pieceSetoid D f g) (Relation.EqvGen.rel p q (Or.inr h))]
  exact .refl _

/-- A link of a closure is one of two others that together have its resolutions. -/
theorem linked_closing_of_states {s s' s'' : D.State} (hs : ∀ k, s k = s' k ∨ s k = s'' k)
    {a : Matching n} {c : Matching m} {p q : Point D} (h : Linked D (closing D s a c) p q) :
    Linked D (closing D s' a c) p q ∨ Linked D (closing D s'' a c) p q := by
  rcases p with p | p <;> rcases q with q | q <;> try exact h.elim
  rcases h with h | h
  · exact .inl (.inl h)
  rcases p with x | i | j
  · refine (hs x.1).imp (fun e => .inr ?_) fun e => .inr ?_ <;>
      simpa [closing, PD.smooth, e] using h
  · exact .inl (.inr h)
  · exact .inl (.inr h)

/-- A saddle count next to a cylinder. -/
theorem gluedSaddles_elim_zero {X Γ₁ Γ₂ K : Type*} [Fintype X] [Fintype Γ₁] [Fintype Γ₂]
    [DecidableEq K] (φ₁ : X ⊕ Γ₁ → K) (φ₂ : Γ₂ → K) (s₁ : Γ₁ → ℕ) (s₂ : Γ₂ → ℕ) :
    gluedSaddles φ₁ φ₂ (Sum.elim (0 : X → ℕ) s₁) s₂ =
      gluedSaddles (φ₁ ∘ Sum.inr) φ₂ s₁ s₂ := by
  funext γ
  simp only [gluedSaddles, Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply,
    ite_self, Finset.sum_const_zero, zero_add, Sum.elim_inr, Function.comp_apply]

/-- A saddle count next to a cylinder on the other side. -/
theorem gluedSaddles_elim_zero' {X Γ₁ Γ₂ K : Type*} [Fintype X] [Fintype Γ₁] [Fintype Γ₂]
    [DecidableEq K] (φ₁ : Γ₁ ⊕ X → K) (φ₂ : Γ₂ → K) (s₁ : Γ₁ → ℕ) (s₂ : Γ₂ → ℕ) :
    gluedSaddles φ₁ φ₂ (Sum.elim s₁ (0 : X → ℕ)) s₂ =
      gluedSaddles (φ₁ ∘ Sum.inl) φ₂ s₁ s₂ := by
  funext γ
  simp only [gluedSaddles, Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inr, Pi.zero_apply,
    ite_self, Finset.sum_const_zero, add_zero, Sum.elim_inl, Function.comp_apply]

/-- The saddles at the top line, counted in coarser components. -/
theorem sum_topSaddles (s : D.State) (a : Matching n) (c : Matching m) (g : D.Dart → D.Dart)
    {K : Type*} [DecidableEq K] (φ : Piece D (closing D s a c) g → K) (γ : K) :
    ∑ k with φ k = γ, topSaddles D (closing D s a c) g k =
      (univ.filter fun j : Fin (2 * m) =>
        φ (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr j)))) = γ).card / 2 :=
  sum_card_filter_div_two c (F := fun j => Quotient.mk (pieceSetoid D (closing D s a c) g)
    (Sum.inl (Sum.inr (Sum.inr j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
    (.rel _ _ (.inl (.inr (by rfl)))))) φ γ

/-- The saddles at the bottom line, counted in coarser components. -/
theorem sum_bottomSaddles (s : D.State) (a : Matching n) (c : Matching m) (g : D.Dart → D.Dart)
    {K : Type*} [DecidableEq K] (φ : Piece D (closing D s a c) g → K) (γ : K) :
    ∑ k with φ k = γ, bottomSaddles D (closing D s a c) g k =
      (univ.filter fun i : Fin (2 * n) =>
        φ (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl i)))) = γ).card / 2 :=
  sum_card_filter_div_two a (F := fun i => Quotient.mk (pieceSetoid D (closing D s a c) g)
    (Sum.inl (Sum.inr (Sum.inl i)))) (fun i => Quotient.sound (Relation.EqvGen.symm _ _
    (.rel _ _ (.inl (.inr (by rfl)))))) φ γ

/-- Taking the top twice over a vertical code gives the top. -/
theorem toTop_toTop (p : Point (vertical m)) : toTop D (toTop (vertical m) p) = toTop D p := by
  rcases p with (x | i | j) | l
  · exact x.1.elim0
  · rfl
  · rfl
  · exact l.elim0

/-- The bottom below the top of a vertical code is the bottom. -/
theorem toBottom_toTop (p : Point (vertical n)) :
    toBottom D (toTop (vertical n) p) = toBottom D p := by
  rcases p with (x | i | j) | l
  · exact x.1.elim0
  · rfl
  · rfl
  · exact l.elim0

/-- A component of a surface over the vertical flat tangle, on the top line of `D`. -/
def verticalTopSpan (fs : List (D.Dart → D.Dart)) (s : D.State) (a : Matching n)
    (x y z : Matching m) (hx : closing D s a x ∈ fs) (hy : closing D s a y ∈ fs)
    (hz : closing D s a z ∈ fs) :
    Piece (vertical m) (closing (vertical m) (verticalState m) x y)
      (closing (vertical m) (verticalState m) x z) → Quotient (spanSetoid D fs) :=
  Quotient.map (toTop D) fun p q h => by
    induction h with
    | rel p q h =>
      rcases h with h | h
      · exact spanSetoid_of_piece hx hy (toTop_piece D s a x y (.rel _ _ h))
      · exact spanSetoid_of_piece hx hz (toTop_piece D s a x z (.rel _ _ h))
    | refl p => exact Relation.EqvGen.refl _
    | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans p q r _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A component of a surface over the vertical flat tangle, on the bottom line of `D`. -/
def verticalBottomSpan (fs : List (D.Dart → D.Dart)) (s : D.State) (x y z : Matching n)
    (c : Matching m) (hx : closing D s x c ∈ fs) (hy : closing D s y c ∈ fs)
    (hz : closing D s z c ∈ fs) :
    Piece (vertical n) (closing (vertical n) (verticalState n) x y)
      (closing (vertical n) (verticalState n) x z) → Quotient (spanSetoid D fs) :=
  Quotient.map (toBottom D) fun p q h => by
    induction h with
    | rel p q h =>
      rcases h with h | h
      · exact spanSetoid_of_piece hy hx (toBottom_piece D s x y c (.rel _ _ h))
      · exact spanSetoid_of_piece hz hx (toBottom_piece D s x z c (.rel _ _ h))
    | refl p => exact Relation.EqvGen.refl _
    | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans p q r _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Circles over the top line, in a larger surface. -/
def topCircleSpan (fs : List (D.Dart → D.Dart)) (s : D.State) (a : Matching n)
    (x y : Matching m) (hx : closing D s a x ∈ fs) (hy : closing D s a y ∈ fs) :
    Circle (vertical m) (verticalState m) x y → Quotient (spanSetoid D fs) :=
  Quotient.map (toTop D) fun _ _ h => spanSetoid_of_piece hx hy (toTop_piece D s a x y h)

/-- Circles over the bottom line, in a larger surface. -/
def bottomCircleSpan (fs : List (D.Dart → D.Dart)) (s : D.State) (x y : Matching n)
    (c : Matching m) (hx : closing D s x c ∈ fs) (hy : closing D s y c ∈ fs) :
    Circle (vertical n) (verticalState n) x y → Quotient (spanSetoid D fs) :=
  Quotient.map (toBottom D) fun _ _ h => spanSetoid_of_piece hy hx (toBottom_piece D s x y c h)

/-- Circles of a closure, in a larger surface. -/
def circleSpan (fs : List (D.Dart → D.Dart)) {f : D.Dart → D.Dart} (hf : f ∈ fs) :
    Quotient (circleSetoid D f) → Quotient (spanSetoid D fs) :=
  Quotient.map id fun p q h =>
    Relation.EqvGen.mono (fun _ _ h => (⟨f, hf, h⟩ : ∃ k ∈ fs, Linked D k _ _)) p q h

/-- Matrices of surfaces given by the same data are equal. -/
theorem surfaceCoeff_congr {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    {ι ι' : A → K} {ο ο' : B → K} {s s' : K → ℕ} {ℓ ℓ'' : A → Bool} {ℓ' : B → Bool} (hι : ι = ι')
    (hο : ο = ο') (hs : s = s') (hℓ : ℓ = ℓ'') :
    surfaceCoeff ι ο (genusOfSaddles ι ο s) ℓ ℓ' =
      surfaceCoeff ι' ο' (genusOfSaddles ι' ο' s') ℓ'' ℓ' := by
  subst hι hο hs hℓ
  rfl

variable (D) (s : D.State)

/-- The left contraction is associative, on matrices. -/
theorem sum_leftSurfaceCoeff_left (a : Matching n) (c d e : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) d e → Bool)
    (ℓ₂ : Circle (vertical m) (verticalState m) c d → Bool) (ℓ₃ : Circle D s a c → Bool)
    (ℓ' : Circle D s a e → Bool) :
    ∑ u, leftSurfaceCoeff D s a c d ℓ₂ ℓ₃ u * leftSurfaceCoeff D s a d e ℓ₁ u ℓ' =
      ∑ u, leftSurfaceCoeff (vertical m) (verticalState m) c d e ℓ₁ ℓ₂ u *
        leftSurfaceCoeff D s a c e u ℓ₃ ℓ' := by
  obtain ⟨S₁⟩ := nonempty_leftPresentation s a c d
  obtain ⟨S₂⟩ := nonempty_leftPresentation s a d e
  obtain ⟨T₁⟩ := nonempty_leftPresentation (D := vertical m) (verticalState m) c d e
  obtain ⟨T₂⟩ := nonempty_leftPresentation s a c e
  let fs := [closing D s a c, closing D s a d, closing D s a e]
  have hc : closing D s a c ∈ fs := by simp [fs]
  have hd : closing D s a d ∈ fs := by simp [fs]
  have he : closing D s a e ∈ fs := by simp [fs]
  simp only [leftSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_cylinder_left S₂
      (Sum.elim (topCircleSpan fs s a d e hd he) (pieceToSpan fs hc hd)) (pieceToSpan fs hd he)
      ?_ (pieceToSpan_surjective fs hd he) (eqvGen_of_steps hd he ?_) ℓ₁ (Sum.elim ℓ₂ ℓ₃) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_right T₂
      (Sum.elim (verticalTopSpan fs s a c d e hc hd he) (circleSpan fs hc)) (pieceToSpan fs hc he)
      ?_ (pieceToSpan_surjective fs hc he) (eqvGen_of_steps hc he ?_) ℓ₃ (Sum.elim ℓ₁ ℓ₂) ℓ').symm)
  rotate_left 2
  · refine Eq.trans (surfaceCoeff_genusOfSaddles_comp (Equiv.sumAssoc _ _ _) _ _ _ _ _).symm ?_
    refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ ?_
    · funext x
      rcases x with (x | x) | x <;> induction x using Quotient.inductionOn
      · exact congrArg (Quotient.mk _) (toTop_toTop _).symm
      · rfl
      · rfl
    · funext γ
      rw [gluedSaddles_elim_zero, gluedSaddles_elim_zero', gluedSaddles, gluedSaddles,
        sum_topSaddles, sum_topSaddles, sum_topSaddles, sum_topSaddles]
      rfl
    · funext x
      rcases x with (x | x) | x <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact eqvGen_of_linked_first hpq
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨j, rfl, rfl, -⟩
      · exact eqvGen_of_linked_first (h a c)
      · exact eqvGen_of_linked_first (h s c)
      · exact .rel _ _ ⟨Sum.inl (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr j)))),
          Sum.inl (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr (d.partner j))))),
          congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))),
          rfl, rfl⟩
    · exact eqvGen_of_linked_second hpq
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact .rel _ _ ⟨Sum.inr (Quotient.mk _ p), Sum.inr (Quotient.mk _ q),
        congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hpq))), rfl, rfl⟩
    · exact eqvGen_of_linked_first hpq
    · exact eqvGen_of_linked_second hpq

/-- The right contraction is associative, on matrices. -/
theorem sum_rightSurfaceCoeff_right (a a' a'' : Matching n) (c : Matching m)
    (ℓ₁ : Circle D s a'' c → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a' a'' → Bool)
    (ℓ₃ : Circle (vertical n) (verticalState n) a a' → Bool) (ℓ' : Circle D s a c → Bool) :
    ∑ u, rightSurfaceCoeff D s a' a'' c ℓ₁ ℓ₂ u * rightSurfaceCoeff D s a a' c u ℓ₃ ℓ' =
      ∑ u, leftSurfaceCoeff (vertical n) (verticalState n) a a' a'' ℓ₂ ℓ₃ u *
        rightSurfaceCoeff D s a a'' c ℓ₁ u ℓ' := by
  obtain ⟨S₁⟩ := nonempty_rightPresentation s a' a'' c
  obtain ⟨S₂⟩ := nonempty_rightPresentation s a a' c
  obtain ⟨T₁⟩ := nonempty_leftPresentation (D := vertical n) (verticalState n) a a' a''
  obtain ⟨T₂⟩ := nonempty_rightPresentation s a a'' c
  let fs := [closing D s a'' c, closing D s a' c, closing D s a c]
  have h₂ : closing D s a'' c ∈ fs := by simp [fs]
  have h₁ : closing D s a' c ∈ fs := by simp [fs]
  have h₀ : closing D s a c ∈ fs := by simp [fs]
  simp only [leftSurfaceCoeff, rightSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_cylinder_right S₂
      (Sum.elim (pieceToSpan fs h₂ h₁) (bottomCircleSpan fs s a a' c h₀ h₁))
      (pieceToSpan fs h₁ h₀) ?_ (pieceToSpan_surjective fs h₁ h₀) (eqvGen_of_steps h₁ h₀ ?_)
      ℓ₃ (Sum.elim ℓ₁ ℓ₂) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_left T₂
      (Sum.elim (circleSpan fs h₂) (verticalBottomSpan fs s a a' a'' c h₀ h₁ h₂))
      (pieceToSpan fs h₂ h₀) ?_ (pieceToSpan_surjective fs h₂ h₀) (eqvGen_of_steps h₂ h₀ ?_)
      ℓ₁ (Sum.elim ℓ₂ ℓ₃) ℓ').symm)
  rotate_left 2
  · refine Eq.trans ?_ (surfaceCoeff_genusOfSaddles_comp (Equiv.sumAssoc _ _ _) _ _ _ _ _)
    refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ ?_
    · funext x
      rcases x with (x | x) | x <;> induction x using Quotient.inductionOn
      · rfl
      · exact congrArg (Quotient.mk _) (toBottom_toTop _).symm
      · rfl
    · funext γ
      rw [gluedSaddles_elim_zero, gluedSaddles_elim_zero', gluedSaddles, gluedSaddles,
        sum_bottomSaddles, sum_bottomSaddles, sum_bottomSaddles, sum_topSaddles]
      rfl
    · funext x
      rcases x with (x | x) | x <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact eqvGen_of_linked_first hpq
    · rcases linked_closing_cases hpq with h | ⟨i, rfl, rfl, -⟩ | ⟨-, -, -, h⟩
      · exact eqvGen_of_linked_first (h a'' c)
      · exact .rel _ _ ⟨Sum.inr (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i)))),
          Sum.inr (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr (a'.partner i))))),
          congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))),
          rfl, rfl⟩
      · exact eqvGen_of_linked_first (h s a'')
    · exact eqvGen_of_linked_second hpq
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact .rel _ _ ⟨Sum.inl (Quotient.mk _ p), Sum.inl (Quotient.mk _ q),
        congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hpq))), rfl, rfl⟩
    · exact eqvGen_of_linked_first hpq
    · exact eqvGen_of_linked_second hpq

/-- The two contractions commute, on matrices. -/
theorem sum_leftSurfaceCoeff_right (a a' : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) (ℓ₂ : Circle D s a' c → Bool)
    (ℓ₃ : Circle (vertical n) (verticalState n) a a' → Bool) (ℓ' : Circle D s a d → Bool) :
    ∑ u, rightSurfaceCoeff D s a a' c ℓ₂ ℓ₃ u * leftSurfaceCoeff D s a c d ℓ₁ u ℓ' =
      ∑ u, leftSurfaceCoeff D s a' c d ℓ₁ ℓ₂ u * rightSurfaceCoeff D s a a' d u ℓ₃ ℓ' := by
  obtain ⟨S₁⟩ := nonempty_rightPresentation s a a' c
  obtain ⟨S₂⟩ := nonempty_leftPresentation s a c d
  obtain ⟨T₁⟩ := nonempty_leftPresentation s a' c d
  obtain ⟨T₂⟩ := nonempty_rightPresentation s a a' d
  let fs := [closing D s a' c, closing D s a c, closing D s a' d, closing D s a d]
  have h₁ : closing D s a' c ∈ fs := by simp [fs]
  have h₂ : closing D s a c ∈ fs := by simp [fs]
  have h₃ : closing D s a' d ∈ fs := by simp [fs]
  have h₄ : closing D s a d ∈ fs := by simp [fs]
  simp only [leftSurfaceCoeff, rightSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_cylinder_left S₂
      (Sum.elim (topCircleSpan fs s a c d h₂ h₄) (pieceToSpan fs h₁ h₂))
      (pieceToSpan fs h₂ h₄) ?_ (pieceToSpan_surjective fs h₂ h₄) (eqvGen_of_steps h₂ h₄ ?_)
      ℓ₁ (Sum.elim ℓ₂ ℓ₃) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_right T₂
      (Sum.elim (pieceToSpan fs h₁ h₃) (bottomCircleSpan fs s a a' d h₄ h₃))
      (pieceToSpan fs h₃ h₄) ?_ (pieceToSpan_surjective fs h₃ h₄) (eqvGen_of_steps h₃ h₄ ?_)
      ℓ₃ (Sum.elim ℓ₁ ℓ₂) ℓ').symm)
  rotate_left 2
  · refine Eq.trans (surfaceCoeff_genusOfSaddles_comp (Equiv.sumAssoc _ _ _) _ _ _ _ _).symm ?_
    refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ ?_
    · funext x
      rcases x with (x | x) | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero, gluedSaddles_elim_zero', gluedSaddles, gluedSaddles,
        sum_bottomSaddles, sum_bottomSaddles, sum_topSaddles, sum_topSaddles, add_comm]
      rfl
    · funext x
      rcases x with (x | x) | x <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Sum.inl (Quotient.mk _ p), Sum.inl (Quotient.mk _ q),
        ?_, rfl, rfl⟩
      exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq)))
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact eqvGen_of_linked_first (h a' d)
      · exact eqvGen_of_linked_second (h s d)
      · refine .rel _ _ ⟨Sum.inl (Quotient.mk _ p), Sum.inl (Quotient.mk _ q),
          ?_, rfl, rfl⟩
        exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h s a'))))
    · exact eqvGen_of_linked_first hpq
    · exact eqvGen_of_linked_second hpq
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Sum.inr (Quotient.mk _ p), Sum.inr (Quotient.mk _ q),
        ?_, rfl, rfl⟩
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq)))
    · exact eqvGen_of_linked_first hpq
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact eqvGen_of_linked_first (h a c)
      · refine .rel _ _ ⟨Sum.inr (Quotient.mk _ p), Sum.inr (Quotient.mk _ q),
          ?_, rfl, rfl⟩
        exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h s c))))
      · exact eqvGen_of_linked_second (h s a)
    · exact eqvGen_of_linked_second hpq

/-- A saddle count with a single saddle, in coarser components. -/
theorem sum_saddle {Γ₁ K : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq K] (φ : Γ₁ → K)
    (x₀ : Γ₁) (γ : K) :
    ∑ x with φ x = γ, (if x₀ = x then 1 else 0) = if φ x₀ = γ then 1 else 0 := by
  simp [Finset.sum_ite_eq]

/-- A saddle commutes with the left contraction, on matrices. -/
theorem sum_saddleSurfaceCoeff_left {k : D.Crossing} (hk : s k = false) (a : Matching n)
    (c d : Matching m) (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool)
    (ℓ₂ : Circle D s a c → Bool) (ℓ' : Circle D (Function.update s k true) a d → Bool) :
    ∑ u, leftSurfaceCoeff D s a c d ℓ₁ ℓ₂ u *
        saddleSurfaceCoeff D s (Function.update s k true) k a d u ℓ' =
      ∑ u, saddleSurfaceCoeff D s (Function.update s k true) k a c ℓ₂ u *
        leftSurfaceCoeff D (Function.update s k true) a c d ℓ₁ u ℓ' := by
  obtain ⟨S₁⟩ := nonempty_leftPresentation s a c d
  obtain ⟨S₂⟩ := nonempty_saddlePresentation s hk a d
  obtain ⟨T₁⟩ := nonempty_saddlePresentation s hk a c
  obtain ⟨T₂⟩ := nonempty_leftPresentation (Function.update s k true) a c d
  let t := Function.update s k true
  let fs := [closing D s a c, closing D s a d, closing D t a c, closing D t a d]
  have h₁ : closing D s a c ∈ fs := by simp [fs]
  have h₂ : closing D s a d ∈ fs := by simp [fs]
  have h₃ : closing D t a c ∈ fs := by simp [fs]
  have h₄ : closing D t a d ∈ fs := by simp [fs]
  simp only [leftSurfaceCoeff, saddleSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_comp S₂ (pieceToSpan fs h₁ h₂) (pieceToSpan fs h₂ h₄)
      ?_ (pieceToSpan_surjective fs h₂ h₄) (eqvGen_of_steps h₂ h₄ ?_) (Sum.elim ℓ₁ ℓ₂) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_left T₂
      (Sum.elim (topCircleSpan fs t a c d h₃ h₄) (pieceToSpan fs h₁ h₃))
      (pieceToSpan fs h₃ h₄) ?_ (pieceToSpan_surjective fs h₃ h₄) (eqvGen_of_steps h₃ h₄ ?_)
      ℓ₁ ℓ₂ ℓ').symm)
  rotate_left 2
  · refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ rfl
    · funext x
      rcases x with x | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero, gluedSaddles, gluedSaddles, sum_topSaddles, sum_topSaddles,
        sum_saddle, sum_saddle, add_comm]
      rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Sum.inr (Quotient.mk _ p), Sum.inr (Quotient.mk _ q),
        ?_, rfl, rfl⟩
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq)))
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · refine .rel _ _ ⟨Sum.inr (Quotient.mk _ p), Sum.inr (Quotient.mk _ q),
          ?_, rfl, rfl⟩
        exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h a c))))
      · refine .rel _ _ ⟨Sum.inr (Quotient.mk _ p), Sum.inr (Quotient.mk _ q),
          ?_, rfl, rfl⟩
        exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h s c))))
      · exact eqvGen_of_linked_second (h t a)
    · exact eqvGen_of_linked_first hpq
    · exact eqvGen_of_linked_second hpq
  · intro x; induction x using Quotient.inductionOn; rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
        ?_, rfl, rfl⟩
      exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq))
    · exact eqvGen_of_linked_first hpq
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact eqvGen_of_linked_second (h a d)
      · exact eqvGen_of_linked_second (h t d)
      · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
          ?_, rfl, rfl⟩
        exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h s a)))
    · exact eqvGen_of_linked_second hpq

/-- A saddle commutes with the right contraction, on matrices. -/
theorem sum_saddleSurfaceCoeff_right {k : D.Crossing} (hk : s k = false) (a a' : Matching n)
    (c : Matching m) (ℓ₁ : Circle D s a' c → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool)
    (ℓ' : Circle D (Function.update s k true) a c → Bool) :
    ∑ u, rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ u *
        saddleSurfaceCoeff D s (Function.update s k true) k a c u ℓ' =
      ∑ u, saddleSurfaceCoeff D s (Function.update s k true) k a' c ℓ₁ u *
        rightSurfaceCoeff D (Function.update s k true) a a' c u ℓ₂ ℓ' := by
  obtain ⟨S₁⟩ := nonempty_rightPresentation s a a' c
  obtain ⟨S₂⟩ := nonempty_saddlePresentation s hk a c
  obtain ⟨T₁⟩ := nonempty_saddlePresentation s hk a' c
  obtain ⟨T₂⟩ := nonempty_rightPresentation (Function.update s k true) a a' c
  let t := Function.update s k true
  let fs := [closing D s a' c, closing D s a c, closing D t a' c, closing D t a c]
  have h₁ : closing D s a' c ∈ fs := by simp [fs]
  have h₂ : closing D s a c ∈ fs := by simp [fs]
  have h₃ : closing D t a' c ∈ fs := by simp [fs]
  have h₄ : closing D t a c ∈ fs := by simp [fs]
  simp only [rightSurfaceCoeff, saddleSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_comp S₂ (pieceToSpan fs h₁ h₂) (pieceToSpan fs h₂ h₄)
      ?_ (pieceToSpan_surjective fs h₂ h₄) (eqvGen_of_steps h₂ h₄ ?_) (Sum.elim ℓ₁ ℓ₂) ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_cylinder_right T₂
      (Sum.elim (pieceToSpan fs h₁ h₃) (bottomCircleSpan fs t a a' c h₄ h₃))
      (pieceToSpan fs h₃ h₄) ?_ (pieceToSpan_surjective fs h₃ h₄) (eqvGen_of_steps h₃ h₄ ?_)
      ℓ₂ ℓ₁ ℓ').symm)
  rotate_left 2
  · refine surfaceCoeff_congr ?_ (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ rfl
    · funext x
      rcases x with x | x <;> induction x using Quotient.inductionOn <;> rfl
    · funext γ
      rw [gluedSaddles_elim_zero', gluedSaddles, gluedSaddles, sum_bottomSaddles,
        sum_bottomSaddles, sum_saddle, sum_saddle, add_comm]
      rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn <;> rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Sum.inl (Quotient.mk _ p), Sum.inl (Quotient.mk _ q),
        ?_, rfl, rfl⟩
      exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq)))
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · refine .rel _ _ ⟨Sum.inl (Quotient.mk _ p), Sum.inl (Quotient.mk _ q),
          ?_, rfl, rfl⟩
        exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h a' c))))
      · exact eqvGen_of_linked_second (h t c)
      · refine .rel _ _ ⟨Sum.inl (Quotient.mk _ p), Sum.inl (Quotient.mk _ q),
          ?_, rfl, rfl⟩
        exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h s a'))))
    · exact eqvGen_of_linked_first hpq
    · exact eqvGen_of_linked_second hpq
  · intro x; induction x using Quotient.inductionOn; rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
        ?_, rfl, rfl⟩
      exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq))
    · exact eqvGen_of_linked_first hpq
    · rcases linked_closing_cases hpq with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact eqvGen_of_linked_second (h a c)
      · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
          ?_, rfl, rfl⟩
        exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl (h s c)))
      · exact eqvGen_of_linked_second (h t a)
    · exact eqvGen_of_linked_second hpq

/-- Two saddles commute, on matrices. -/
theorem sum_saddleSurfaceCoeff_comm {k l : D.Crossing} (hkl : k ≠ l) (hk : s k = false)
    (hl : s l = false) (a : Matching n) (c : Matching m) (ℓ : Circle D s a c → Bool)
    (ℓ' : Circle D (Function.update (Function.update s k true) l true) a c → Bool) :
    ∑ u, saddleSurfaceCoeff D s (Function.update s k true) k a c ℓ u *
        saddleSurfaceCoeff D (Function.update s k true)
          (Function.update (Function.update s k true) l true) l a c u ℓ' =
      ∑ u, saddleSurfaceCoeff D s (Function.update s l true) l a c ℓ u *
        saddleSurfaceCoeff D (Function.update s l true)
          (Function.update (Function.update s k true) l true) k a c u ℓ' := by
  let s₁ := Function.update s k true
  let s₂ := Function.update s l true
  let t := Function.update s₁ l true
  have ht : Function.update s₂ k true = t := Function.update_comm hkl.symm _ _ _
  obtain ⟨S₁⟩ := nonempty_saddlePresentation s hk a c
  obtain ⟨S₂⟩ := nonempty_saddlePresentation s₁
    (show s₁ l = false by simpa [s₁, Function.update_of_ne hkl.symm] using hl) a c
  obtain ⟨T₁⟩ := nonempty_saddlePresentation s hl a c
  obtain ⟨T₂⟩ := ht ▸ nonempty_saddlePresentation s₂
    (show s₂ k = false by simpa [s₂, Function.update_of_ne hkl] using hk) a c
  let fs := [closing D s a c, closing D s₁ a c, closing D s₂ a c, closing D t a c]
  have h₁ : closing D s a c ∈ fs := by simp [fs]
  have h₂ : closing D s₁ a c ∈ fs := by simp [fs]
  have h₃ : closing D s₂ a c ∈ fs := by simp [fs]
  have h₄ : closing D t a c ∈ fs := by simp [fs]
  simp only [saddleSurfaceCoeff]
  refine Eq.trans (S₁.sum_surfaceCoeff_comp S₂ (pieceToSpan fs h₁ h₂) (pieceToSpan fs h₂ h₄)
      ?_ (pieceToSpan_surjective fs h₂ h₄) (eqvGen_of_steps h₂ h₄ ?_) ℓ ℓ')
    (Eq.trans ?_ (T₁.sum_surfaceCoeff_comp T₂ (pieceToSpan fs h₁ h₃) (pieceToSpan fs h₃ h₄)
      ?_ (pieceToSpan_surjective fs h₃ h₄) (eqvGen_of_steps h₃ h₄ ?_) ℓ ℓ').symm)
  rotate_left 2
  · refine surfaceCoeff_congr (funext fun x => Quotient.inductionOn x fun _ => rfl)
      (funext fun x => Quotient.inductionOn x fun _ => rfl) ?_ rfl
    funext γ
    rw [gluedSaddles, gluedSaddles, sum_saddle, sum_saddle, sum_saddle, sum_saddle, add_comm]
    rfl
  · intro x; induction x using Quotient.inductionOn; rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
        ?_, rfl, rfl⟩
      exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq))
    · rcases linked_closing_of_states (s' := s) (s'' := t) (fun j => by
        by_cases hj : j = l
        · exact .inl (by simp [s₁, hj, Function.update_of_ne hkl.symm])
        · exact .inr (by simp [t, Function.update_of_ne hj])) hpq with h | h
      · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
          ?_, rfl, rfl⟩
        exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl h))
      · exact eqvGen_of_linked_second h
    · exact eqvGen_of_linked_first hpq
    · exact eqvGen_of_linked_second hpq
  · intro x; induction x using Quotient.inductionOn; rfl
  · intro h hh p q hpq
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
        ?_, rfl, rfl⟩
      exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl hpq))
    · exact eqvGen_of_linked_first hpq
    · rcases linked_closing_of_states (s' := s) (s'' := t) (fun j => by
        by_cases hj : j = k
        · exact .inl (by simp [s₂, hj, Function.update_of_ne hkl])
        · exact .inr (by simp [t, s₁, s₂, Function.update_apply, hj])) hpq with h | h
      · refine .rel _ _ ⟨Quotient.mk _ p, Quotient.mk _ q,
          ?_, rfl, rfl⟩
        exact Quotient.sound (Relation.EqvGen.rel p q (Or.inl h))
      · exact eqvGen_of_linked_second h
    · exact eqvGen_of_linked_second hpq

end KhovanovArc
