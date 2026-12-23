import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Published.GridHomology.CountedRectangle

/-!
# Counted rectangles of a grid diagram, by columns

A rectangle that leaves a grid state is determined by its two columns. The library describes the
rectangles counted by a grid differential, and the generators to which they lead, once for
rectangles of the torus (`Published.GridHomology.IsCounted`, `Published.GridHomology.across`) and
once for pairs of columns (`Grid.Diagram.RectAllowed`, `Grid.Diagram.rectTarget`). The two
descriptions agree.

## Main results

* `Published.Links.Grid.rectAllowed_iff`: a pair of columns is allowed exactly when it bounds a
  counted rectangle.
* `Published.Links.Grid.rectTarget_eq`: both descriptions lead to the same generator.
-/

namespace Published.Links.Grid

open _root_.Grid _root_.Grid.Diagram

variable {n : ℕ} (G : Diagram n)

/-- An empty rectangle is counted exactly when its columns are allowed for the state that it
leaves. -/
theorem isCounted_iff (Z : Finset (Fin n)) (r : EmptyRectB n) :
    GridHomology.IsCounted G Z r ↔ G.RectAllowed Z r.src r.rect.left r.rect.right := by
  have h : ∀ p, r.rect.chain p = 0 ↔ ¬ (InArc r.rect.left r.rect.right p.1 ∧
      InArc (r.src r.rect.left) (r.src r.rect.right) p.2) := fun p => by
    simp [RectB.chain, r.src_left, r.src_right]
  simp only [GridHomology.IsCounted, RectAllowed, h]
  exact ⟨fun hr => ⟨r.rect.left_ne_right, r.emptyAt, hr⟩, fun hr => hr.2.2⟩

/-- **`Grid.Diagram.RectAllowed` agrees with `Published.GridHomology.IsCounted`.** The columns `a`,
`b` are allowed for the state `x` exactly when a counted rectangle leaves `x` and has its left side
on `a` and its right side on `b`. There is then only one such rectangle. -/
theorem rectAllowed_iff (Z : Finset (Fin n)) (x : State n) (a b : Fin n) :
    G.RectAllowed Z x a b ↔ ∃! r : EmptyRectB n,
      (r.src = x ∧ r.rect.left = a ∧ r.rect.right = b) ∧ GridHomology.IsCounted G Z r := by
  constructor
  · intro h
    refine ⟨EmptyRectB.ofCols x a b h.1 h.2.1, ⟨⟨rfl, rfl, rfl⟩, (isCounted_iff G Z _).2 h⟩, ?_⟩
    rintro r ⟨⟨rfl, rfl, rfl⟩, -⟩
    exact (EmptyRectB.ofCols_eq r).symm
  · rintro ⟨r, ⟨⟨rfl, rfl, rfl⟩, h⟩, -⟩
    exact (isCounted_iff G Z r).1 h

/-- **`Grid.Diagram.rectTarget` agrees with `Published.GridHomology.across`.** A rectangle that
leaves the state of a generator leads to the same generator as its two columns. -/
theorem rectTarget_eq (g : State n × (Fin n → ℕ)) (r : RectB n) (hl : g.1 r.left = r.bottom)
    (hr : g.1 r.right = r.top) : G.rectTarget g r.left r.right = GridHomology.across G r g := by
  refine Prod.ext rfl (congrArg (g.2 + ·) (funext fun i => ?_))
  simp only [rectExponent, RectB.chain, hl, hr]
  split_ifs <;> rfl

/-- Every pair of distinct columns bounds exactly one rectangle that leaves a given state. -/
theorem existsUnique_rect (x : State n) {a b : Fin n} (hab : a ≠ b) :
    ∃! r : RectB n, (r.left = a ∧ r.right = b) ∧ x r.left = r.bottom ∧ x r.right = r.top := by
  refine ⟨⟨a, b, x a, x b, hab, x.injective.ne hab⟩, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨a', b', c, d, _, _⟩ ⟨⟨h1, h2⟩, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- Two equal columns bound no rectangle, and `Grid.Diagram.rectTarget` keeps the generator. -/
theorem rectTarget_self (g : State n × (Fin n → ℕ)) (a : Fin n) : G.rectTarget g a a = g := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact (congrArg (g.1 * ·) (Equiv.swap_self a)).trans (mul_one _)
  · simp [rectTarget, InArc]

end Published.Links.Grid
