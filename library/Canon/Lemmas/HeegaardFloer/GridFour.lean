/-
The grid with four rows and four columns on the torus, as a pointed Heegaard diagram.
-/
import Canon.Lemmas.HeegaardFloer.SmallDiagrams

/-!
# The grid diagram with four rows and four columns

The grid on the torus with four circles in each family and one basepoint in each row and in
each column, as a `PointedHeegaardDiagram` of genus one with four basepoints, in the index
convention of `torusGrid`.  It is large enough to hold a block of four squares around a crossing
and an L-shaped union of three squares, which the tests of the empty embedded polygons need.

The turn relation of the Euler count is decided here from the ends of the darts
(`decidableRelTurn`), which keeps the verification of the sixteen regions fast.
-/

namespace PointedHeegaardDiagram.Examples

open Relation

/-- The turn of two darts, read off their ends without a search through the points. -/
theorem turnRaw_iff {P A B : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (pos : P → Bool) (d d' : (A ⊕ B) × Bool) :
    turnRaw aE bE pos d d' ↔ d.1.isLeft ≠ d'.1.isLeft ∧ ∃ e ∈ dartEnds aE bE d,
      ∃ e' ∈ dartEnds aE bE d', e.2 = e'.1 ∧ d'.2 = (pos e.2 == (d.1.isLeft == d.2)) := by
  constructor
  · rintro ⟨h, p, q, q', h₁, h₂, h₃⟩
    exact ⟨h, (q, p), h₁, (p, q'), h₂, rfl, h₃⟩
  · rintro ⟨h, ⟨q, p⟩, h₁, ⟨p', q'⟩, h₂, h₃, h₄⟩
    obtain rfl : p = p' := h₃
    exact ⟨h, p, q, q', h₁, h₂, h₄⟩

/-- The turn relation on the darts of a region is decided from the ends of the darts. -/
@[instance_reducible] def decidableRelTurn {P A B R : Type} [DecidableEq P] (aE : A → Option (P × P))
    (bE : B → Option (P × P)) (pos : P → Bool) (aL aR : A → R) (bL bR : B → R) (X : R) :
    DecidableRel (turn aE bE pos aL aR bL bR X) :=
  fun d d' => decidable_of_iff _ (turnRaw_iff aE bE pos d.1 d'.1).symm

/-- The carrier's Euler count from a count of the boundary cycles, for any way of deciding the
turn relation. -/
theorem euler_intro_of_decidableRel {P A B R : Type} [Fintype P] [DecidableEq P] [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] {g : ℕ}
    {aE : A → Option (P × P)} {bE : B → Option (P × P)} {pos : P → Bool}
    {aL aR : A → R} {bL bR : B → R} [∀ X, DecidableRel (turn aE bE pos aL aR bL bR X)] (n : ℕ)
    (hc : ∀ X (d : Dart aL aR bL bR X), reach (symmClosure (turn aE bE pos aL aR bL bR X)) d
      (n + 1) ⊆ reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)
    (h : (2 - 2 * (g : ℤ)) = (∑ X : R, (2 - ((Finset.univ.image (fun d =>
      reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)).card : ℤ))) -
      ((Fintype.card {a // (aE a).isSome} : ℤ) + Fintype.card {b // (bE b).isSome}) +
      Fintype.card P) :
    (2 - 2 * (g : ℤ)) = (∑ X : R, (2 - (Nat.card (Quot (turn aE bE pos aL aR bL bR X)) : ℤ))) -
      ((Nat.card {a // (aE a).isSome} : ℤ) + Nat.card {b // (bE b).isSome}) + Nat.card P := by
  have e : ∀ X, Nat.card (Quot (turn aE bE pos aL aR bL bR X)) =
      (Finset.univ.image (fun d => reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)).card :=
    fun X => natCard_quot _ n (hc X)
  simp only [e, Nat.card_eq_fintype_card]
  exact h

/-- The next arc of an α circle of the grid with four rows and four columns. -/
theorem gridFour_alphaStep (x y : Fin 4 × Fin 4) :
    (∃ p q r : Fin 4 × Fin 4, (some ((x.1, x.2), (x.1, x.2 + 1)) : Option _) = some (p, q) ∧
      (some ((y.1, y.2), (y.1, y.2 + 1)) : Option _) = some (q, r)) ↔ y = (x.1, x.2 + 1) := by
  constructor
  · rintro ⟨p, q, r, h₁, h₂⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    obtain ⟨-, rfl⟩ := h₁
    exact h₂.1
  · rintro rfl
    exact ⟨_, _, _, rfl, rfl⟩

/-- The next arc of a β circle of the grid with four rows and four columns. -/
theorem gridFour_betaStep (x y : Fin 4 × Fin 4) :
    (∃ p q r : Fin 4 × Fin 4, (some ((x.2, x.1), (x.2 + 1, x.1)) : Option _) = some (p, q) ∧
      (some ((y.2, y.1), (y.2 + 1, y.1)) : Option _) = some (q, r)) ↔ y = (x.1, x.2 + 1) := by
  constructor
  · rintro ⟨p, q, r, h₁, h₂⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    obtain ⟨-, rfl⟩ := h₁
    have h₃ := Prod.mk.inj h₂.1
    exact Prod.ext h₃.2 h₃.1
  · rintro rfl
    exact ⟨_, _, _, rfl, rfl⟩

/-- The region across an α arc of the grid. -/
theorem gridFour_alphaSide (x y : Fin 4 × Fin 4) :
    (∃ a : Fin 4 × Fin 4, (a.1, a.2) = x ∧ (a.1 - 1, a.2) = y) ↔ y = (x.1 - 1, x.2) := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

/-- The region across a β arc of the grid. -/
theorem gridFour_betaSide (x y : Fin 4 × Fin 4) :
    (∃ b : Fin 4 × Fin 4, (b.2, b.1 - 1) = x ∧ (b.2, b.1) = y) ↔ y = (x.1, x.2 + 1) := by
  constructor
  · rintro ⟨b, rfl, rfl⟩
    simp
  · rintro rfl
    exact ⟨(x.2 + 1, x.1), by simp, rfl⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
/-- The grid with four rows and four columns, as a pointed Heegaard diagram of genus one with
four basepoints: on the torus there are four horizontal α circles `α_i` and four vertical β
circles `β_j`.  The crossing `c_{ij}` is the point of `α_i` on `β_j`, and all sixteen crossings
are positive.  The region `R_{ij}` is the square between `α_i`, `α_{i+1}` and `β_j`, `β_{j+1}`,
the indices read modulo four, so its corners are `c_{ij}`, `c_{i,j+1}`, `c_{i+1,j}`,
`c_{i+1,j+1}`.  The α arc `(i, j)` runs from `c_{ij}` to `c_{i,j+1}`, with `R_{ij}` on its left;
the β arc `(j, i)` runs from `c_{ij}` to `c_{i+1,j}`, with `R_{ij}` on its right.  The basepoints
lie in `R_{01}`, `R_{10}`, `R_{23}` and `R_{32}`. -/
@[reducible] def torusGridFour : PointedHeegaardDiagram where
  g := 1
  k := 4
  one_le_k := by decide
  Point := Fin 4 × Fin 4
  alphaOf := fun p => p.1
  betaOf := fun p => p.2
  AlphaArc := Fin 4 × Fin 4
  BetaArc := Fin 4 × Fin 4
  alphaCircle := fun a => a.1
  betaCircle := fun b => b.1
  alphaEnds := fun a => some ((a.1, a.2), (a.1, a.2 + 1))
  betaEnds := fun b => some ((b.2, b.1), (b.2 + 1, b.1))
  Region := Fin 4 × Fin 4
  alphaLeft := fun a => (a.1, a.2)
  alphaRight := fun a => (a.1 - 1, a.2)
  betaLeft := fun b => (b.2, b.1 - 1)
  betaRight := fun b => (b.2, b.1)
  positive := fun _ => true
  corner := fun
    | p, true, true => (p.1, p.2 - 1)
    | p, true, false => (p.1, p.2)
    | p, false, true => (p.1 - 1, p.2 - 1)
    | p, false, false => (p.1 - 1, p.2)
  alphaEnds_circle := by decide +kernel
  betaEnds_circle := by decide +kernel
  alpha_tail := forall_existsUnique _ (by decide +kernel)
  alpha_head := forall_existsUnique _ (by decide +kernel)
  beta_tail := forall_existsUnique _ (by decide +kernel)
  beta_head := forall_existsUnique _ (by decide +kernel)
  alphaCircle_surjective := by decide +kernel
  betaCircle_surjective := by decide +kernel
  alpha_pointFree := by decide +kernel
  beta_pointFree := by decide +kernel
  alpha_oneCycle := @forall_reflTransGen _ _ _ _
    (fun x y => decidable_of_iff _ (gridFour_alphaStep x y).symm) _ 4 (by decide +kernel)
  beta_oneCycle := @forall_reflTransGen _ _ _ _
    (fun x y => decidable_of_iff _ (gridFour_betaStep x y).symm) _ 4 (by decide +kernel)
  alpha_corner := by decide +kernel
  beta_corner := by decide +kernel
  connected := @forall_eqvGen _ _ _ _
    (fun x y => @instDecidableOr _ _ (decidable_of_iff _ (gridFour_alphaSide x y).symm)
      (decidable_of_iff _ (gridFour_betaSide x y).symm)) 4 (by decide +kernel)
  euler_eq := @euler_intro_of_decidableRel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun X => decidableRelTurn _ _ _ _ _ _ _ X) 2 (by decide +kernel) (by decide +kernel)
  basepoint := fun i => (i, 1 - i)
  existsUnique_alpha := @forall_existsUnique_eqvGen _ _ _ _
    (fun x y => decidable_of_iff _ (gridFour_betaSide x y).symm) _ _ 4
    (by decide +kernel) (by decide +kernel)
  existsUnique_beta := @forall_existsUnique_eqvGen _ _ _ _
    (fun x y => decidable_of_iff _ (gridFour_alphaSide x y).symm) _ _ 4
    (by decide +kernel) (by decide +kernel)

/-- Every region of the grid with four rows and four columns has one boundary cycle. -/
theorem natCard_quot_turn_gridFour (X : Fin 4 × Fin 4) :
    Nat.card (Quot (turn torusGridFour.alphaEnds torusGridFour.betaEnds torusGridFour.positive
      torusGridFour.alphaLeft torusGridFour.alphaRight torusGridFour.betaLeft
      torusGridFour.betaRight X)) = 1 := by
  rw [@natCard_quot _ _ _ _ (decidableRelTurn _ _ _ _ _ _ _ X) 2 (by revert X; decide +kernel)]
  revert X
  decide +kernel

end PointedHeegaardDiagram.Examples
