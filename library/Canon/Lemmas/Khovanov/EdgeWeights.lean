/-
The cube of smoothings with rescaled multiplication and comultiplication.
-/
import Canon.Lemmas.Khovanov.Incidence

/-!
# Rescaled structure constants on the cube of smoothings

Let the multiplication `m` of Khovanov's algebra be multiplied by an integer `a` and the
comultiplication `Δ` by an integer `b`.  Along an edge of the cube of smoothings of a planar
diagram the number of circles drops by one at a merge and rises by one at a split, so the entry
of the matrix `KhovanovB.cubeIncidence` of the rescaled constants at `x`, `y` is the entry of the
Khovanov differential times `a` when `y` has fewer circles than `x` and times `b` otherwise.  The
two ways around a square of the cube contain the same number of merges, hence the rescaled
matrix still raises the height by one, keeps the degree and squares to zero.

## Main results

* `KhovanovB.cubeIncidence_scale`: the rescaled matrix in terms of `KhovanovB.incidence`.
* `KhovanovB.scaledCube_mem_bracketPiece`, `KhovanovB.scaledCube_scaledCube`: degrees and square.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- A nonzero entry of the map of the edges at the crossing `c` goes from a state with the
0-smoothing at `c` to the state with `c` changed to the 1-smoothing. -/
theorem state_of_edgeIncidence_ne_zero {m Δ : Bool → Bool → Bool → ℤ} {c : D.Crossing}
    {x y : EnhancedState D} (h : edgeIncidence m Δ D c x y ≠ 0) :
    x.state c = false ∧ y.state = Function.update x.state c true := by
  by_contra hno
  apply h
  unfold edgeIncidence
  rw [if_neg fun h' => hno ⟨h'.1, h'.2.1⟩]

/-- The map of the edges at the crossing `c` for the structure constants `a * m` and `b * Δ` is
the map for `m` and `Δ` times `a` along an edge that starts with two circles through `c` (a
merge) and times `b` along the other edges. -/
theorem edgeIncidence_scale {m Δ : Bool → Bool → Bool → ℤ} {a b : ℤ}
    (hm : ∀ p q r, m p q r = a * mulCoeff p q r) (hΔ : ∀ p q r, Δ p q r = b * comulCoeff p q r)
    (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence m Δ D c x y =
      (if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) then a else b) *
        edgeIncidence mulCoeff comulCoeff D c x y := by
  unfold edgeIncidence
  by_cases h1 : x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
        D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2)
    · rw [if_pos h2, if_pos h2, if_pos h2.1, hm]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2)
      · rw [if_pos h3, if_pos h3, if_neg (not_not.2 h3.1), hΔ]
      · rw [if_neg h3, if_neg h3, mul_zero]
  · rw [if_neg h1, if_neg h1, mul_zero]

/-- For a planar diagram a nonzero entry of the Khovanov differential goes to an enhanced state
with one circle less (a merge) or one circle more (a split). -/
theorem card_circle_of_incidence_ne_zero (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : incidence D x y ≠ 0) :
    Fintype.card (D.Circle y.state) + 1 = Fintype.card (D.Circle x.state) ∨
      Fintype.card (D.Circle y.state) = Fintype.card (D.Circle x.state) + 1 := by
  have h' : ∑ c : D.Crossing, edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y ≠ 0 :=
    h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have h0 : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0 := fun h0 => hc (by rw [h0, mul_zero])
  obtain ⟨hs, hy⟩ := state_of_edgeIncidence_ne_zero h0
  rw [hy]
  rcases PlanarCube.card_circle_update hD x.state c hs with ⟨-, hcard⟩ | ⟨-, hcard⟩
  · exact Or.inl hcard
  · exact Or.inr hcard

/-- For a planar diagram, the matrix of the cube of smoothings for the structure constants
`a * m` and `b * Δ`: its entry at `x`, `y` is the entry of the Khovanov differential times `a`
when `y` has fewer circles than `x` and times `b` otherwise. -/
theorem cubeIncidence_scale (hD : D.IsPlanar) {m Δ : Bool → Bool → Bool → ℤ} {a b : ℤ}
    (hm : ∀ p q r, m p q r = a * mulCoeff p q r) (hΔ : ∀ p q r, Δ p q r = b * comulCoeff p q r)
    (x y : EnhancedState D) :
    cubeIncidence m Δ D x y =
      (if Fintype.card (D.Circle y.state) < Fintype.card (D.Circle x.state) then a else b) *
        incidence D x y := by
  unfold incidence cubeIncidence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [edgeIncidence_scale hm hΔ]
  by_cases h0 : edgeIncidence mulCoeff comulCoeff D c x y = 0
  · rw [h0, mul_zero, mul_zero, mul_zero]
  · obtain ⟨hs, hy⟩ := state_of_edgeIncidence_ne_zero h0
    have hw : (if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) then a else b) =
        if Fintype.card (D.Circle y.state) < Fintype.card (D.Circle x.state) then a else b := by
      rw [hy]
      rcases PlanarCube.card_circle_update hD x.state c hs with ⟨hne, hcard⟩ | ⟨heq, hcard⟩
      · have hne' : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) := hne
        rw [if_pos hne', if_pos (by omega)]
      · have heq' : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) := heq
        rw [if_neg (not_not.2 heq'), if_neg (by omega)]
    rw [hw]
    ring

/-- For a planar diagram, the matrix of the cube of smoothings for the structure constants
`a * m` and `b * Δ` sends the chains of height `i` and degree `j` to chains of height `i + 1`
and degree `j`. -/
theorem scaledCube_mem_bracketPiece (hD : D.IsPlanar) {m Δ : Bool → Bool → Bool → ℤ} {a b : ℤ}
    (hm : ∀ p q r, m p q r = a * mulCoeff p q r) (hΔ : ∀ p q r, Δ p q r = b * comulCoeff p q r)
    {f : EnhancedState D → ℤ} {i j : ℤ} (hf : f ∈ bracketPiece ℤ D i j) :
    Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D => cubeIncidence m Δ D x y) f ∈
      bracketPiece ℤ D (i + 1) j := by
  intro y hy
  have hy' : ∑ x, f x * cubeIncidence m Δ D x y ≠ 0 := hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy'
  have hfx : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hinc : incidence D x y ≠ 0 := fun h0 => hx (by
    rw [cubeIncidence_scale hD hm hΔ, h0, mul_zero, mul_zero])
  obtain ⟨h1, h2⟩ := incidence_ne_zero hD hinc
  obtain ⟨h3, h4⟩ := hf x hfx
  exact ⟨by rw [h1, h3], by rw [h2, h4]⟩

/-- For a planar diagram, the matrix of the cube of smoothings for the structure constants
`a * m` and `b * Δ` squares to zero: the two ways around a square of the cube contain the same
number of merges, so the square is a multiple of the square of the Khovanov differential. -/
theorem scaledCube_scaledCube (hD : D.IsPlanar) {m Δ : Bool → Bool → Bool → ℤ} {a b : ℤ}
    (hm : ∀ p q r, m p q r = a * mulCoeff p q r) (hΔ : ∀ p q r, Δ p q r = b * comulCoeff p q r)
    (f : EnhancedState D → ℤ) :
    Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D => cubeIncidence m Δ D x y)
      (Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D => cubeIncidence m Δ D x y) f) =
        0 := by
  funext z
  change ∑ y, (∑ x, f x * cubeIncidence m Δ D x y) * cubeIncidence m Δ D y z = 0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have key : ∀ y, cubeIncidence m Δ D x y * cubeIncidence m Δ D y z =
      (if Fintype.card (D.Circle z.state) + 2 = Fintype.card (D.Circle x.state) then a * a
        else if Fintype.card (D.Circle z.state) = Fintype.card (D.Circle x.state) then a * b
        else b * b) * (incidence D x y * incidence D y z) := by
    intro y
    rw [cubeIncidence_scale hD hm hΔ, cubeIncidence_scale hD hm hΔ]
    by_cases h1 : incidence D x y = 0
    · rw [h1, mul_zero, zero_mul, zero_mul, mul_zero]
    by_cases h2 : incidence D y z = 0
    · rw [h2, mul_zero, mul_zero, mul_zero, mul_zero]
    rcases card_circle_of_incidence_ne_zero hD h1 with e1 | e1 <;>
      rcases card_circle_of_incidence_ne_zero hD h2 with e2 | e2
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      ring
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      ring
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
  simp only [mul_assoc, key, ← Finset.mul_sum, incidence_comp_self hD x z, mul_zero]

end KhovanovB
