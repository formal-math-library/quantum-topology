/-
Extreme degrees of the coloured Jones polynomials of adequate diagrams.
-/
import Canon.Lemmas.LinkPoly.ColoredJonesDegree

/-!
# Degrees of the coloured Jones polynomials of adequate diagrams

The bounds on the exponents of the Kauffman brackets of the cables of a diagram, and the
coefficients at the extreme exponents, are put together: for an `A`-adequate diagram the lowest
power of `q` in the reduced coloured Jones polynomial `J(n)` is `-c₋ / 2 * n ^ 2` up to a term
linear in `n`, for a `B`-adequate diagram the highest power is `c₊ / 2 * n ^ 2` up to such a
term, and for a knot diagram the extreme powers are bounded by explicit quadratic polynomials in
`n`, with equality exactly for adequate diagrams.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- Let `D` be an oriented planar link diagram with `c₊` positive and `c₋` negative crossings and
`v_A`, `v_B` circles in its all-`A` and all-`B` states.  If `D` is `A`-adequate, no reduced
coloured Jones polynomial `J(n)` vanishes and the lowest power of `q` in `J(n)` differs from
`-c₋ / 2 * n ^ 2` by at most a constant times `n`; if `D` is `B`-adequate, no `J(n)` vanishes and
the highest power of `q` differs from `c₊ / 2 * n ^ 2` by at most a constant times `n`.  If `D`
has one component, no `J(n)` vanishes, the extreme powers of `q` are bounded by quadratic
polynomials in `n` given by the crossings and the circles of the two states, with equality for
adequate diagrams, and equality for a single `n ≥ 3` forces the diagram to be adequate. -/
theorem qDegree_coloredJonesRatio_of_isAdequate (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsPlanar) (cp cm vA vB : ℕ)
    (hcp : cp = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
    (hcm : cm = (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (hvA : vA = D.numCircles fun _ : Fin D.numCrossings => false)
    (hvB : vB = D.numCircles fun _ : Fin D.numCrossings => true) :
    (D.IsAAdequate → (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n →
        |minQDegree (coloredJonesRatio D o n) + (cm : ℚ) / 2 * (n : ℚ) ^ 2| ≤ C * n) ∧
    (D.IsBAdequate → (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n →
        |maxQDegree (coloredJonesRatio D o n) - (cp : ℚ) / 2 * (n : ℚ) ^ 2| ≤ C * n) ∧
    (D.numComponentsB = 1 →
      (∀ n : ℕ, 1 ≤ n → coloredJonesRatio D o n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp ≤
          2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2)) ∧
      (D.IsAAdequate → ∀ n : ℕ, 1 ≤ n →
        2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
          -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (minQDegree (coloredJonesRatio D o n) - ((n : ℚ) - 1) / 2) =
          -(cm : ℚ) * (n : ℚ) ^ 2 + ((D.numCrossings : ℚ) - vA) * n + vA - cp →
        D.IsAAdequate) ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) ≤
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
      (D.IsBAdequate → ∀ n : ℕ, 1 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (maxQDegree (coloredJonesRatio D o n) + ((n : ℚ) - 1) / 2) =
          (cp : ℚ) * (n : ℚ) ^ 2 + ((vB : ℚ) - D.numCrossings) * n + cm - vB →
        D.IsBAdequate)) := by
  subst hvA hvB
  have hcast : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by
    intro n hn
    rw [Nat.cast_sub hn]
    rfl
  have hmB : (D.mirror.numCircles fun _ => false) = D.numCircles fun _ => true :=
    D.mirror_numCircles _
  have hmc : D.mirror.numCrossings = D.numCrossings := rfl
  refine qDegree_coloredJonesRatio_of_multiBracket D o cp cm _ _ hcp hcm ?_ ?_ ?_ ?_ ?_ ?_
  · intro n hn k hk
    rw [hcast n hn] at hk ⊢
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      apply hk
      have h1 := coeff_multiBracket_chebyshevS_neg D (n - 1) (-k)
      rw [neg_neg] at h1
      rw [h1]
      refine coeff_multiBracket_chebyshevS_eq_zero_of_top_lt D.mirror (n - 1) (-k) ?_
      rw [hmB, hmc]
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      exact hk (coeff_multiBracket_chebyshevS_eq_zero_of_top_lt D (n - 1) k hlt)
  · intro hA n hn
    rw [hcast n hn]
    exact coeff_multiBracket_chebyshevS_top_ne_zero D hA (n - 1)
  · intro hB n hn
    rw [hcast n hn, coeff_multiBracket_chebyshevS_neg]
    have h1 := coeff_multiBracket_chebyshevS_top_ne_zero D.mirror (D.isAAdequate_mirror.mpr hB)
      (n - 1)
    rw [hmB, hmc] at h1
    exact h1
  · intro h1 n hn
    rw [hcast n hn]
    refine multiBracket_chebyshevS_ne_zero D (n - 1) h1 fun k => ?_
    rw [D.numComponents_cable_const, h1, mul_one]
  · intro _ hA n hn
    rw [hcast n (by omega)]
    exact coeff_multiBracket_chebyshevS_top_eq_zero D hD hA (n - 1) (by omega)
  · intro _ hB n hn
    rw [hcast n (by omega), coeff_multiBracket_chebyshevS_neg]
    have h1 := coeff_multiBracket_chebyshevS_top_eq_zero D.mirror (D.mirror_isPlanar_iff.mpr hD)
      (fun h => hB (D.isAAdequate_mirror.mp h)) (n - 1) (by omega)
    rw [hmB, hmc] at h1
    exact h1

end LinkPoly
