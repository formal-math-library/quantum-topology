import Canon.Lemmas.Complexity.CoordinateBound
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# The word of a value of the Jones polynomial has linear length

Let `K` be a commutative ring with a basis `b` over `ℚ` indexed by `Fin n`, for instance a number
field, and `s` a unit of `K`.  The value at `t ^ (1 / 2) = s` of the Jones polynomial of an
oriented diagram with `N` crossings and `ℓ` components without crossings is a sum of `2 ^ N`
products of at most `7 * N + ℓ` factors taken from `-1`, `s`, `s⁻¹` and `-s - s⁻¹`.  Its
coordinates in the basis `b` are therefore fractions whose numerators and denominators are
bounded by a constant to the power `N + ℓ`, and the word `Complexity.coordinateCode b` of the
value, which writes them in binary, has length at most linear in `N + ℓ`.  A machine that asks an
oracle for such a value thus receives an answer of polynomial length.

## Main results

* `LinkPoly.coordBounded_jonesAt`: the bound on the coordinates of the state sum.
* `LinkPoly.exists_polynomial_length_coordinateCode_eval₂_jones_le`: the length of the word of
  the value of the Jones polynomial at a unit is bounded by a polynomial, of degree one, in the
  number of crossings plus the number of components without crossings.
-/

namespace LinkPoly

open Diagram Complexity

variable {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]

/-- A state of a diagram with `N` crossings and `ℓ` components without crossings has at most
`2 * N + ℓ` circles. -/
theorem numCircles_le_two_mul_numCrossings_add_loops (D : PD) (σ : D.State) :
    D.numCircles σ ≤ 2 * D.numCrossings + D.loops := by
  have h := numCycles_le_card (D.smoothPerm σ * D.edgePerm)
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at h
  unfold PD.numCircles
  omega

/-- The coordinates of the Jones state sum at a unit `s`: if the products of two basis vectors
and the elements `1`, `-1`, `s`, `s⁻¹` and `-s - s⁻¹` have coordinates with denominator `M` and
numerators at most `G`, respectively `A`, then the state sum of a diagram with `N` crossings and
`ℓ` components without crossings, a sum of `2 ^ N` products of `L = 7 * N + ℓ` such elements,
has coordinates with denominator `M ^ (2 * L + 1)` and numerators at most
`2 ^ N * ((n ^ 2 * A * G) ^ L * A)`. -/
theorem coordBounded_jonesAt {b : Module.Basis (Fin n) ℚ K} {M A G : ℕ} (s : Kˣ)
    (hG : ∀ j l, CoordBounded b M 1 G (b j * b l)) (h1 : CoordBounded b M 1 A 1)
    (hneg : CoordBounded b M 1 A (-1)) (hs : CoordBounded b M 1 A (s : K))
    (hs' : CoordBounded b M 1 A ((s⁻¹ : Kˣ) : K))
    (hd : CoordBounded b M 1 A (-(s : K) - ((s⁻¹ : Kˣ) : K))) (D : PD) (o : D.Orientation) :
    CoordBounded b M (2 * (7 * D.numCrossings + D.loops) + 1)
      (2 ^ D.numCrossings * ((n * n * (A * G)) ^ (7 * D.numCrossings + D.loops) * A))
      (jonesAt s D o) := by
  have hcard : (Finset.univ : Finset D.State).card = 2 ^ D.numCrossings := by simp
  rw [jonesAt, Finset.mul_sum, ← hcard]
  refine CoordBounded.sum fun σ _ => ?_
  have hp : (Finset.univ.filter fun c => D.sign o c = 1).card ≤ D.numCrossings :=
    (Finset.card_le_univ _).trans (by simp)
  have hm : (Finset.univ.filter fun c => D.sign o c = -1).card ≤ D.numCrossings :=
    (Finset.card_le_univ _).trans (by simp)
  have hβ : (Finset.univ.filter fun c => σ c = true).card ≤ D.numCrossings :=
    (Finset.card_le_univ _).trans (by simp)
  have hc := numCircles_le_two_mul_numCrossings_add_loops D σ
  generalize (Finset.univ.filter fun c => D.sign o c = 1).card = p at hp ⊢
  generalize (Finset.univ.filter fun c => D.sign o c = -1).card = m at hm ⊢
  generalize (Finset.univ.filter fun c => σ c = true).card = β at hβ ⊢
  generalize D.numCircles σ = c at hc ⊢
  have hw := CoordBounded.list_prod hG h1
    (List.replicate D.numCrossings (-1) ++ List.replicate p (s : K) ++
      List.replicate (2 * m) ((s⁻¹ : Kˣ) : K) ++ List.replicate β (s : K) ++
      List.replicate (c - 1) (-(s : K) - ((s⁻¹ : Kˣ) : K)) ++
      List.replicate (7 * D.numCrossings + D.loops - (D.numCrossings + p + 2 * m + β + (c - 1))) 1)
    (by
      intro f hf
      simp only [List.mem_append, List.mem_replicate] at hf
      rcases hf with (((((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩)
      exacts [hneg, hs, hs', hs, hd, h1])
  have hlen : (List.replicate D.numCrossings (-1 : K) ++ List.replicate p (s : K) ++
      List.replicate (2 * m) ((s⁻¹ : Kˣ) : K) ++ List.replicate β (s : K) ++
      List.replicate (c - 1) (-(s : K) - ((s⁻¹ : Kˣ) : K)) ++
      List.replicate (7 * D.numCrossings + D.loops - (D.numCrossings + p + 2 * m + β + (c - 1)))
        1).length = 7 * D.numCrossings + D.loops := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [hlen] at hw
  simpa only [List.prod_append, List.prod_replicate, one_pow, mul_one, mul_assoc] using hw

/-- The word that writes the value of the Jones state sum at a unit `s` in a basis `b` has
length at most a polynomial, of degree one, in the number of crossings plus the number of
components without crossings of the diagram. -/
theorem exists_polynomial_length_coordinateCode_jonesAt_le (b : Module.Basis (Fin n) ℚ K)
    (s : Kˣ) : ∃ q : Polynomial ℕ, ∀ (D : PD) (o : D.Orientation),
      (coordinateCode b (jonesAt s D o)).length ≤ q.eval (D.numCrossings + D.loops) := by
  classical
  obtain ⟨M, A, hM, hF⟩ := exists_coordBounded b
    ((Finset.univ.image fun p : Fin n × Fin n => b p.1 * b p.2) ∪
      {1, -1, (s : K), ((s⁻¹ : Kˣ) : K), -(s : K) - ((s⁻¹ : Kˣ) : K)})
  have hG : ∀ j l, CoordBounded b M 1 A (b j * b l) := fun j l =>
    hF _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))
  have hF' : ∀ x ∈ ({1, -1, (s : K), ((s⁻¹ : Kˣ) : K), -(s : K) - ((s⁻¹ : Kˣ) : K)} : Finset K),
      CoordBounded b M 1 A x := fun x hx => hF x (Finset.mem_union_right _ hx)
  refine ⟨Polynomial.C (2 * n * (1 + 7 * (n * n * (A * A)) + 14 * M)) * Polynomial.X +
    Polynomial.C (2 * n * (A + M + 4)), fun D o => ?_⟩
  have h := coordBounded_jonesAt s hG (hF' 1 (by simp)) (hF' (-1) (by simp)) (hF' s (by simp))
    (hF' _ (by simp)) (hF' _ (by simp)) D o
  generalize D.numCrossings = N at h ⊢
  generalize D.loops = ℓ at h ⊢
  generalize n * n * (A * A) = C at h ⊢
  have hC : C ^ (7 * N + ℓ) ≤ 2 ^ (C * (7 * N + ℓ)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hA : 2 ^ N * (C ^ (7 * N + ℓ) * A) <
      2 ^ (N + C * (7 * N + ℓ) + A + M * (2 * (7 * N + ℓ) + 1) + 1) := by
    calc 2 ^ N * (C ^ (7 * N + ℓ) * A) ≤ 2 ^ N * (2 ^ (C * (7 * N + ℓ)) * 2 ^ A) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hC Nat.lt_two_pow_self.le)
      _ = 2 ^ (N + C * (7 * N + ℓ) + A) := by rw [pow_add, pow_add, mul_assoc]
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hk : M ^ (2 * (7 * N + ℓ) + 1) <
      2 ^ (N + C * (7 * N + ℓ) + A + M * (2 * (7 * N + ℓ) + 1) + 1) := by
    calc M ^ (2 * (7 * N + ℓ) + 1) ≤ 2 ^ (M * (2 * (7 * N + ℓ) + 1)) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine (h.length_coordinateCode_le hM hA hk).trans ?_
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C, mul_assoc (2 * n), ← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have e : N + C * (7 * N + ℓ) + A + M * (2 * (7 * N + ℓ) + 1) + 1 + 3 +
      (ℓ + 6 * (C * ℓ) + 12 * (M * ℓ)) = (1 + 7 * C + 14 * M) * (N + ℓ) + (A + M + 4) := by
    ring
  omega

/-- The word that writes, in a basis `b` of `K` over `ℚ`, the value of the Jones polynomial of an
oriented diagram at `t ^ (1 / 2) = s`, a unit of `K`, has length at most a polynomial, of degree
one, in the number of crossings plus the number of components without crossings. -/
theorem exists_polynomial_length_coordinateCode_eval₂_jones_le (b : Module.Basis (Fin n) ℚ K)
    (s : Kˣ) : ∃ q : Polynomial ℕ, ∀ (D : PD) (o : D.Orientation),
      (coordinateCode b (LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o))).length ≤
        q.eval (D.numCrossings + D.loops) := by
  simpa only [eval₂_jones_eq_jonesAt] using exists_polynomial_length_coordinateCode_jonesAt_le b s

end LinkPoly
