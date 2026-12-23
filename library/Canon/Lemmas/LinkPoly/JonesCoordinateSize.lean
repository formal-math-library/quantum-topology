import Canon.Diagram.RecordCode
import Canon.Lemmas.LinkPoly.JonesCoordinateLength

/-!
# The coordinates of a value of the Jones polynomial have polynomial size

Let `K` be a commutative ring with a basis `b` over `ℚ` indexed by `Fin n`, for instance a number
field, and `s` a unit of `K`.  The coordinates in `b` of the value at `t ^ (1 / 2) = s` of the
Jones polynomial of an oriented diagram are fractions whose numerators and denominators, in
lowest terms, are below `2 ^ p (ℓ)` for a polynomial `p`, of degree one, in the length `ℓ` of
the record word of the diagram: the word has at least one symbol for each crossing and for each
component without crossings, and the bound of
`Canon/Lemmas/LinkPoly/JonesCoordinateLength.lean` is exponential in their number.

* `Diagram.PD.numCrossings_add_loops_le_length_recordCode`: the record word is at least as long
  as the number of crossings plus the number of components without crossings.
* `LinkPoly.exists_polynomial_coordinates_eval₂_jones_lt`: the bound, for every polynomial above
  a fixed one.
-/

namespace Complexity

/-- The word of a list of numbers has at least one symbol for each member. -/
theorem length_le_length_natListCode (l : List ℕ) : l.length ≤ (natListCode l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [natListCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

end Complexity

namespace Diagram.PD

/-- The record word of an oriented diagram has at least one symbol for each crossing and for
each component without crossings. -/
theorem numCrossings_add_loops_le_length_recordCode (D : PD) (o : D.Orientation) :
    D.numCrossings + D.loops ≤ (D.recordCode o).length := by
  refine le_trans ?_ (Complexity.length_le_length_natListCode _)
  have hlen : ((List.finRange D.numCrossings).flatMap (D.recordList o)).length =
      5 * D.numCrossings := by
    simp [List.length_flatMap, recordList, Nat.mul_comm]
  rw [List.length_cons, List.length_append, List.length_replicate, hlen]
  omega

end Diagram.PD

namespace LinkPoly

open Diagram Complexity

variable {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **The coordinates of a value of the Jones polynomial have polynomial size.**  For a basis
`b` of `K` over `ℚ` and a unit `s` of `K` there is a polynomial `p₀` such that, for every
polynomial `p` with `p₀ (ℓ) ≤ p (ℓ)` for all `ℓ`, the coordinates in `b` of the value at
`t ^ (1 / 2) = s` of the Jones polynomial of an oriented diagram have numerators and
denominators below `2 ^ p (ℓ)`, where `ℓ` is the length of the record word of the diagram. -/
theorem exists_polynomial_coordinates_eval₂_jones_lt (b : Module.Basis (Fin n) ℚ K) (s : Kˣ) :
    ∃ p₀ : Polynomial ℕ, ∀ p : Polynomial ℕ, (∀ ℓ, p₀.eval ℓ ≤ p.eval ℓ) →
      ∀ (D : PD) (o : D.Orientation) (i : Fin n),
        (b.repr (LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o)) i).num.natAbs <
            2 ^ p.eval (D.recordCode o).length ∧
          (b.repr (LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o)) i).den <
            2 ^ p.eval (D.recordCode o).length := by
  classical
  obtain ⟨M, A, hM, hF⟩ := exists_coordBounded b
    ((Finset.univ.image fun p : Fin n × Fin n => b p.1 * b p.2) ∪
      {1, -1, (s : K), ((s⁻¹ : Kˣ) : K), -(s : K) - ((s⁻¹ : Kˣ) : K)})
  have hG : ∀ j l, CoordBounded b M 1 A (b j * b l) := fun j l =>
    hF _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))
  have hF' : ∀ x ∈ ({1, -1, (s : K), ((s⁻¹ : Kˣ) : K), -(s : K) - ((s⁻¹ : Kˣ) : K)} : Finset K),
      CoordBounded b M 1 A x := fun x hx => hF x (Finset.mem_union_right _ hx)
  refine ⟨Polynomial.C (1 + 7 * (n * n * (A * A)) + 14 * M) * Polynomial.X +
    Polynomial.C (A + M + 1), fun p hp D o i => ?_⟩
  have h := coordBounded_jonesAt s hG (hF' 1 (by simp)) (hF' (-1) (by simp)) (hF' s (by simp))
    (hF' _ (by simp)) (hF' _ (by simp)) D o
  have hL := D.numCrossings_add_loops_le_length_recordCode o
  have hpL := hp (D.recordCode o).length
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C] at hpL
  rw [eval₂_jones_eq_jonesAt]
  generalize (D.recordCode o).length = L at hL hpL ⊢
  generalize D.numCrossings = N at h hL ⊢
  generalize D.loops = ℓ at h hL ⊢
  generalize n * n * (A * A) = C at h hpL ⊢
  have hexp : N + C * (7 * N + ℓ) + A + M * (2 * (7 * N + ℓ) + 1) + 1 ≤ p.eval L := by
    have e : N + C * (7 * N + ℓ) + A + M * (2 * (7 * N + ℓ) + 1) + 1 +
        (ℓ + 6 * (C * ℓ) + 12 * (M * ℓ)) = (1 + 7 * C + 14 * M) * (N + ℓ) + (A + M + 1) := by
      ring
    have hmul : (1 + 7 * C + 14 * M) * (N + ℓ) ≤ (1 + 7 * C + 14 * M) * L :=
      Nat.mul_le_mul_left _ hL
    omega
  have hC : C ^ (7 * N + ℓ) ≤ 2 ^ (C * (7 * N + ℓ)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hA : 2 ^ N * (C ^ (7 * N + ℓ) * A) < 2 ^ p.eval L := by
    calc 2 ^ N * (C ^ (7 * N + ℓ) * A) ≤ 2 ^ N * (2 ^ (C * (7 * N + ℓ)) * 2 ^ A) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hC Nat.lt_two_pow_self.le)
      _ = 2 ^ (N + C * (7 * N + ℓ) + A) := by rw [pow_add, pow_add, mul_assoc]
      _ < 2 ^ p.eval L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hk : M ^ (2 * (7 * N + ℓ) + 1) < 2 ^ p.eval L := by
    calc M ^ (2 * (7 * N + ℓ) + 1) ≤ 2 ^ (M * (2 * (7 * N + ℓ) + 1)) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ < 2 ^ p.eval L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact ⟨(h.natAbs_num_le hM i).trans_lt hA, (h.den_le hM i).trans_lt hk⟩

end LinkPoly
