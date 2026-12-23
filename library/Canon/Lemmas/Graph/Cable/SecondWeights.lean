import Canon.Lemmas.Graph.Cable.Weights

/-!
# The weights of the second cable along and across an edge of the first

A crossing of the medial map of the first cable is an edge of the first cable, of a class `k`
with the weight `w = Graph.Cable.weight x k`. Its four corner edges in the second cable have
the weights `1`, `1`, `A = -(w + 2) / 6` (the second corner edge along the edge) and
`B = -(w + 2) / (3 * w)` (the second one across it). This file holds the three facts about
them that the identity between the Potts sums of the two cables uses: the four weights are
balanced, `A + B + 3 * A * B = 0`; twice the weight along is `w` times the weight across; and
the constant `(-3) ^ 12 / 2 ^ 4` times the product of the weights across the six edges at a
crossing is `Graph.Cable.kappa x`.

* `Graph.Cable.weight₂_secondClass_balance`
* `Graph.Cable.two_mul_weight₂_secondClass_false`
* `Graph.Cable.kappa_pow_mul_two_pow`
-/

namespace Graph.Cable

variable {M : Type*} [Field M] [CharZero M]

/-- The four corner weights `1`, `1`, `A`, `B` of a crossing of the medial map are balanced:
`A + B + 3 * A * B = 0` for the weights `A` along and `B` across an edge of class `k` of the
first cable. -/
theorem weight₂_secondClass_balance {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) (k : Fin 5) :
    weight₂ x (secondClass k false) + weight₂ x (secondClass k true) +
      3 * weight₂ x (secondClass k false) * weight₂ x (secondClass k true) = 0 := by
  have h := weight_ne_zero hx k
  rw [weight₂_secondClass_false, weight₂_secondClass_true]
  field_simp
  ring

/-- Twice the weight of the second corner edge along an edge of class `k` of the first cable
is the weight of the class times the weight of the second corner edge across it. -/
theorem two_mul_weight₂_secondClass_false {x : M} (hx : x ^ 2 + 3 * x + 1 = 0) (k : Fin 5) :
    2 * weight₂ x (secondClass k false) = weight x k * weight₂ x (secondClass k true) := by
  have h := weight_ne_zero hx k
  rw [weight₂_secondClass_false, weight₂_secondClass_true]
  field_simp
  ring

/-- The constant of the second cable: `kappa x ^ n * 2 ^ (4 * n)` is `(-3) ^ (12 * n)` times
the `n`-th power of the product of the weights across the six edges of the first cable at a
crossing, two arcs of the class `0` and one corner edge of each of the classes `1`, `2`, `3`,
`4`. -/
theorem kappa_pow_mul_two_pow (x : M) (n : ℕ) :
    kappa x ^ n * 2 ^ (4 * n) =
      (-3) ^ (3 * (4 * n)) * (weight₂ x (secondClass 0 true) ^ 2 *
        weight₂ x (secondClass 1 true) * weight₂ x (secondClass 2 true) *
        weight₂ x (secondClass 3 true) * weight₂ x (secondClass 4 true)) ^ n := by
  have h0 : secondClass 0 true = 3 := rfl
  have h1 : secondClass 1 true = 5 := rfl
  have h2 : secondClass 2 true = 7 := rfl
  have h3 : secondClass 3 true = 9 := rfl
  have h4 : secondClass 4 true = 11 := rfl
  rw [h0, h1, h2, h3, h4, pow_mul 2 4 n, show 3 * (4 * n) = 12 * n by ring, pow_mul (-3 : M) 12 n,
    ← mul_pow, ← mul_pow]
  congr 1
  unfold kappa
  field_simp
  ring

end Graph.Cable
