import Canon.Lemmas.Complexity.NumberField.Coordinate

/-!
# Reading the fixed-width word of a list of integers

The word `Complexity.paddedCoordinateCode β w v` writes the numerators and denominators of the
coordinates of `v` with every numeral padded by zeros to `w` digits.  The parser
`Complexity.intPairs` of lists of integers does not see the padding, so it reads from this word
the same coordinates as from `Complexity.coordinateCode β v`.

* `Complexity.intPairs_paddedIntListCode`, `Complexity.intPairs_paddedCoordinateCode`: the
  parser on the fixed-width words.
* `Complexity.length_paddedCoordinateCode_le`: the fixed-width word is longer than the word
  without padding by at most `w + 2` letters for each numeral.
* `Complexity.selectCoords`, `Complexity.selectCoords_coordList`,
  `Complexity.polyTime_selectCoords`: the coordinates at chosen places of a list of coordinates.
-/

namespace Complexity

open PCode Computability JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

/-- Zeros in front of a list of bits do not change the number that it writes. -/
theorem natOfBits_replicate_false_append (k : ℕ) (l : List Bool) :
    JonesApproximation.dyadicOfBits.natOfBits (List.replicate k false ++ l) =
      JonesApproximation.dyadicOfBits.natOfBits l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ← ih]
    simp [JonesApproximation.dyadicOfBits.natOfBits, Nat.ofDigits_append]

/-- Reading the padded numeral of an integer and the comma after it adds its absolute value and
its sign to the pairs read. -/
theorem foldl_intPairStep_paddedBinaryInt (w : ℕ) (z : ℤ) (acc : List (ℕ × Bool))
    (u : List Γ') :
    (paddedBinaryInt w z ++ Γ'.comma :: u).foldl intPairStep (acc, []) =
      u.foldl intPairStep ((z.natAbs, decide (z < 0)) :: acc, []) := by
  obtain ⟨ds, hds, hval⟩ := exists_binaryNat_eq_map_bit z.natAbs
  have e : paddedBinaryInt w z =
      (decide (z < 0) :: (List.replicate (w - ds.length) false ++ ds)).map Γ'.bit := by
    rw [paddedBinaryInt, hds, List.leftpad, List.length_map, List.map_cons, List.map_append,
      List.map_replicate]
  rw [List.foldl_append, e, foldl_intPairStep_bits, List.foldl_cons, List.nil_append]
  change u.foldl intPairStep
    ((JonesApproximation.dyadicOfBits.natOfBits (List.replicate (w - ds.length) false ++ ds),
      decide (z < 0)) :: acc, []) = _
  rw [natOfBits_replicate_false_append, hval]

/-- On the fixed-width word of a list of integers, the parser gives the absolute values and the
signs of the integers, in order, whatever the width. -/
theorem intPairs_paddedIntListCode (w : ℕ) (l : List ℤ) :
    intPairs (paddedIntListCode w l) = l.map fun z => (z.natAbs, decide (z < 0)) := by
  have h : ∀ (l : List ℤ) (acc : List (ℕ × Bool)),
      (paddedIntListCode w l).foldl intPairStep (acc, []) =
        ((l.map fun z : ℤ => (z.natAbs, decide (z < 0))).reverse ++ acc, []) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons z l ih =>
      intro acc
      have e : paddedIntListCode w (z :: l) =
          paddedBinaryInt w z ++ Γ'.comma :: paddedIntListCode w l := by
        simp [paddedIntListCode]
      rw [e, foldl_intPairStep_paddedBinaryInt, ih, List.map_cons, List.reverse_cons,
        List.append_assoc]
      rfl
  rw [intPairs, h, List.append_nil, List.reverse_reverse]

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The parser of lists of integers, on the fixed-width word that writes a vector by its
coordinates: the coordinates, as on the word without padding. -/
theorem intPairs_paddedCoordinateCode (β : Module.Basis (Fin n) ℚ V) (w : ℕ) (v : V) :
    intPairs (paddedCoordinateCode β w v) = coordList fun i => β.repr v i := by
  rw [paddedCoordinateCode, intPairs_paddedIntListCode, map_coordinateList]
  rfl

/-- The fixed-width word of a list of integers is longer than the word without padding by at
most `w + 2` letters for each integer. -/
theorem length_paddedIntListCode_le (w : ℕ) (l : List ℤ) :
    (paddedIntListCode w l).length ≤ l.length * (w + 2) + (intListCode l).length := by
  induction l with
  | nil => simp [paddedIntListCode, intListCode]
  | cons z l ih =>
    have e : paddedIntListCode w (z :: l) =
        paddedBinaryInt w z ++ Γ'.comma :: paddedIntListCode w l := by
      simp [paddedIntListCode]
    have e' : intListCode (z :: l) = binaryInt z ++ Γ'.comma :: intListCode l := by
      simp [intListCode]
    rw [e, e', List.length_append, List.length_cons, List.length_cons, paddedBinaryInt,
      List.length_cons, List.length_leftpad, List.length_append, List.length_cons, binaryInt,
      List.length_cons, add_mul, one_mul]
    omega

/-- The fixed-width word of a vector with `n` coordinates is longer than its word without
padding by at most `2 * n * (w + 2)` letters. -/
theorem length_paddedCoordinateCode_le (β : Module.Basis (Fin n) ℚ V) (w : ℕ) (v : V) :
    (paddedCoordinateCode β w v).length ≤ 2 * n * (w + 2) + (coordinateCode β v).length := by
  have hlen : (coordinateList β v).length = 2 * n := by
    simp [coordinateList, List.length_flatMap, mul_comm]
  rw [paddedCoordinateCode, coordinateCode, ← hlen]
  exact length_paddedIntListCode_le w _

/-! ### The coordinates at chosen places -/

/-- The list of the coordinates at the places `σ 0, σ 1, …` of a list of coordinates: for each
of them the absolute value and the sign of the numerator, then the denominator. -/
def selectCoords {n m : ℕ} (σ : Fin n → Fin m) (l : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (List.finRange n).flatMap fun j =>
    [(coordNum l (σ j), coordNeg l (σ j)), (coordDen l (σ j), false)]

/-- The coordinates at chosen places of the list of given coordinates. -/
theorem selectCoords_coordList {n m : ℕ} (σ : Fin n → Fin m) (c : Fin m → ℚ) :
    selectCoords σ (coordList c) = coordList fun j => c (σ j) := by
  unfold selectCoords
  simp only [coordNum_coordList, coordNeg_coordList, coordDen_coordList]
  rfl

/-- Choosing coordinates at fixed places is computed in polynomial time. -/
theorem polyTime_selectCoords {n m : ℕ} (σ : Fin n → Fin m) : PolyTime (selectCoords σ) := by
  have h : ∀ L : List (Fin n), PolyTime fun l : List (ℕ × Bool) => L.flatMap fun j =>
      [(coordNum l (σ j), coordNeg l (σ j)), (coordDen l (σ j), false)] := by
    intro L
    induction L with
    | nil => exact polyTime_const []
    | cons j L ih =>
      have h₁ := polyTime_coordNum (σ j : ℕ)
      have h₂ := polyTime_coordNeg (σ j : ℕ)
      have h₃ := polyTime_coordDen (σ j : ℕ)
      simp only [List.flatMap_cons]
      exact (((h₁.prodMk h₂).cons (((h₃.prodMk (polyTime_const false)).cons
        (polyTime_const [])))).append ih)
  exact h _

end Complexity
