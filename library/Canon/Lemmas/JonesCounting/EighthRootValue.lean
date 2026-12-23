/-
The Jones polynomial at `t = ± i` from the word of a diagram, in polynomial time.
-/
import Canon.Lemmas.JonesCounting.GaussFourPolyTime
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.JonesCounting.RootCoefficients
import Canon.Lemmas.JonesCounting.TableCounts
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesGaussFour

/-!
# The Jones polynomial at `t = ± i`, in polynomial time

At `t ^ (1 / 2) = s` with `s ^ 4 = -1` the Jones polynomial of an oriented diagram with at
least one component is zero or a sign times a power of `s` times a power of `-s - s⁻¹`, whose
square is `2` (`LinkPoly.jonesAt_of_eighth_root`); the sign and the exponents come from the
Gauss sum modulo four of the signed Laplacian of the checkerboard graph, which
`JonesCounting.gaussFour` computes from the table of the Laplacian read from the word of the
diagram.

* `JonesCounting.gaussFourOf`: the Gauss sum read from the word.
* `JonesCounting.eighthRootPair`, `JonesCounting.eighthRootExp`,
  `JonesCounting.eighthRootDelta`: the sign, as a pair of natural numbers, and the two
  exponents.
* `JonesCounting.IsRecordOf.eval₂_jones_of_eighth_root`: the value.
* `JonesCounting.exists_polyTime_eval₂_jones_of_eighth_root`: the value is a combination of
  the powers of `s` below `8` whose coefficients are differences of natural numbers computed in
  polynomial time from the numbers and bits of the word.
-/

namespace JonesCounting

open LinkPoly Diagram Diagram.PD Complexity Matrix

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- The Gauss sum modulo four of the signed Laplacian of the checkerboard graph read from a
word, as `JonesCounting.gaussFour` writes it: whether it is non-zero, and the exponents `u` and
`e` of `i ^ u * (1 + i) ^ e`, the second in unary. -/
def gaussFourOf (p : List ℕ × List Bool) : Bool × Fin 4 × List Unit :=
  gaussFour (lapFour (taitEdges (edgeTable p) (overTable p)) (4 * crossingsOf p))

/-- The Gauss sum modulo four of the signed Laplacian of the checkerboard graph of a diagram
is the one read from its word. -/
theorem IsRecordOf.sum_pow_eq_gaussFourOf {R : Type*} [CommRing R] {ι : R} (hι : ι ^ 2 = -1)
    (h : IsRecordOf D o p) :
    ∑ y : Fin (4 * D.numCrossings) → Bool,
        ι ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
          ((taitLaplacian D).map (Int.cast : ℤ → ZMod 4)) *ᵥ
            (fun i => if y i then (1 : ZMod 4) else 0)).val =
      if (gaussFourOf p).1 = true then
        ι ^ ((gaussFourOf p).2.1 : ℕ) * (1 + ι) ^ (gaussFourOf p).2.2.length
      else 0 := by
  unfold gaussFourOf
  rw [h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf, h.crossingsOf_eq]
  obtain ⟨T, hT, hval⟩ := lapFour_eq (taitEdges (edgeTableOf D) (overTableOf D))
    (4 * D.numCrossings)
  have hinj : ∀ a b : Fin 4, ((a : ℕ) : ZMod 4) = ((b : ℕ) : ZMod 4) → a = b := by decide
  have hsymm : ∀ i j, T i j = T j i := fun i j =>
    hinj _ _ (by rw [hval, hval, lapEntry_comm])
  have hM : (taitLaplacian D).map (Int.cast : ℤ → ZMod 4) =
      Matrix.of fun i j => ((T i j : ℕ) : ZMod 4) := by
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, hval, taitLaplacian, Matrix.of_apply]
  rw [hT, hM]
  exact sum_pow_dotProduct_eq_gaussFour hι T hsymm

/-- The sign `(-1) ^ e` of the value of the Jones polynomial at `t = ± i`, or `0` when the
Gauss sum vanishes, read from a word and written as a pair of natural numbers. -/
def eighthRootPair (p : List ℕ × List Bool) : ℕ × ℕ :=
  if (gaussFourOf p).1 = true then
    (if (gaussFourOf p).2.2.length % 2 = 0 then (1, 0) else (0, 1))
  else (0, 0)

/-- The exponent of `t ^ (1 / 2)` in the value of the Jones polynomial at `t = ± i`, read from
a word. -/
def eighthRootExp (p : List ℕ × List Bool) : ℕ :=
  positiveCount p + 6 * negativeCount p + 7 * stateTrueCount p + 2 * stateFalseCount p +
    2 * ((gaussFourOf p).2.1 : ℕ) + (gaussFourOf p).2.2.length

/-- The exponent of `-t ^ (1 / 2) - t ^ (-1 / 2)` in the value of the Jones polynomial at
`t = ± i`, read from a word. -/
def eighthRootDelta (p : List ℕ × List Bool) : ℕ :=
  loopsOf p + (gaussFourOf p).2.2.length + numVerts (edgeTable p) -
    (2 * (4 * crossingsOf p) + 1)

/-- **The Jones polynomial at `t = ± i`, from the word.** At `t ^ (1 / 2) = s` with
`s ^ 4 = -1` the Jones polynomial of an oriented diagram with at least one component takes the
value `m * s ^ a * (-s - s⁻¹) ^ E`, for the integer `m`, one of `1`, `-1`, `0`, and the
exponents `a` and `E` read from the numbers and bits of its word. -/
theorem IsRecordOf.eval₂_jones_of_eighth_root {K : Type*} [Field K] [CharZero K] (s : Kˣ)
    (hs : (s : K) ^ 4 = -1) (h : IsRecordOf D o p) (hD : 0 < D.numComponentsB) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
      ((((eighthRootPair p).1 : ℤ) - ((eighthRootPair p).2 : ℤ) : ℤ) : K) *
        (s : K) ^ eighthRootExp p * (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ eighthRootDelta p := by
  have hι : ((s : K) ^ 2) ^ 2 = -1 := by
    rw [← pow_mul]
    exact hs
  have hsum := h.sum_pow_eq_gaussFourOf hι
  rw [eval₂_jones_eq_jonesAt]
  unfold eighthRootPair
  by_cases hg : (gaussFourOf p).1 = true
  · rw [if_pos hg] at hsum
    obtain ⟨-, hval⟩ := jonesAt_of_eighth_root s hs D o hD _ _ hsum
    rw [hval, if_pos hg]
    unfold eighthRootExp eighthRootDelta
    rw [h.positiveCount_eq, h.negativeCount_eq, h.stateTrueCount_eq (getD_checkerStateBits D),
      h.stateFalseCount_eq (getD_checkerStateBits D), h.loopsOf_eq, h.crossingsOf_eq,
      h.edgeTable_eq_edgeTableOf]
    congr 2
    rcases Nat.even_or_odd (gaussFourOf p).2.2.length with he | he
    · rw [if_pos (Nat.even_iff.1 he), he.neg_one_pow]
      simp
    · rw [if_neg (by rw [Nat.odd_iff.1 he]; omega), he.neg_one_pow]
      simp
  · rw [if_neg hg] at hsum
    rw [jonesAt_of_eighth_root_eq_zero s hs D o hD hsum, if_neg hg]
    simp

/-- The Gauss sum modulo four of the checkerboard graph is computed in polynomial time from the
word. -/
theorem polyTime_gaussFourOf : PolyTime gaussFourOf := by
  have hes : PolyTime fun p : List ℕ × List Bool => taitEdges (edgeTable p) (overTable p) :=
    PolyTime.taitEdges (polyTime_edgeTable polyTime_id) (polyTime_overTable polyTime_id)
  have hN : PolyTime fun p : List ℕ × List Bool => List.replicate (4 * crossingsOf p) () :=
    polyTime_replicate_four_mul_crossingsOf polyTime_id
  have h := polyTime_gaussFour.comp (polyTime_lapFour.comp (hes.prodMk hN))
  exact h.congr fun p => by simp [gaussFourOf]

/-- The sign of the value at `t = ± i` is computed in polynomial time from the word. -/
theorem polyTime_eighthRootPair : PolyTime eighthRootPair := by
  have hg := polyTime_gaussFourOf
  have h1 : PolyTime fun p => decide ((gaussFourOf p).1 = true) :=
    hg.fst.congr fun p => by simp
  unfold eighthRootPair
  fun_prop

/-- The exponent of `t ^ (1 / 2)` in the value at `t = ± i` is computed in polynomial time from
the word. -/
theorem polyTime_eighthRootExp : PolyTime eighthRootExp := by
  have hg := polyTime_gaussFourOf
  have hu : PolyTime fun p => ((gaussFourOf p).2.1 : ℕ) :=
    (PolyTime.of_finite fun u : Fin 4 => (u : ℕ)).comp hg.snd.fst
  unfold eighthRootExp
  fun_prop

/-- The exponent of `-t ^ (1 / 2) - t ^ (-1 / 2)` in the value at `t = ± i` is computed in
polynomial time from the word, in unary. -/
theorem polyTime_replicate_eighthRootDelta :
    PolyTime fun p => List.replicate (eighthRootDelta p) () := by
  have hg := polyTime_gaussFourOf
  have hv : PolyTime fun p : List ℕ × List Bool => numVerts (edgeTable p) :=
    polyTime_numVerts.comp (polyTime_edgeTable polyTime_id)
  have hn : PolyTime eighthRootDelta := by
    unfold eighthRootDelta
    fun_prop
  have hb : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (p.1.length + (gaussFourOf p).2.2.length + 4 * crossingsOf p) () :=
    (((PolyTime.fst'.length).append hg.snd.snd).append
      (polyTime_replicate_four_mul_crossingsOf polyTime_id)).congr fun p => by
        rw [List.replicate_add, List.replicate_add, ← eq_replicate_length_unit]
  refine PolyTime.unary_of_le hn hb fun p => ?_
  have hlen : (edgeTable p).length = 4 * crossingsOf p := by
    rw [edgeTable, List.length_map, dartRange, List.length_range]
  have h1 := numVerts_le (edgeTable p)
  rw [hlen] at h1
  unfold eighthRootDelta loopsOf
  omega

/-- **The Jones polynomial at `t = ± i`, from the word, in polynomial time.** Let `s` be a unit
of a field of characteristic zero with `s ^ 4 = -1`. There are natural numbers `P`, `Q`,
computed in polynomial time from a list of numbers and a list of bits, such that the value at
`t ^ (1 / 2) = s` of the Jones polynomial of every oriented diagram with at least one component
is the combination of the powers of `s` below `8` with the coefficients `P p j - Q p j`, at the
numbers and bits `p` of its word. -/
theorem exists_polyTime_eval₂_jones_of_eighth_root {K : Type*} [Field K] [CharZero K] (s : Kˣ)
    (hs : (s : K) ^ 4 = -1) :
    ∃ P Q : List ℕ × List Bool → Fin 8 → ℕ, PolyTime P ∧ PolyTime Q ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        0 < D.numComponentsB →
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
          ∑ j : Fin 8, ((P p j : ℤ) - (Q p j : ℤ)) • (s : K) ^ (j : ℕ) := by
  have hq : ((2 : ℕ) : K) = (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ 2 := by
    rw [neg_sub_inv_sq_of_pow_four s hs, Nat.cast_ofNat]
  have hs8 : (s : K) ^ 8 = 1 := by linear_combination ((s : K) ^ 4 - 1) * hs
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_polyTime_rootCoeff s (M := 8) (by norm_num) hs8 2 hq
    (mp := fun p => (eighthRootPair p).1) (mq := fun p => (eighthRootPair p).2)
    (a := eighthRootExp) (E := eighthRootDelta) polyTime_eighthRootPair.fst
    polyTime_eighthRootPair.snd polyTime_eighthRootExp polyTime_replicate_eighthRootDelta
  refine ⟨P, Q, hP, hQ, fun D o p h hD => ?_⟩
  rw [h.eval₂_jones_of_eighth_root s hs hD, ← hPQ p]

end JonesCounting
