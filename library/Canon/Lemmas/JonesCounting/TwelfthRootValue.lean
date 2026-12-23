/-
The Jones polynomial at `t = e ^ (± π i / 3)` from the word of a diagram, in polynomial time.
-/
import Canon.Lemmas.JonesCounting.GaussThreePolyTime
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.JonesCounting.RootCoefficients
import Canon.Lemmas.JonesCounting.TableCounts
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesGaussThree

/-!
# The Jones polynomial at `t = e ^ (± π i / 3)`, in polynomial time

At `t ^ (1 / 2) = s` with `s ^ 4 - s ^ 2 + 1 = 0`, a primitive twelfth root of unity, the number
`δ = -s - s⁻¹` has `δ ^ 2 = 3` and the Jones polynomial of an oriented diagram with at least one
component takes the value `s ^ a * δ ^ e`, for exponents `a` and `e` that are read from the word
of the diagram.  They come from the Gauss sum of the signed Laplacian of the checkerboard graph
modulo `3` (`LinkPoly.jonesAt_of_twelfth_root`), which is a sign times a power of `1 + 2 ω` at
the cube root of unity `ω = -s⁻²`; the sign and the exponent are computed from the table of the
Laplacian by `JonesCounting.gaussThree`.

* `JonesCounting.sum_pow_taitLaplacian_eq_gaussThree`: the Gauss sum of the checkerboard graph
  from `gaussThree`.
* `JonesCounting.gaussThreeOf`, `JonesCounting.twelfthRootExp`,
  `JonesCounting.twelfthRootDeltaExp`: the sign bit and the exponent of the Gauss sum and the
  two exponents of the value, read from a word.
* `JonesCounting.IsRecordOf.eval₂_jones_of_twelfth_root`: the value.
* `JonesCounting.exists_polyTime_eval₂_jones_of_twelfth_root`: the value is a combination of
  the powers of `s` below `12` whose coefficients are differences of natural numbers computed in
  polynomial time from the numbers and bits of the word.
-/

namespace JonesCounting

open LinkPoly Diagram Diagram.PD Complexity Matrix

/-- **The Gauss sum of the checkerboard graph modulo three.** For `ω` with `ω ^ 2 + ω + 1 = 0`,
the sum of `ω ^ (yᵀ L y)` over the vectors `y` of integers modulo `3`, `L` the signed Laplacian
of the checkerboard graph of a code, is the sign times the power of `1 + 2 ω` that `gaussThree`
gives on the table of the Laplacian. -/
theorem sum_pow_taitLaplacian_eq_gaussThree {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (D : PD) :
    ∑ y : Fin (4 * D.numCrossings) → ZMod 3,
        ω ^ (y ⬝ᵥ ((taitLaplacian D).map (Int.cast : ℤ → ZMod 3)) *ᵥ y).val =
      (if (gaussThree (lapThree (taitEdges (edgeTableOf D) (overTableOf D))
          (4 * D.numCrossings))).1 then -1 else 1) *
        (1 + 2 * ω) ^ (gaussThree (lapThree (taitEdges (edgeTableOf D) (overTableOf D))
          (4 * D.numCrossings))).2.length := by
  obtain ⟨T, hT, hval⟩ := lapThree_eq (taitEdges (edgeTableOf D) (overTableOf D))
    (4 * D.numCrossings)
  rw [hT]
  exact quadGaussSum_eq_gaussThree hω ((isSymm_taitLaplacian D).map _) (T := T) fun i j =>
    hval i j

/-! ### The data read from a word -/

/-- The sign bit and the exponent, in unary, of the Gauss sum modulo `3` of the checkerboard
graph, read from the numbers and bits of a word. -/
def gaussThreeOf (p : List ℕ × List Bool) : Bool × List Unit :=
  gaussThree (lapThree (taitEdges (edgeTable p) (overTable p)) (4 * crossingsOf p))

/-- The exponent of `t ^ (1 / 2)` in the value of the Jones polynomial at
`t = e ^ (± π i / 3)`, read from a word: with `m` the exponent of the Gauss sum, it is the
number of positive crossings, `10` times the number of negative crossings, `11` times and twice
the numbers of crossings of either smoothing of the checkerboard state, `9 m`, and `6` if the
Gauss sum has the sign `-1`. -/
def twelfthRootExp (p : List ℕ × List Bool) : ℕ :=
  positiveCount p + 10 * negativeCount p + 11 * stateTrueCount p + 2 * stateFalseCount p +
    9 * (gaussThreeOf p).2.length + bif (gaussThreeOf p).1 then 6 else 0

/-- The exponent of `δ = -t ^ (1 / 2) - t ^ (-1 / 2)` in the value of the Jones polynomial at
`t = e ^ (± π i / 3)`, read from a word with `n` crossings: the number of components without
crossings, the exponent of the Gauss sum and the number of circles of the checkerboard state,
less `8 n + 1`. -/
def twelfthRootDeltaExp (p : List ℕ × List Bool) : ℕ :=
  loopsOf p + (gaussThreeOf p).2.length + numVerts (edgeTable p) - (2 * (4 * crossingsOf p) + 1)

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- For the word of a code, the sign bit and the exponent read from the word are those of the
table of the signed Laplacian of the checkerboard graph of the code. -/
theorem IsRecordOf.gaussThreeOf_eq (h : IsRecordOf D o p) :
    gaussThreeOf p = gaussThree (lapThree (taitEdges (edgeTableOf D) (overTableOf D))
      (4 * D.numCrossings)) := by
  rw [gaussThreeOf, h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf, h.crossingsOf_eq]

/-- At `x ^ 6 = -1` a sign given by a bit and the sign `(-1) ^ m` are powers of `x`. -/
theorem ite_mul_neg_one_pow_mul_pow {K : Type*} [CommRing K] {x : K} (h6 : x ^ 6 = -1)
    (b : Bool) (m a : ℕ) :
    (if b then (-1 : K) else 1) * (-1) ^ m * x ^ (a + 3 * m) =
      x ^ (a + 9 * m + bif b then 6 else 0) := by
  have e : x ^ (a + 9 * m + bif b then 6 else 0) =
      x ^ (bif b then 6 else 0) * (x ^ 6) ^ m * x ^ (a + 3 * m) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [e, h6]
  cases b <;> simp [h6]

/-- **The Jones polynomial at `t = e ^ (± π i / 3)`, from the word.** At `t ^ (1 / 2) = s` with
`s ^ 4 - s ^ 2 + 1 = 0` the Jones polynomial of an oriented diagram with at least one component
takes the value `s ^ a * (-s - s⁻¹) ^ e`, for the exponents `a` and `e` read from the numbers
and bits of its word. -/
theorem IsRecordOf.eval₂_jones_of_twelfth_root {K : Type*} [Field K] [CharZero K] (s : Kˣ)
    (hs : (s : K) ^ 4 - (s : K) ^ 2 + 1 = 0) (h : IsRecordOf D o p)
    (hD : 0 < D.numComponentsB) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
      (s : K) ^ twelfthRootExp p * (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ twelfthRootDeltaExp p := by
  have hsu : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := Units.mul_inv s
  have h6 : (s : K) ^ 6 = -1 := by linear_combination ((s : K) ^ 2 + 1) * hs
  have hω : (-((s⁻¹ : Kˣ) : K) ^ 2) ^ 2 + -((s⁻¹ : Kˣ) : K) ^ 2 + 1 = 0 := by
    linear_combination ((s⁻¹ : Kˣ) : K) ^ 4 * hs -
      ((s : K) * ((s⁻¹ : Kˣ) : K) + 1) *
        (1 + ((s : K) * ((s⁻¹ : Kˣ) : K)) ^ 2 - ((s⁻¹ : Kˣ) : K) ^ 2) * hsu
  obtain ⟨-, hJ⟩ := jonesAt_of_twelfth_root s hs D o hD (gaussThreeOf p).1
    (gaussThreeOf p).2.length (by
      rw [h.gaussThreeOf_eq]
      exact sum_pow_taitLaplacian_eq_gaussThree hω D)
  rw [eval₂_jones_eq_jonesAt, hJ, ite_mul_neg_one_pow_mul_pow h6, twelfthRootExp,
    twelfthRootDeltaExp, h.positiveCount_eq, h.negativeCount_eq,
    h.stateTrueCount_eq (getD_checkerStateBits D), h.stateFalseCount_eq (getD_checkerStateBits D),
    h.loopsOf_eq, h.crossingsOf_eq, h.edgeTable_eq_edgeTableOf]

/-! ### Polynomial time -/

/-- The sign bit and the exponent of the Gauss sum modulo `3` are computed in polynomial time
from the word. -/
theorem polyTime_gaussThreeOf : PolyTime gaussThreeOf := by
  have h := PolyTime.comp
    (f := fun q : List (ℕ × ℕ × Bool) × List Unit => lapThree q.1 q.2.length)
    (g := fun p : List ℕ × List Bool =>
      (taitEdges (edgeTable p) (overTable p), List.replicate (4 * crossingsOf p) ()))
    polyTime_lapThree
    (PolyTime.prodMk (by fun_prop) (polyTime_replicate_four_mul_crossingsOf polyTime_id))
  have h' := PolyTime.comp (f := gaussThree)
    (g := fun p : List ℕ × List Bool =>
      lapThree (taitEdges (edgeTable p) (overTable p))
        (List.replicate (4 * crossingsOf p) ()).length) polyTime_gaussThree h
  exact h'.congr fun p => by rw [gaussThreeOf, List.length_replicate]

/-- The exponent of `t ^ (1 / 2)` in the value at `t = e ^ (± π i / 3)` is computed in
polynomial time from the word. -/
theorem polyTime_twelfthRootExp : PolyTime twelfthRootExp := by
  have hm : PolyTime fun p : List ℕ × List Bool => (gaussThreeOf p).2.length :=
    polyTime_gaussThreeOf.snd.natLength
  have hb : PolyTime fun p : List ℕ × List Bool => bif (gaussThreeOf p).1 then 6 else 0 :=
    PolyTime.bif polyTime_gaussThreeOf.fst (polyTime_const 6) (polyTime_const 0)
  unfold twelfthRootExp
  fun_prop

/-- The exponent of `δ` in the value at `t = e ^ (± π i / 3)` is computed in unary in
polynomial time from the word. -/
theorem polyTime_replicate_twelfthRootDeltaExp :
    PolyTime fun p : List ℕ × List Bool => List.replicate (twelfthRootDeltaExp p) () := by
  have hm : PolyTime fun p : List ℕ × List Bool => (gaussThreeOf p).2.length :=
    polyTime_gaussThreeOf.snd.natLength
  have hb : PolyTime fun p : List ℕ × List Bool =>
      List.replicate (p.1.length + (gaussThreeOf p).2.length + (edgeTable p).length) () :=
    ((PolyTime.fst'.length.append
      (PolyTime.unary_of_length polyTime_gaussThreeOf.snd fun _ => rfl)).append
        (polyTime_edgeTable polyTime_id).length).congr fun p => by
          rw [← List.replicate_add, ← List.replicate_add]
  refine PolyTime.unary_of_le (by unfold twelfthRootDeltaExp; fun_prop) hb fun p => ?_
  have h1 : loopsOf p ≤ p.1.length := by
    unfold loopsOf
    omega
  have h2 : numVerts (edgeTable p) ≤ (edgeTable p).length := numVerts_le _
  unfold twelfthRootDeltaExp
  omega

/-- **The Jones polynomial at `t = e ^ (± π i / 3)`, from the word, in polynomial time.** Let
`s` be a unit of a field of characteristic zero with `s ^ 4 - s ^ 2 + 1 = 0`. There are natural
numbers `P`, `Q`, computed in polynomial time from a list of numbers and a list of bits, such
that the value at `t ^ (1 / 2) = s` of the Jones polynomial of every oriented diagram with at
least one component is the combination of the powers of `s` below `12` with the coefficients
`P p j - Q p j`, at the numbers and bits `p` of its word. -/
theorem exists_polyTime_eval₂_jones_of_twelfth_root {K : Type*} [Field K] [CharZero K]
    (s : Kˣ) (hs : (s : K) ^ 4 - (s : K) ^ 2 + 1 = 0) :
    ∃ P Q : List ℕ × List Bool → Fin 12 → ℕ, PolyTime P ∧ PolyTime Q ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        0 < D.numComponentsB →
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
          ∑ j : Fin 12, ((P p j : ℤ) - (Q p j : ℤ)) • (s : K) ^ (j : ℕ) := by
  have hsu : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := Units.mul_inv s
  have hs12 : (s : K) ^ 12 = 1 := by
    linear_combination ((s : K) ^ 8 + (s : K) ^ 6 - (s : K) ^ 2 - 1) * hs
  have hq : ((3 : ℕ) : K) = (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ 2 := by
    rw [Nat.cast_ofNat]
    linear_combination (-((s⁻¹ : Kˣ) : K) ^ 2) * hs +
      ((s : K) ^ 2 * ((s : K) * ((s⁻¹ : Kˣ) : K) + 1) - ((s : K) * ((s⁻¹ : Kˣ) : K) + 3)) * hsu
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_polyTime_rootCoeff s (M := 12) (by norm_num) hs12 3 hq
    (mp := fun _ : List ℕ × List Bool => 1) (mq := fun _ => 0) (a := twelfthRootExp)
    (E := twelfthRootDeltaExp) (polyTime_const _) (polyTime_const _) polyTime_twelfthRootExp
    polyTime_replicate_twelfthRootDeltaExp
  refine ⟨P, Q, hP, hQ, fun D o p h hD => ?_⟩
  rw [h.eval₂_jones_of_twelfth_root s hs hD, ← hPQ p, Nat.cast_one, Nat.cast_zero, sub_zero,
    Int.cast_one, one_mul]

end JonesCounting
