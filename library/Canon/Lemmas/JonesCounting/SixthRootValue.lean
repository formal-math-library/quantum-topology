import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.Pi
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.JonesCounting.DartTables
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesCubeRoot
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesParity

/-!
# The Jones polynomial at the sixth roots of unity, in polynomial time

At `t ^ (1 / 2) = x` with `x ^ 6 = 1`, that is at `t = 1` and at the primitive cube roots of
unity, the Jones polynomial of an oriented diagram with `k ≥ 1` components takes the value
`(-2) ^ (k - 1)` at `x = 1`, `2 ^ (k - 1)` at `x = -1`, `1` at the primitive cube roots and
`(-1) ^ (k - 1)` at the primitive sixth roots (`JonesCounting.exists_eval₂_jones_eq_pow`). So
the value is the difference of two natural numbers that are computed in polynomial time from
any data from which the number of components is computed in polynomial time
(`JonesCounting.exists_polyTime_eval₂_jones_of_pow_six`), in particular from the numbers and bits
of the word of the diagram (`JonesCounting.exists_polyTime_eval₂_jones_of_isRecordOf`), where the
number of components is `JonesCounting.componentsOf`.
-/

namespace JonesCounting

open LinkPoly Diagram Complexity

/-- The value of the Jones polynomial of an oriented diagram with at least one component at
`t ^ (1 / 2) = 1`. -/
theorem eval₂_jones_of_eq_one {K : Type*} [CommRing K] (s : Kˣ) (hs : (s : K) = 1) (D : PD)
    (o : D.Orientation) (hk : 0 < D.numComponentsB) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
      (-2) ^ (D.numComponentsB - 1) := by
  have e : s = 1 := Units.ext hs
  rw [eval₂_jones_eq_jonesAt, e, jonesAt_one D o hk]

/-- The value of the Jones polynomial of an oriented diagram with at least one component at
`t ^ (1 / 2) = -1`. -/
theorem eval₂_jones_of_eq_neg_one {K : Type*} [CommRing K] (s : Kˣ) (hs : (s : K) = -1)
    (D : PD) (o : D.Orientation) (hk : 0 < D.numComponentsB) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) = 2 ^ (D.numComponentsB - 1) := by
  have e : s = -1 := Units.ext (by rw [hs, Units.val_neg, Units.val_one])
  have h := jonesSum_neg (1 : Kˣ) D.isPlanar hk o
  have h1 := jonesAt_one (R := K) D o hk
  unfold jonesAt at h1
  rw [eval₂_jones_eq_jonesAt, e]
  unfold jonesAt
  rw [h, h1, ← mul_pow]
  norm_num

/-- The value of the Jones polynomial of an oriented diagram at a primitive cube root of unity
as `t ^ (1 / 2)`. -/
theorem eval₂_jones_of_cube_root {K : Type*} [CommRing K] (s : Kˣ)
    (hs : (s : K) ^ 2 + s + 1 = 0) (D : PD) (o : D.Orientation) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) = 1 := by
  rw [eval₂_jones_eq_jonesAt, jonesAt_eq_one_of_cube_root s hs]

/-- The value of the Jones polynomial of an oriented diagram with at least one component at a
primitive sixth root of unity as `t ^ (1 / 2)`. -/
theorem eval₂_jones_of_sixth_root {K : Type*} [CommRing K] (s : Kˣ)
    (hs : (s : K) ^ 2 - s + 1 = 0) (D : PD) (o : D.Orientation) (hk : 0 < D.numComponentsB) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
      (-1) ^ (D.numComponentsB - 1) := by
  have hs' : ((-s : Kˣ) : K) ^ 2 + (-s : Kˣ) + 1 = 0 := by
    rw [Units.val_neg]
    linear_combination hs
  have h := jonesSum_neg (-s) D.isPlanar hk o
  have h1 := jonesAt_eq_one_of_cube_root (-s) hs' D o
  unfold jonesAt at h1
  rw [eval₂_jones_eq_jonesAt]
  unfold jonesAt
  rw [neg_neg] at h
  rw [h, h1, mul_one]

/-- **The Jones polynomial at the sixth roots of unity.** For a unit `s` of a field with
`s ^ 6 = 1` there are a sign `ε` and a number `m`, one or two, such that the Jones polynomial
of every oriented diagram with `k ≥ 1` components takes at `t ^ (1 / 2) = s` the value
`(ε * m) ^ (k - 1)`. -/
theorem exists_eval₂_jones_eq_pow {K : Type*} [Field K] (s : Kˣ) (hs : (s : K) ^ 6 = 1) :
    ∃ neg two : Bool, ∀ (D : PD) (o : D.Orientation), 0 < D.numComponentsB →
      LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
        (if neg then -1 else 1) ^ (D.numComponentsB - 1) *
          (if two then 2 else 1) ^ (D.numComponentsB - 1) := by
  have hfac : ((s : K) - 1) * ((s : K) + 1) * ((s : K) ^ 2 + s + 1) * ((s : K) ^ 2 - s + 1) =
      0 := by
    linear_combination hs
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · refine ⟨true, true, fun D o hk => ?_⟩
        rw [eval₂_jones_of_eq_one s (sub_eq_zero.1 h) D o hk, ← mul_pow]
        norm_num
      · refine ⟨false, true, fun D o hk => ?_⟩
        rw [eval₂_jones_of_eq_neg_one s (eq_neg_of_add_eq_zero_left h) D o hk]
        simp
    · refine ⟨false, false, fun D o _ => ?_⟩
      rw [eval₂_jones_of_cube_root s h D o]
      simp
  · refine ⟨true, false, fun D o hk => ?_⟩
    rw [eval₂_jones_of_sixth_root s h D o hk]
    simp

/-- The power `(ε * m) ^ k`, for the sign `ε = -1` if `neg` and `1` otherwise and `m = 2` if
`two` and `1` otherwise, as a pair of natural numbers one of which is zero: the positive and the
negative part. -/
def signedPow (neg two : Bool) (k : ℕ) : ℕ × ℕ :=
  if neg && k % 2 == 1 then (0, if two then 2 ^ k else 1) else (if two then 2 ^ k else 1, 0)

/-- The difference of the two parts of `JonesCounting.signedPow` is the power. -/
theorem signedPow_sub {K : Type*} [CommRing K] (neg two : Bool) (k : ℕ) :
    (((signedPow neg two k).1 : ℤ) - ((signedPow neg two k).2 : ℤ) : K) =
      (if neg then -1 else 1) ^ k * (if two then 2 else 1) ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · have h2 : k % 2 = 0 := Nat.even_iff.1 hk
    cases neg <;> cases two <;> simp [signedPow, h2, hk.neg_one_pow]
  · have h2 : k % 2 = 1 := Nat.odd_iff.1 hk
    cases neg <;> cases two <;> simp [signedPow, h2, hk.neg_one_pow]

/-- The two parts of `JonesCounting.signedPow` are computed in polynomial time from an exponent
that is computed in unary. -/
theorem polyTime_signedPow (neg two : Bool) {γ : Type} [PCode γ] {k : γ → ℕ}
    (hk : PolyTime fun c => List.replicate (k c) ()) :
    PolyTime fun c => signedPow neg two (k c) := by
  have hk' : PolyTime k := PolyTime.of_unary hk
  have hm : PolyTime fun c => if two then 2 ^ k c else 1 := by
    cases two
    · exact polyTime_const 1
    · exact PolyTime.two_pow hk
  have hodd : PolyTime fun c => decide (k c % 2 = 1) := by fun_prop
  cases neg
  · exact (hm.prodMk (polyTime_const 0)).congr fun c => by simp [signedPow]
  · exact (PolyTime.ite hodd ((polyTime_const 0).prodMk hm)
      (hm.prodMk (polyTime_const 0))).congr fun c => by simp [signedPow]

/-- **The Jones polynomial at the sixth roots of unity in polynomial time.** Let `s` be a unit
of a field with `s ^ 6 = 1`, and let `comp` be computed in polynomial time and `bound` in
polynomial time in unary. Then there are two natural numbers `P`, `Q`, computed in polynomial
time, such that the value at `t ^ (1 / 2) = s` of the Jones polynomial of every oriented diagram
with `k ≥ 1` components is `P c - Q c` at every `c` with `comp c = k` and `k ≤ bound c + 1`.
The difference is written as an integer combination of the powers of `s` below `1`. -/
theorem exists_polyTime_eval₂_jones_of_pow_six {K : Type*} [Field K] (s : Kˣ)
    (hs : (s : K) ^ 6 = 1) {γ : Type} [PCode γ] {comp bound : γ → ℕ} (hcomp : PolyTime comp)
    (hbound : PolyTime fun c => List.replicate (bound c) ()) :
    ∃ P Q : γ → Fin 1 → ℕ, PolyTime P ∧ PolyTime Q ∧
      ∀ (D : PD) (o : D.Orientation) (c : γ), 0 < D.numComponentsB →
        comp c = D.numComponentsB → D.numComponentsB ≤ bound c + 1 →
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
          ∑ j : Fin 1, ((P c j : ℤ) - (Q c j : ℤ)) • (s : K) ^ (j : ℕ) := by
  obtain ⟨neg, two, h⟩ := exists_eval₂_jones_eq_pow s hs
  have hk : PolyTime fun c => List.replicate (min (comp c - 1) (bound c)) () :=
    PolyTime.unaryMin (by fun_prop) hbound
  have hsp := polyTime_signedPow neg two hk
  refine ⟨fun c _ => (signedPow neg two (min (comp c - 1) (bound c))).1,
    fun c _ => (signedPow neg two (min (comp c - 1) (bound c))).2,
    PolyTime.pi fun _ => hsp.fst, PolyTime.pi fun _ => hsp.snd, fun D o c hpos hc hb => ?_⟩
  have hmin : min (comp c - 1) (bound c) = D.numComponentsB - 1 := by
    rw [hc]
    exact min_eq_left (by omega)
  rw [h D o hpos, Fin.sum_univ_one, Fin.val_zero, pow_zero, zsmul_eq_mul, mul_one]
  dsimp only
  rw [hmin, Int.cast_sub]
  exact (signedPow_sub (K := K) neg two _).symm

/-- The number of orbits counted among the numbers below `n` is at most `n`. -/
theorem cycleCount_le (ts : List (List ℕ)) (n : ℕ) : cycleCount ts n ≤ n := by
  unfold cycleCount
  exact (List.length_filter_le _ _).trans List.length_range.le

/-- The number of components read from a word is at most twice the length of its list of
numbers. -/
theorem componentsOf_le (p : List ℕ × List Bool) : componentsOf p ≤ 2 * p.1.length := by
  have h₁ := cycleCount_le [turnEdgeTable 2 p] (4 * crossingsOf p)
  have h₂ : crossingsOf p ≤ p.1.length := min_le_right _ _
  unfold componentsOf loopsOf
  omega

/-- **The Jones polynomial at the sixth roots of unity, from the word.** Let `s` be a unit of a
field with `s ^ 6 = 1`. There are two natural numbers `P`, `Q`, computed in polynomial time from
a list of numbers and a list of bits, such that the value at `t ^ (1 / 2) = s` of the Jones
polynomial of every oriented diagram with at least one component is `P p - Q p` at the numbers
and bits `p` of its word. The difference is written as an integer combination of the powers of
`s` below `1`. -/
theorem exists_polyTime_eval₂_jones_of_isRecordOf {K : Type*} [Field K] (s : Kˣ)
    (hs : (s : K) ^ 6 = 1) :
    ∃ P Q : List ℕ × List Bool → Fin 1 → ℕ, PolyTime P ∧ PolyTime Q ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        0 < D.numComponentsB →
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
          ∑ j : Fin 1, ((P p j : ℤ) - (Q p j : ℤ)) • (s : K) ^ (j : ℕ) := by
  have hcomp : PolyTime componentsOf := polyTime_componentsOf polyTime_id
  have hbound : PolyTime fun p : List ℕ × List Bool => List.replicate (2 * p.1.length) () :=
    PolyTime.unaryMul (a := fun _ => 2) (polyTime_const _) (by fun_prop)
  obtain ⟨P, Q, hP, hQ, h⟩ := exists_polyTime_eval₂_jones_of_pow_six s hs hcomp hbound
  refine ⟨P, Q, hP, hQ, fun D o p hp hpos => h D o p hpos hp.componentsOf_eq ?_⟩
  rw [← hp.componentsOf_eq]
  exact (componentsOf_le p).trans (Nat.le_succ _)

end JonesCounting
