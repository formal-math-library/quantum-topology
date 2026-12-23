/-
The Jones polynomial at `t = -1` from the word of a diagram, in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.JonesCounting.LaplacianTables
import Canon.Lemmas.JonesCounting.RootCoefficients
import Canon.Lemmas.JonesCounting.TableCounts
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesRootedDet

/-!
# The Jones polynomial at `t = -1`, in polynomial time

At `t ^ (1 / 2) = s` with `s ^ 2 = -1` the Jones polynomial of an oriented diagram takes the
value `m * s ^ a` for an integer `m` and an exponent `a` that are read from the word of the
diagram: without crossings the value is `1` or `0`; with a crossing and a component without
crossings it is `0`; otherwise `m` is, up to a sign, the determinant of the rooted signed
Laplacian of the checkerboard graph (`LinkPoly.jonesAt_of_sq_eq_neg_one`), computed from the
table of the Laplacian by `Complexity.intDet`.

* `JonesCounting.fourthRootPair`, `JonesCounting.fourthRootExp`: the integer, as a pair of
  natural numbers, and the exponent.
* `JonesCounting.IsRecordOf.eval₂_jones_of_sq_eq_neg_one`: the value.
* `JonesCounting.exists_polyTime_eval₂_jones_of_sq_eq_neg_one`: the value is a combination of
  `1`, `s`, `s ^ 2`, `s ^ 3` whose coefficients are differences of natural numbers computed in
  polynomial time from the numbers and bits of the word.
-/

namespace JonesCounting

open LinkPoly Diagram Diagram.PD Complexity

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- The table of the rooted signed Laplacian of the checkerboard graph read from a word, with
entries written as pairs of natural numbers; the root is the circle through the first dart. -/
def rootedTable (p : List ℕ × List Bool) : List (List (ℕ × ℕ)) :=
  lapRooted (taitEdges (edgeTable p) (overTable p)) (circleLabels (edgeTable p))
    ((circleLabels (edgeTable p)).getD 0 0) (4 * crossingsOf p)

/-- The integer factor of the value of the Jones polynomial at `t = -1`, read from a word and
written as a pair of natural numbers: `1` or `0` without crossings, `0` with a crossing and a
component without crossings, and else the determinant of the rooted signed Laplacian of the
checkerboard graph with the sign `(-1) ^ (n + m)`, for `n` crossings of which `m` are
negative. -/
def fourthRootPair (p : List ℕ × List Bool) : NatDiff :=
  if crossingsOf p = 0 then (if loopsOf p ≤ 1 then 1 else 0, 0)
  else if 0 < loopsOf p then (0, 0)
  else if (crossingsOf p + negativeCount p) % 2 = 0 then intDet (rootedTable p)
  else (intDet (rootedTable p)).neg

/-- The exponent of `t ^ (1 / 2)` in the value of the Jones polynomial at `t = -1`, read from a
word. -/
def fourthRootExp (p : List ℕ × List Bool) : ℕ :=
  if crossingsOf p = 0 then 0
  else positiveCount p + stateTrueCount p + (numVerts (edgeTable p) - 1)

/-- The determinant computed from the table of the rooted signed Laplacian read from the word
is the determinant of the rooted signed Laplacian of the diagram. -/
theorem IsRecordOf.intDet_rootedTable (h : IsRecordOf D o p) (hn : 0 < D.numCrossings) :
    intDet (rootedTable p) =
      NatDiff.ofInt (rootedLaplacian D (circleLabel D ((⟨0, hn⟩ : D.Crossing), 0))).det := by
  unfold rootedTable
  rw [h.edgeTable_eq_edgeTableOf, h.overTable_eq_overTableOf, h.crossingsOf_eq]
  obtain ⟨T, hT, hT'⟩ := lapRooted_eq (taitEdges (edgeTableOf D) (overTableOf D))
    (circleLabels (edgeTableOf D)) ((circleLabels (edgeTableOf D)).getD 0 0)
    (4 * D.numCrossings)
  rw [hT, intDet_ofFn]
  congr 2
  ext i j
  have hr : ∀ k : Fin (4 * D.numCrossings),
      ((k : ℕ) = (circleLabels (edgeTableOf D)).getD 0 0) ↔
        k = circleLabel D ((⟨0, hn⟩ : D.Crossing), 0) := by
    intro k
    rw [Fin.ext_iff]
    simp [circleLabel, dartNumber]
  rw [Matrix.of_apply, NatDiff.val, hT', rootedLaplacian, Matrix.of_apply]
  simp only [hr]

/-- **The Jones polynomial at `t = -1`, from the word.** At `t ^ (1 / 2) = s` with
`s ^ 2 = -1` the Jones polynomial of an oriented diagram takes the value `m * s ^ a`, for the
integer `m` and the exponent `a` read from the numbers and bits of its word. -/
theorem IsRecordOf.eval₂_jones_of_sq_eq_neg_one {K : Type*} [CommRing K] (s : Kˣ)
    (hs : (s : K) ^ 2 = -1) (h : IsRecordOf D o p) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
      ((((fourthRootPair p).1 : ℤ) - ((fourthRootPair p).2 : ℤ) : ℤ) : K) *
        (s : K) ^ fourthRootExp p := by
  have hinv : ((s⁻¹ : Kˣ) : K) = -(s : K) :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hs)
  have hδ : -(s : K) - ((s⁻¹ : Kˣ) : K) = 0 := by
    rw [hinv]
    ring
  rw [eval₂_jones_eq_jonesAt]
  unfold fourthRootPair fourthRootExp
  rw [h.crossingsOf_eq, h.loopsOf_eq]
  by_cases hn : D.numCrossings = 0
  · rw [if_pos hn, if_pos hn, jonesAt_of_crossingless s D o hn, hδ, pow_zero, mul_one]
    by_cases hl : D.loops ≤ 1
    · rw [if_pos hl, show D.loops - 1 = 0 by omega, pow_zero]
      simp
    · rw [if_neg hl, zero_pow (by omega)]
      simp
  · rw [if_neg hn, if_neg hn]
    have hn' : 0 < D.numCrossings := Nat.pos_of_ne_zero hn
    by_cases hl : 0 < D.loops
    · rw [if_pos hl, jonesAt_of_sq_eq_neg_one_of_loops s hs D o hl hn']
      simp
    · rw [if_neg hl, jonesAt_of_sq_eq_neg_one s hs D o (by omega) ⟨0, hn'⟩, h.positiveCount_eq,
        h.negativeCount_eq, h.stateTrueCount_eq (getD_checkerStateBits D),
        h.intDet_rootedTable hn', h.edgeTable_eq_edgeTableOf]
      by_cases hpar :
          (D.numCrossings + (Finset.univ.filter fun c => D.sign o c = -1).card) % 2 = 0
      · rw [if_pos hpar, (Nat.even_iff.2 hpar).neg_one_pow, one_mul, mul_comm]
        congr 2
        exact (NatDiff.val_ofInt _).symm
      · rw [if_neg hpar, (Nat.odd_iff.2 (by omega)).neg_one_pow, NatDiff.neg_ofInt]
        have e := NatDiff.val_ofInt
          (-(rootedLaplacian D (circleLabel D ((⟨0, hn'⟩ : D.Crossing), 0))).det)
        unfold NatDiff.val at e
        rw [e]
        push_cast
        ring

/-- The table of the rooted signed Laplacian is computed in polynomial time from the word. -/
theorem polyTime_rootedTable : PolyTime rootedTable := by
  have hEO : PolyTime fun p : List ℕ × List Bool => (edgeTable p, overTable p) :=
    (polyTime_edgeTable polyTime_id).prodMk (polyTime_overTable polyTime_id)
  have hes := polyTime_taitEdges.comp hEO
  have hlab := polyTime_circleLabels.comp (polyTime_edgeTable polyTime_id)
  have hr := PolyTime.listGetD_nat hlab (polyTime_const 0) (polyTime_const 0)
  have hN : PolyTime fun p : List ℕ × List Bool => List.replicate (4 * crossingsOf p) () :=
    polyTime_replicate_four_mul_crossingsOf polyTime_id
  have h := polyTime_lapRooted.comp ((hes.prodMk (hlab.prodMk hr)).prodMk hN)
  exact h.congr fun p => by simp [rootedTable]

/-- The integer factor of the value at `t = -1` is computed in polynomial time from the
word. -/
theorem polyTime_fourthRootPair : PolyTime fourthRootPair := by
  have hdet : PolyTime fun p => intDet (rootedTable p) := polyTime_intDet.comp polyTime_rootedTable
  unfold fourthRootPair
  fun_prop

/-- The exponent of the value at `t = -1` is computed in polynomial time from the word. -/
theorem polyTime_fourthRootExp : PolyTime fourthRootExp := by
  have hv : PolyTime fun p : List ℕ × List Bool => numVerts (edgeTable p) :=
    polyTime_numVerts.comp (polyTime_edgeTable polyTime_id)
  unfold fourthRootExp
  fun_prop

/-- **The Jones polynomial at `t = -1`, from the word, in polynomial time.** Let `s` be a unit
of a commutative ring with `s ^ 2 = -1`. There are natural numbers `P`, `Q`, computed in
polynomial time from a list of numbers and a list of bits, such that the value at
`t ^ (1 / 2) = s` of the Jones polynomial of every oriented diagram is the combination of the
powers of `s` below `4` with the coefficients `P p j - Q p j`, at the numbers and bits `p` of
its word. -/
theorem exists_polyTime_eval₂_jones_of_sq_eq_neg_one {K : Type*} [CommRing K] (s : Kˣ)
    (hs : (s : K) ^ 2 = -1) :
    ∃ P Q : List ℕ × List Bool → Fin 4 → ℕ, PolyTime P ∧ PolyTime Q ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
          ∑ j : Fin 4, ((P p j : ℤ) - (Q p j : ℤ)) • (s : K) ^ (j : ℕ) := by
  have hinv : ((s⁻¹ : Kˣ) : K) = -(s : K) :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hs)
  have hq : ((0 : ℕ) : K) = (-(s : K) - ((s⁻¹ : Kˣ) : K)) ^ 2 := by
    rw [hinv]
    simp
  have hs4 : (s : K) ^ 4 = 1 := by linear_combination ((s : K) ^ 2 - 1) * hs
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_polyTime_rootCoeff s (M := 4) (by norm_num) hs4 0 hq
    (mp := fun p => (fourthRootPair p).1) (mq := fun p => (fourthRootPair p).2)
    (a := fourthRootExp) (E := fun _ => 0) polyTime_fourthRootPair.fst
    polyTime_fourthRootPair.snd polyTime_fourthRootExp (polyTime_const _)
  refine ⟨P, Q, hP, hQ, fun D o p h => ?_⟩
  rw [h.eval₂_jones_of_sq_eq_neg_one s hs, ← hPQ p, pow_zero, mul_one]

end JonesCounting
