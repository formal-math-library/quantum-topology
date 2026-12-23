/-
The contraction of a column of the half slide in a ring with a marked strand.
-/
import Canon.Lemmas.FoamCategories.Invariance.MarkedSlide

/-!
# The column of the half slide

Let `P j`, `X`, `T` be as in `FoamCat.IsLinearMarked` on `p + 2` strands: `p + 1` of colour `i`
and one marked strand of colour `j`, with double crossing `a u + b v`.  Write `A`, `B`, `L`, `W`
for the images of the idempotents of `j i i^(p)`, `i j i^(p)`, `j i^(p+1)`, `i^(p+1) j`.  The
crossing `A → B` contracts onto the thick crossing `L → W`: there are maps `L → A`, `A → L`,
`W → B`, `B → W` and a homotopy `B → A`, all given by words, satisfying the identities of a
partial contraction up to the scalar `(-a) ^ p`.

## Main definitions

* `FoamCat.MarkedColumn.idA`, `idB`, `idL`, `idW`: the four idempotents.
* `FoamCat.MarkedColumn.crossAB`, `crossLW`: the two crossings.
* `FoamCat.MarkedColumn.inclA`, `projA`, `inclB`, `projB`, `htpy`: the contraction.

When one more strand of colour `i` enters on the right, the projection to `j i^(p+1)` commutes
with the merges, and the map induced on `i^(p+1) j` is the merge times `(-a) ^ p`.
-/

namespace FoamCat

open KLRAlgebra

namespace MarkedColumn

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] (a b : k) (P X T : ℕ → A)

/-- The idempotent of `j i i^(p)`. -/
def idA (p : ℕ) : A := P 0 * blockIdem X T 2 p

/-- The idempotent of `i j i^(p)`. -/
def idB (p : ℕ) : A := P 1 * blockIdem X T 2 p

/-- The idempotent of `j i^(p+1)`. -/
def idL (p : ℕ) : A := P 0 * blockIdem X T 1 (p + 1)

/-- The idempotent of `i^(p+1) j`. -/
def idW (p : ℕ) : A := P (p + 1) * blockIdem X T 0 (p + 1)

/-- The crossing from `j i i^(p)` to `i j i^(p)`. -/
def crossAB (p : ℕ) : A := idA P X T p * T 0

/-- The thick crossing from `j i^(p+1)` to `i^(p+1) j`. -/
def crossLW (p : ℕ) : A := idL P X T p * upRun T 0 (p + 1)

/-- The inclusion of `j i^(p+1)` in `j i i^(p)`: a split with the product of the linear forms. -/
def inclA (p : ℕ) : A := idL P X T p * linProd a b X (X 0) 2 p

/-- The projection of `j i i^(p)` to `j i^(p+1)`: a merge. -/
def projA (p : ℕ) : A := idA P X T p * upRun T 1 p

/-- The inclusion of `i^(p+1) j` in `i j i^(p)`: a split, then the crossing. -/
def inclB (p : ℕ) : A := idW P X T p * downRun T 1 p

/-- The projection of `i j i^(p)` to `i^(p+1) j`: the crossing, then a merge. -/
def projB (p : ℕ) : A := idB P X T p * (upRun T 1 p * upRun T 0 p)

/-- The homotopy from `i j i^(p)` to `j i i^(p)`. -/
def htpy : ℕ → A
  | 0 => 0
  | m + 1 => -(idB P X T (m + 1) * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m))))

end MarkedColumn

/-- A sequence may be moved past a commuting factor to its target. -/
theorem idem_mul_mul_idem {R : Type*} [Semigroup R] {e f M z : R} (hM : Commute e M)
    (hz : e * z = z * f) : e * (M * z) = M * z * f := by
  rw [← mul_assoc, hM.eq, mul_assoc, hz, mul_assoc]

namespace IsLinearMarked

open MarkedColumn

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {a b : k} {P X T : ℕ → A}
  {n p : ℕ} (h : IsLinearMarked a b P X T n)

include h

/-- A block idempotent on the left absorbs the sequence and kills a crossing of its block. -/
theorem idem_block_mul_cross {j lo N c : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) (hc : lo ≤ c) (hcN : c + 1 < lo + N) (z : A) :
    P j * blockIdem X T lo N * (T c * z) = 0 := by
  rw [mul_assoc, ← mul_assoc _ (T c), ← mul_assoc (P j),
    h.idem_mul_blockIdem_mul_cross hj hN hjb hc hcN, zero_mul]

/-- The idempotent of a sequence commutes with a block idempotent away from the marked strand. -/
theorem commute_idem_block {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) : Commute (P j) (blockIdem X T lo N) :=
  h.commute_idem (blockIdem_mem lo N) hN hj hjb

/-- An element that leaves the sequence `i` for the sequence `j` and is killed on its right by
the crossings of a block is fixed by the idempotent of the block at `j`. -/
theorem mul_idem_block {i j lo N : ℕ} (hi : i < n) (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) {x : A} (hx : P i * x = x * P j)
    (hT : ∀ c, lo ≤ c → c + 1 < lo + N → P i * x * T c = 0) :
    P i * x * (P j * blockIdem X T lo N) = P i * x := by
  have hy : P i * x * P j = P i * x := by rw [mul_assoc, ← hx, ← mul_assoc, h.idem i hi]
  rw [← mul_assoc (P i * x), hy, blockIdem]
  exact mul_stair_mul_long_of_mul_eq (h.isNilHeckeAt hj hN hjb) le_rfl hy
    fun c hc => hT (lo + c) (by omega) (by omega)

/-- The idempotent of `j i i^(p)` is an idempotent. -/
theorem idA_mul_self (hn : p + 2 ≤ n) : idA P X T p * idA P X T p = idA P X T p := by
  have hc := h.commute_idem_block (j := 0) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  rw [idA, mul_assoc, ← mul_assoc (blockIdem X T 2 p), ← hc.eq, mul_assoc, ← mul_assoc,
    h.idem 0 (by omega), h.idem_mul_blockIdem_mul_self (by omega) (by omega) (by omega)]

/-- The idempotent of `i j i^(p)` is an idempotent. -/
theorem idB_mul_self (hn : p + 2 ≤ n) : idB P X T p * idB P X T p = idB P X T p := by
  have hc := h.commute_idem_block (j := 1) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  rw [idB, mul_assoc, ← mul_assoc (blockIdem X T 2 p), ← hc.eq, mul_assoc, ← mul_assoc,
    h.idem 1 (by omega), h.idem_mul_blockIdem_mul_self (by omega) (by omega) (by omega)]

/-- The idempotent of `j i^(p+1)` is an idempotent. -/
theorem idL_mul_self (hn : p + 2 ≤ n) : idL P X T p * idL P X T p = idL P X T p := by
  have hc := h.commute_idem_block (j := 0) (lo := 1) (N := p + 1) (by omega) (by omega) (by omega)
  rw [idL, mul_assoc, ← mul_assoc (blockIdem X T 1 (p + 1)), ← hc.eq, mul_assoc, ← mul_assoc,
    h.idem 0 (by omega), h.idem_mul_blockIdem_mul_self (by omega) (by omega) (by omega)]

/-- The idempotent of `i^(p+1) j` is an idempotent. -/
theorem idW_mul_self (hn : p + 2 ≤ n) : idW P X T p * idW P X T p = idW P X T p := by
  have hc := h.commute_idem_block (j := p + 1) (lo := 0) (N := p + 1) (by omega) (by omega)
    (by omega)
  rw [idW, mul_assoc, ← mul_assoc (blockIdem X T 0 (p + 1)), ← hc.eq, mul_assoc, ← mul_assoc,
    h.idem (p + 1) (by omega), h.idem_mul_blockIdem_mul_self (by omega) (by omega) (by omega)]

/-- The crossing ends in the idempotent of its target. -/
theorem crossAB_mul_idB (hn : p + 2 ≤ n) : crossAB P X T p * idB P X T p = crossAB P X T p := by
  rw [crossAB, idA, mul_assoc (P 0), idB]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem (h.commute_idem_block (by omega) (by omega) (by omega))
      (h.cross_idem_lo 0 (by omega))) fun c hc hc' => ?_
  rw [mul_assoc, mul_assoc, h.cross_comm 0 c (by omega) (by omega), ← mul_assoc (P 0),
    h.idem_block_mul_cross (by omega) (by omega) (by omega) hc hc']

/-- The thick crossing ends in the idempotent of its target. -/
theorem crossLW_mul_idW (hn : p + 2 ≤ n) : crossLW P X T p * idW P X T p = crossLW P X T p := by
  have hz : P 0 * upRun T 0 (p + 1) = upRun T 0 (p + 1) * P (p + 1) := by
    simpa using h.idem_mul_upRun (lo := 0) (m := p + 1) (by omega)
  have hc0 := h.commute_idem_block (j := 0) (lo := 1) (N := p + 1) (by omega) (by omega) (by omega)
  rw [crossLW, idL, mul_assoc (P 0), idW]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz) fun c _ hc' => ?_
  rw [mul_assoc, mul_assoc, idem_mul_congr hc0.eq
      (h.cross_succ_mul_upRun (j := 0) (lo := 0) (m := p + 1) (c := c) (by omega) (by omega)
        (by omega) (Or.inl rfl) (by omega)).symm,
    ← mul_assoc (P 0), h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega)
        (by omega)]

/-- The inclusion of `j i^(p+1)` ends in the idempotent of its target. -/
theorem inclA_mul_idA (hn : p + 2 ≤ n) :
    inclA a b P X T p * idA P X T p = inclA a b P X T p := by
  have hd : ∀ e, e < n → Commute (P 0) (X e) := fun e he => h.dot_idem 0 e (by omega) he
  have hF : Commute (P 0) (linProd a b X (X 0) 2 p) :=
    commute_linProd (hd 0 (by omega)) fun e _ he => hd e (by omega)
  have hc0 := h.commute_idem_block (j := 0) (lo := 1) (N := p + 1) (by omega) (by omega) (by omega)
  rw [inclA, idL, mul_assoc (P 0), idA]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hF.eq) fun c hc hc' => ?_
  have hs : P 0 * (linProd a b X (X 0) 2 p * T c) = P 0 * (T c * linProd a b X (X 0) 2 p) :=
    (h.cross_mul_linProd (by omega) hc hc' (by omega) (by omega) (by omega) (hd 0 (by omega))
      (h.cross_dot c 0 (by omega) (by omega) (by omega) (by omega))
      fun e he => h.dot_comm e 0 he (by omega)).symm
  rw [mul_assoc, mul_assoc, idem_mul_congr hc0.eq hs, ← mul_assoc (P 0),
    h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- The projection to `j i^(p+1)` ends in the idempotent of its target. -/
theorem projA_mul_idL (hn : p + 2 ≤ n) : projA P X T p * idL P X T p = projA P X T p := by
  have hz : Commute (P 0) (upRun T 1 p) :=
    h.commute_idem (upRun_mem X 1 p) (by omega) (by omega) (by omega)
  have hc0 := h.commute_idem_block (j := 0) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  rw [projA, idA, mul_assoc (P 0), idL]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz.eq) fun c hc hc' => ?_
  rw [mul_assoc, mul_assoc]
  by_cases hcp : c < p
  · rw [idem_mul_congr hc0.eq
        (h.cross_succ_mul_upRun (j := 0) (lo := 1) (m := p) (c := c) (by omega) hc (by omega)
          (by omega) (by omega)).symm,
      ← mul_assoc (P 0), h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega)
        (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    obtain rfl : c = 1 + m := by omega
    have hU : Commute (P 0) (upRun T 1 m) :=
      h.commute_idem (upRun_mem X 1 m) (by omega) (by omega) (by omega)
    rw [upRun_succ, mul_assoc (upRun T 1 m), ← mul_assoc _ (upRun T 1 m), ← mul_assoc (P 0),
      (hc0.mul_right hU).eq, mul_assoc,
      h.cross_sq 0 (1 + m) (by omega) (by omega) (by omega) (by omega), mul_zero]

/-- The inclusion of `i^(p+1) j` ends in the idempotent of its target. -/
theorem inclB_mul_idB (hn : p + 2 ≤ n) : inclB P X T p * idB P X T p = inclB P X T p := by
  have hz : P (p + 1) * downRun T 1 p = downRun T 1 p * P 1 := by
    rw [add_comm p 1, h.idem_mul_downRun (by omega)]
  have hc0 := h.commute_idem_block (j := p + 1) (lo := 0) (N := p + 1) (by omega) (by omega)
    (by omega)
  rw [inclB, idW, mul_assoc (P (p + 1)), idB]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz) fun c hc hc' => ?_
  obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  rw [mul_assoc, mul_assoc, idem_mul_congr hc0.eq
      (h.cross_mul_downRun (j := p + 1) (lo := 1) (m := p) (c := c) (by omega) (by omega)
        (by omega) (by omega) (by omega)).symm,
    ← mul_assoc (P (p + 1)), h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega)
      (by omega)]

/-- The projection to `i^(p+1) j` ends in the idempotent of its target. -/
theorem projB_mul_idW (hn : p + 2 ≤ n) : projB P X T p * idW P X T p = projB P X T p := by
  have hz1 : P 1 * upRun T 1 p = upRun T 1 p * P (p + 1) := by
    rw [add_comm p 1, h.idem_mul_upRun (by omega)]
  have hz0 : Commute (P (p + 1)) (upRun T 0 p) :=
    h.commute_idem (upRun_mem X 0 p) (by omega) (by omega) (by omega)
  have hc0 := h.commute_idem_block (j := 1) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  have hz : P 1 * (upRun T 1 p * upRun T 0 p) = upRun T 1 p * upRun T 0 p * P (p + 1) := by
    rw [← mul_assoc, hz1, mul_assoc, hz0.eq, ← mul_assoc]
  rw [projB, idB, mul_assoc (P 1), idW]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz) fun c _ hc' => ?_
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [mul_assoc, mul_assoc, mul_assoc]
  by_cases hcm : c < m
  · -- the crossing slides to the block in two steps
    have e0 := idem_mul_congr hz1 (h.cross_succ_mul_upRun (j := m + 1 + 1) (lo := 0) (m := m + 1)
      (c := c) (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    have e1 : P 1 * (upRun T 1 (m + 1) * T (c + 1)) = P 1 * (T (c + 2) * upRun T 1 (m + 1)) :=
      (h.cross_succ_mul_upRun (j := 1) (lo := 1) (m := m + 1) (c := c + 1) (by omega) (by omega)
        (by omega) (Or.inl rfl) (by omega)).symm
    have e2 : P 1 * (upRun T 1 (m + 1) * (upRun T 0 (m + 1) * T c)) =
        P 1 * (T (c + 2) * (upRun T 1 (m + 1) * upRun T 0 (m + 1))) := by
      rw [e0, ← mul_assoc (upRun T 1 (m + 1)), ← mul_assoc, e1]
      simp only [mul_assoc]
    rw [idem_mul_congr hc0.eq e2, ← mul_assoc (P 1),
      h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega) (by omega)]
  · obtain rfl : c = m := by omega
    have e0 : P (c + 1 + 1) * (upRun T 0 (c + 1) * T c) = 0 := by
      rw [upRun_succ, zero_add, mul_assoc (upRun T 0 c), ← mul_assoc,
        (h.commute_idem (upRun_mem X 0 c) (by omega) (by omega) (by omega)).eq, mul_assoc,
        h.cross_sq (c + 1 + 1) c (by omega) (by omega) (by omega) (by omega), mul_zero]
    rw [← mul_assoc (P 1), hc0.eq, mul_assoc, ← mul_assoc (P 1), hz1, mul_assoc, e0, mul_zero,
      mul_zero]

/-- The homotopy ends in the idempotent of its target. -/
theorem htpy_mul_idA (hn : p + 2 ≤ n) : htpy a b P X T p * idA P X T p = htpy a b P X T p := by
  obtain _ | m := p
  · simp [MarkedColumn.htpy]
  have hd : ∀ e, e < n → Commute (P 0) (X e) := fun e he => h.dot_idem 0 e (by omega) he
  have hG : Commute (P 0) (linProd a b X (X 0) 3 m * upRun T 2 m) :=
    (commute_linProd (hd 0 (by omega)) fun e _ he => hd e (by omega)).mul_right
      (h.commute_idem (upRun_mem X 2 m) (by omega) (by omega) (by omega))
  have hT1 : Commute (P 0) (T 1) :=
    h.cross_idem 0 1 (by omega) (by omega) (by omega) (by omega)
  have hz : P 1 * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m))) =
      T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m)) * P 0 := by
    rw [← mul_assoc, h.cross_idem_hi 0 (by omega), mul_assoc, (hT1.mul_right hG).eq]
    simp only [mul_assoc]
  have hc0 := h.commute_idem_block (j := 1) (lo := 2) (N := m + 1) (by omega) (by omega) (by omega)
  rw [MarkedColumn.htpy, neg_mul, neg_inj, idB, mul_assoc (P 1), idA]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz) fun c hc hc' => ?_
  have hkill : ∀ e, 2 < e → e + 1 < 2 + (m + 1) →
      ∀ z : A, P 1 * blockIdem X T 2 (m + 1) * (T 0 * (T 1 * (T e * z))) = 0 := fun e h1 h2 z => by
    have c1 : T 1 * T e = T e * T 1 := h.cross_comm 1 e (by omega) (by omega)
    have c0 : T 0 * T e = T e * T 0 := h.cross_comm 0 e (by omega) (by omega)
    rw [show T 1 * (T e * z) = T e * (T 1 * z) by rw [← mul_assoc, c1, mul_assoc],
      show T 0 * (T e * (T 1 * z)) = T e * (T 0 * (T 1 * z)) by rw [← mul_assoc, c0, mul_assoc],
      h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega) h2]
  simp only [mul_assoc]
  by_cases hcm : c + 1 < 2 + m
  · -- the crossing slides through the run and the product of the forms
    have e1 : P 0 * (linProd a b X (X 0) 3 m * (upRun T 2 m * T c)) =
        P 0 * (T (c + 1) * (linProd a b X (X 0) 3 m * upRun T 2 m)) := by
      have hF : Commute (P 0) (linProd a b X (X 0) 3 m) :=
        commute_linProd (hd 0 (by omega)) fun e _ he => hd e (by omega)
      rw [idem_mul_congr hF.eq (h.cross_succ_mul_upRun (j := 0) (lo := 2) (m := m) (c := c)
          (by omega) hc hcm (by omega) (by omega)).symm,
        ← mul_assoc (linProd a b X (X 0) 3 m), ← mul_assoc,
        ← h.cross_mul_linProd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hd 0 (by omega)) (h.cross_dot (c + 1) 0 (by omega) (by omega) (by omega) (by omega))
          fun e he => h.dot_comm e 0 he (by omega)]
      simp only [mul_assoc]
    have hz01 : P 1 * (T 0 * T 1) = T 0 * T 1 * P 0 := by
      rw [← mul_assoc, h.cross_idem_hi 0 (by omega), mul_assoc, hT1.eq, ← mul_assoc]
    have e2 := idem_mul_congr hc0.eq (idem_mul_congr hz01 e1)
    simp only [mul_assoc] at e2
    rw [e2, ← mul_assoc (P 1), hkill (c + 1) (by omega) (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
    obtain rfl : c = 2 + m := by omega
    have e1 : P 0 * (linProd a b X (X 0) 3 (m + 1) * (upRun T 2 (m + 1) * T (2 + m))) = 0 := by
      rw [upRun_succ, mul_assoc (upRun T 2 m), ← mul_assoc _ (upRun T 2 m), ← mul_assoc,
        ((commute_linProd (hd 0 (by omega)) fun e _ he => hd e (by omega)).mul_right
          (h.commute_idem (upRun_mem X 2 m) (by omega) (by omega) (by omega))).eq, mul_assoc,
        h.cross_sq 0 (2 + m) (by omega) (by omega) (by omega) (by omega), mul_zero]
    rw [← mul_assoc (P 1), hc0.eq, mul_assoc, ← mul_assoc (P 1), h.cross_idem_hi 0 (by omega),
      mul_assoc, ← mul_assoc (P 0), hT1.eq, mul_assoc, e1, mul_zero, mul_zero, mul_zero]

/-- The inclusion followed by the projection on `j i^(p+1)` is the scalar `(-a) ^ p`. -/
theorem inclA_mul_projA (hn : p + 2 ≤ n) :
    inclA a b P X T p * projA P X T p = (-a) ^ p • idL P X T p := by
  rw [projA, ← mul_assoc, h.inclA_mul_idA hn, inclA, idL, mul_assoc (P 0 * _), mul_assoc (P 0)]
  exact h.mul_linProd_mul_upRun (by omega) (by omega) (by omega)
    (h.dot_idem 0 0 (by omega) (by omega)) (fun e he => h.dot_comm e 0 he (by omega))
    (fun e h1 h2 => h.cross_dot e 0 (by omega) (by omega) (by omega) (by omega))
    (h.commute_idem_block (by omega) (by omega) (by omega))
    fun c h1 h2 => h.idem_mul_blockIdem_mul_cross (by omega) (by omega) (by omega) h1 (by omega)

/-- The inclusion followed by the projection on `i^(p+1) j` is the scalar `(-a) ^ p`. -/
theorem inclB_mul_projB (hn : p + 2 ≤ n) :
    inclB P X T p * projB P X T p = (-a) ^ p • idW P X T p := by
  have hc0 := h.commute_idem_block (j := p + 1) (lo := 0) (N := p + 1) (by omega) (by omega)
    (by omega)
  have e1 : P (p + 1) * (downRun T 1 p * upRun T 1 p) =
      P (p + 1) * linProd a b X (X (p + 1)) 1 p := by
    simpa [add_comm 1 p] using h.downRun_mul_upRun (lo := 1) (m := p) (by omega)
  rw [projB, ← mul_assoc, h.inclB_mul_idB hn, inclB, idW, mul_assoc (P (p + 1) * _),
    ← mul_assoc (downRun T 1 p), mul_assoc (P (p + 1)), ← mul_assoc (blockIdem X T 0 (p + 1)),
    ← mul_assoc (P (p + 1)), idem_mul_congr hc0.eq e1, mul_assoc, mul_assoc]
  exact h.mul_linProd_mul_upRun (lo := 0) (by omega) (by omega) (by omega)
    (h.dot_idem (p + 1) _ (by omega) (by omega))
    (fun e he => h.dot_comm e _ he (by omega))
    (fun e h1 h2 => h.cross_dot e _ (by omega) (by omega) (by omega) (by omega)) hc0
    fun c h1 h2 => h.idem_mul_blockIdem_mul_cross (by omega) (by omega) (by omega) h1 (by omega)

/-- The square of the inclusions and the two crossings commutes. -/
theorem crossLW_mul_inclB (hn : p + 2 ≤ n) :
    crossLW P X T p * inclB P X T p = inclA a b P X T p * crossAB P X T p := by
  have hc0 := h.commute_idem_block (j := 0) (lo := 1) (N := p + 1) (by omega) (by omega) (by omega)
  have e1 : P 0 * (upRun T 0 (p + 1) * downRun T 1 p) =
      P 0 * (linProd a b X (X 0) 2 p * T 0) := by
    rw [upRun_succ', mul_assoc,
      idem_mul_congr (h.cross_idem_lo 0 (by omega)) (h.upRun_mul_downRun (lo := 1) (by omega)),
      h.cross_mul_linProd_marked (y' := X 0) (by omega) (Or.inl rfl) (by omega)
        (fun e _ _ => ⟨by omega, by omega⟩) (h.dot_idem 0 0 (by omega) (by omega))
        (h.dot_slide' 0 0 (by omega) (Or.inl rfl))]
  rw [inclB, ← mul_assoc, h.crossLW_mul_idW hn, crossAB, ← mul_assoc, h.inclA_mul_idA hn, crossLW,
    inclA, idL, mul_assoc (P 0 * _), mul_assoc (P 0), mul_assoc (P 0 * _), mul_assoc (P 0),
    idem_mul_congr hc0.eq e1]

/-- The square of the projections and the two crossings commutes. -/
theorem crossAB_mul_projB (hn : p + 2 ≤ n) :
    crossAB P X T p * projB P X T p = projA P X T p * crossLW P X T p := by
  have hc0 := h.commute_idem_block (j := 0) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  have e1 : P 0 * (T 0 * (upRun T 1 p * upRun T 0 p)) =
      P 0 * (upRun T 1 p * upRun T 0 (p + 1)) := by
    rw [← mul_assoc (T 0), ← upRun_succ' T 0 p]
    exact (h.upRun_mul_upRun (j := 0) (lo := 0) (m := p + 1) (r := p) (by omega) (by omega)
      (Or.inl rfl) (by omega)).symm
  rw [projB, ← mul_assoc, h.crossAB_mul_idB hn, crossLW, ← mul_assoc (projA P X T p),
    h.projA_mul_idL hn, projA,
    crossAB, idA, mul_assoc (P 0 * _), mul_assoc (P 0), mul_assoc (P 0 * _), mul_assoc (P 0),
    idem_mul_congr hc0.eq e1]

/-- The product of the forms of the block commutes with the run inside it. -/
theorem upRun_mul_linProd {j lo m : ℕ} {y : A} (hjn : j < n) (hm : lo + m + 1 ≤ n)
    (hjo : j < lo ∨ lo + m < j) (hyP : Commute (P j) y)
    (hy : ∀ e, lo ≤ e → e < lo + m → Commute (T e) y) (hyX : ∀ e, e < n → Commute (X e) y)
    {r : ℕ} (hr : r ≤ m) :
    P j * (upRun T lo r * linProd a b X y lo (m + 1)) =
      P j * (linProd a b X y lo (m + 1) * upRun T lo r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz : Commute (P j) (upRun T lo r) :=
      h.commute_idem (upRun_mem X lo r) (by omega) hjn (by omega)
    have e1 := idem_mul_congr hz.eq (h.cross_mul_linProd (y := y) (c := lo + r) (m := m + 1)
      (by omega) (Nat.le_add_right _ _) (by omega) hjn (by omega) (by omega) hyP
      (hy _ (Nat.le_add_right _ _) (by omega)) hyX)
    rw [upRun_succ, mul_assoc, e1, ← mul_assoc, ← mul_assoc, mul_assoc (P j), ih (by omega)]
    simp only [mul_assoc]

/-- The identity of `j i i^(p)` is decomposed by the contraction. -/
theorem projA_mul_inclA_add (hn : p + 2 ≤ n) :
    projA P X T p * inclA a b P X T p + crossAB P X T p * htpy a b P X T p =
      (-a) ^ p • idA P X T p := by
  have e0 : projA P X T p * inclA a b P X T p =
      idA P X T p * (upRun T 1 p * linProd a b X (X 0) 2 p) := by
    rw [inclA, ← mul_assoc, h.projA_mul_idL hn, projA, mul_assoc]
  obtain _ | m := p
  · simp [e0, MarkedColumn.htpy, idA]
  have hd : ∀ e, e < n → Commute (P 0) (X e) := fun e he => h.dot_idem 0 e (by omega) he
  have hyX : ∀ e, e < n → Commute (X e) (X 0) := fun e he => h.dot_comm e 0 he (by omega)
  have hc0 := h.commute_idem_block (j := 0) (lo := 2) (N := m + 1) (by omega) (by omega) (by omega)
  have hT1 : Commute (P 0) (T 1) :=
    h.cross_idem 0 1 (by omega) (by omega) (by omega) (by omega)
  have hy1 : Commute (T 1) (X 0) :=
    h.cross_dot 1 0 (by omega) (by omega) (by omega) (by omega)
  -- the first form passes the first crossing
  have hf : P 0 * (linForm a b (X 1) (X 0) * T 1) =
      P 0 * (T 1 * linForm a b (X 2) (X 0) + a • 1) := by
    simp only [linForm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      h.dot_cross_lo 0 1 (by omega) (by omega) (by omega) (by omega), smul_add, mul_one, hy1.eq]
    abel
  have e2 : P 0 * (T 0 * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m)))) =
      P 0 * (upRun T 1 (m + 1) * linProd a b X (X 0) 2 (m + 1) +
        a • (linProd a b X (X 0) 3 m * upRun T 2 m)) := by
    have q1 : P 0 * (T 0 * T 0) = P 0 * linForm a b (X 1) (X 0) :=
      h.cross_sq_marked_left (by omega)
    have e3 : P 0 * (linProd a b X (X 0) 2 (m + 1) * upRun T 2 m) =
        P 0 * (upRun T 2 m * linProd a b X (X 0) 2 (m + 1)) :=
      (h.upRun_mul_linProd (by omega) (by omega) (by omega) (hd 0 (by omega))
        (fun e h1 h2 => h.cross_dot e 0 (by omega) (by omega) (by omega) (by omega)) hyX
        le_rfl).symm
    calc P 0 * (T 0 * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m))))
        = P 0 * (T 0 * T 0) * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m)) := by
          simp only [mul_assoc]
      _ = P 0 * (linForm a b (X 1) (X 0) * T 1) * (linProd a b X (X 0) 3 m * upRun T 2 m) := by
          rw [q1]
          simp only [mul_assoc]
      _ = P 0 * (T 1 * (linProd a b X (X 0) 2 (m + 1) * upRun T 2 m) +
            a • (linProd a b X (X 0) 3 m * upRun T 2 m)) := by
          rw [hf, linProd_succ]
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
      _ = P 0 * (upRun T 1 (m + 1) * linProd a b X (X 0) 2 (m + 1) +
            a • (linProd a b X (X 0) 3 m * upRun T 2 m)) := by
          rw [mul_add, mul_add, idem_mul_congr hT1.eq e3, upRun_succ' T 1 m]
          simp only [mul_assoc]
  have e4 := h.mul_linProd_mul_upRun (j := 0) (lo := 2) (m := m) (M := blockIdem X T 2 (m + 1))
    (y := X 0) (by omega) (by omega) (by omega) (hd 0 (by omega)) hyX
    (fun e h1 h2 => h.cross_dot e 0 (by omega) (by omega) (by omega) (by omega)) hc0
    fun c h1 h2 => h.idem_mul_blockIdem_mul_cross (by omega) (by omega) (by omega) h1 (by omega)
  rw [e0, MarkedColumn.htpy, mul_neg, ← mul_assoc (crossAB P X T (m + 1)), h.crossAB_mul_idB hn,
    crossAB, idA,
    mul_assoc (P 0 * _), mul_assoc (P 0), mul_assoc (P 0), idem_mul_congr hc0.eq e2,
    mul_add (blockIdem X T 2 (m + 1)), mul_add (P 0), mul_smul_comm, mul_smul_comm, e4,
    smul_smul, pow_succ', neg_mul, neg_smul]
  abel

/-- The identity of `i j i^(p)` is decomposed by the contraction. -/
theorem projB_mul_inclB_add (hn : p + 2 ≤ n) :
    projB P X T p * inclB P X T p + htpy a b P X T p * crossAB P X T p =
      (-a) ^ p • idB P X T p := by
  have e0 : projB P X T p * inclB P X T p =
      idB P X T p * (upRun T 1 p * (upRun T 0 p * downRun T 1 p)) := by
    rw [inclB, ← mul_assoc, h.projB_mul_idW hn, projB]
    simp only [mul_assoc]
  obtain _ | m := p
  · simp [e0, MarkedColumn.htpy, idB]
  have hd : ∀ j e, j < n → e < n → Commute (P j) (X e) := fun j e hj he => h.dot_idem j e hj he
  have hc0 := h.commute_idem_block (j := 1) (lo := 2) (N := m + 1) (by omega) (by omega) (by omega)
  have hU : Commute (T 0) (upRun T 2 m) :=
    h.commute_block (cross_mem_blockRing le_rfl (by omega : 0 + 1 < 2)) (upRun_mem X 2 m) le_rfl
      (by omega)
  have hz1 : P 1 * T 1 = T 1 * P 2 := h.cross_idem_lo 1 (by omega)
  -- the word through `i i j` is the marked braid after a product of forms
  have e2 : P 1 * (upRun T 1 (m + 1) * (upRun T 0 (m + 1) * downRun T 1 (m + 1))) =
      P 1 * (T 1 * T 0 * T 1 * (linProd a b X (X 1) 3 m * upRun T 2 m)) := by
    have hzU : P 1 * upRun T 1 (m + 1) = upRun T 1 (m + 1) * P (1 + (m + 1)) :=
      h.idem_mul_upRun (by omega)
    have hzT0 : P (1 + (m + 1)) * T 0 = T 0 * P (1 + (m + 1)) :=
      h.cross_idem _ 0 (by omega) (by omega) (by omega) (by omega)
    have s1 : P (1 + (m + 1)) * (upRun T 0 (m + 1) * downRun T 1 (m + 1)) =
        P (1 + (m + 1)) * (T 0 * (downRun T 1 (m + 1) * upRun T 2 m)) := by
      rw [upRun_succ', mul_assoc, idem_mul_congr hzT0 (h.upRun_mul_downRun_shift
        (j := 1 + (m + 1)) (lo := 1) (m := m + 1) (r := m) (by omega) (by omega) (Or.inl rfl)
        (by omega))]
    have hz2 : P 1 * (T 1 * T 0) = T 1 * T 0 * P 2 := by
      rw [← mul_assoc, hz1, mul_assoc,
        h.cross_idem 2 0 (by omega) (by omega) (by omega) (by omega), ← mul_assoc]
    have s2 : P 2 * (upRun T 2 m * (downRun T 2 m * T 1)) =
        P 2 * (T 1 * linProd a b X (X 1) 3 m) := by
      rw [← mul_assoc (upRun T 2 m), ← mul_assoc, h.upRun_mul_downRun (lo := 2) (by omega),
        mul_assoc]
      exact (h.cross_mul_linProd_marked (by omega) (Or.inr rfl) (by omega)
        (fun e _ _ => ⟨by omega, by omega⟩) (hd 2 2 (by omega) (by omega))
        (h.dot_slide 2 1 (by omega) (Or.inr rfl))).symm
    calc P 1 * (upRun T 1 (m + 1) * (upRun T 0 (m + 1) * downRun T 1 (m + 1)))
        = P 1 * (T 1 * T 0 * (upRun T 2 m * (downRun T 2 m * T 1))) * upRun T 2 m := by
          rw [idem_mul_congr hzU s1, upRun_succ' T 1 m, downRun_succ' T 1 m]
          simp only [mul_assoc, hU.left_comm]
      _ = P 1 * (T 1 * T 0 * T 1 * (linProd a b X (X 1) 3 m * upRun T 2 m)) := by
          rw [idem_mul_congr hz2 s2]
          simp only [mul_assoc]
  -- the homotopy followed by the crossing
  have e3 : P 1 * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * (upRun T 2 m * T 0)))) =
      P 1 * (T 0 * T 1 * T 0 * (linProd a b X (X 1) 3 m * upRun T 2 m)) := by
    have hz : P 1 * (T 0 * T 1) = T 0 * T 1 * P 0 := by
      rw [← mul_assoc, h.cross_idem_hi 0 (by omega), mul_assoc,
        h.cross_idem 0 1 (by omega) (by omega) (by omega) (by omega), ← mul_assoc]
    have s : P 0 * (linProd a b X (X 0) 3 m * T 0) = P 0 * (T 0 * linProd a b X (X 1) 3 m) :=
      (h.cross_mul_linProd_marked (by omega) (Or.inl rfl) (by omega)
        (fun e _ _ => ⟨by omega, by omega⟩) (hd 0 0 (by omega) (by omega))
        (h.dot_slide' 0 0 (by omega) (Or.inl rfl))).symm
    calc P 1 * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * (upRun T 2 m * T 0))))
        = P 1 * (T 0 * T 1 * (linProd a b X (X 0) 3 m * T 0)) * upRun T 2 m := by
          rw [← hU.eq]
          simp only [mul_assoc]
      _ = P 1 * (T 0 * T 1 * T 0 * (linProd a b X (X 1) 3 m * upRun T 2 m)) := by
          rw [idem_mul_congr hz s]
          simp only [mul_assoc]
  have e4 := h.mul_linProd_mul_upRun (j := 1) (lo := 2) (m := m) (M := blockIdem X T 2 (m + 1))
    (y := X 1) (by omega) (by omega) (by omega) (hd 1 1 (by omega) (by omega))
    (fun e he => h.dot_comm e 1 he (by omega))
    (fun e h1 h2 => h.cross_dot e 1 (by omega) (by omega) (by omega) (by omega)) hc0
    fun c h1 h2 => h.idem_mul_blockIdem_mul_cross (by omega) (by omega) (by omega) h1 (by omega)
  -- the two words differ by the correction of the braid relation
  have e5 : P 1 * (T 1 * T 0 * T 1 * (linProd a b X (X 1) 3 m * upRun T 2 m)) =
      P 1 * (T 0 * T 1 * T 0 * (linProd a b X (X 1) 3 m * upRun T 2 m) -
        a • (linProd a b X (X 1) 3 m * upRun T 2 m)) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc (P 1) (T 0 * T 1 * T 0),
      h.braid_marked (c := 0) (by omega), mul_add, add_mul, mul_smul_comm, mul_smul_comm,
      mul_one, smul_mul_assoc]
    abel
  rw [e0, MarkedColumn.htpy, crossAB, neg_mul, ← mul_assoc _ (idA P X T (m + 1))]
  have hb : idB P X T (m + 1) * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m))) *
      idA P X T (m + 1) =
      idB P X T (m + 1) * (T 0 * (T 1 * (linProd a b X (X 0) 3 m * upRun T 2 m))) := by
    have h' := h.htpy_mul_idA (p := m + 1) hn
    rwa [MarkedColumn.htpy, neg_mul, neg_inj] at h'
  rw [hb, idB, mul_assoc (P 1 * _), mul_assoc (P 1), mul_assoc (P 1), idem_mul_congr hc0.eq
      (e2.trans e5)]
  simp only [mul_assoc] at e3 ⊢
  rw [idem_mul_congr hc0.eq e3, mul_sub (blockIdem X T 2 (m + 1)), mul_sub (P 1), mul_smul_comm,
    mul_smul_comm, e4, smul_smul, pow_succ', neg_mul, neg_smul]
  abel

/-- The homotopy followed by the projection vanishes. -/
theorem htpy_mul_projA (hn : p + 2 ≤ n) : htpy a b P X T p * projA P X T p = 0 := by
  obtain _ | m := p
  · simp [MarkedColumn.htpy]
  have hF : Commute (T 1) (linProd a b X (X 0) 3 m) :=
    commute_linProd (h.cross_dot 1 0 (by omega) (by omega) (by omega) (by omega))
      fun e h1 h2 => h.cross_dot 1 e (by omega) (by omega) (by omega) (by omega)
  have hd : ∀ e, e < n → Commute (P 0) (X e) := fun e he => h.dot_idem 0 e (by omega) he
  have hFP : Commute (P 0) (linProd a b X (X 0) 3 m) :=
    commute_linProd (hd 0 (by omega)) fun e _ he => hd e (by omega)
  have e1 : P 0 * (T 1 * (linProd a b X (X 0) 3 m * (upRun T 2 m * upRun T 1 (m + 1)))) = 0 := by
    have hT1 : Commute (P 0) (T 1) :=
      h.cross_idem 0 1 (by omega) (by omega) (by omega) (by omega)
    have hz : Commute (P 0) (T 1 * linProd a b X (X 0) 3 m) := hT1.mul_right hFP
    have s := idem_mul_congr hz.eq (h.upRun_mul_upRun (j := 0) (lo := 1) (m := m + 1) (r := m)
      (by omega) (by omega) (by omega) (by omega))
    simp only [mul_assoc] at s
    rw [s, upRun_succ' T 1 m]
    simp only [mul_assoc, hF.symm.left_comm]
    rw [← mul_assoc (T 1) (T 1), ← mul_assoc,
      h.cross_sq 0 1 (by omega) (by omega) (by omega) (by omega), zero_mul]
  have hc0 := h.commute_idem_block (j := 1) (lo := 2) (N := m + 1) (by omega) (by omega) (by omega)
  rw [projA, ← mul_assoc, h.htpy_mul_idA hn, MarkedColumn.htpy, neg_mul, neg_eq_zero, idB,
    mul_assoc (P 1 * _)]
  simp only [mul_assoc]
  rw [← mul_assoc (P 1), hc0.eq, mul_assoc, ← mul_assoc (P 1), h.cross_idem_hi 0 (by omega),
    mul_assoc, e1, mul_zero, mul_zero]

/-- The merge of one more strand on `j i i^(p)` ends in the idempotent of its target. -/
theorem idA_mul_downRun_mul_idA (hn : p + 3 ≤ n) :
    idA P X T p * downRun T 2 p * idA P X T (p + 1) = idA P X T p * downRun T 2 p := by
  have hz : Commute (P 0) (downRun T 2 p) :=
    h.commute_idem (downRun_mem X 2 p) (by omega) (by omega) (by omega)
  have hc0 := h.commute_idem_block (j := 0) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  rw [idA, idA, mul_assoc (P 0)]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz.eq) fun c hc hc' => ?_
  rw [mul_assoc, mul_assoc]
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hD : Commute (P 0) (downRun T 3 m) :=
      h.commute_idem (downRun_mem X 3 m) (by omega) (by omega) (by omega)
    rw [downRun_succ', mul_assoc (downRun T 3 m), ← mul_assoc _ (downRun T 3 m),
      ← mul_assoc (P 0), (hc0.mul_right hD).eq, mul_assoc,
      h.cross_sq 0 2 (by omega) (by omega) (by omega) (by omega), mul_zero]
  · obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    rw [idem_mul_congr hc0.eq (h.cross_mul_downRun (j := 0) (lo := 2) (m := p) (c := c) (by omega)
        (by omega) (by omega) (by omega) (by omega)).symm, ← mul_assoc (P 0),
      h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- The merge of one more strand on `i j i^(p)` ends in the idempotent of its target. -/
theorem idB_mul_downRun_mul_idB (hn : p + 3 ≤ n) :
    idB P X T p * downRun T 2 p * idB P X T (p + 1) = idB P X T p * downRun T 2 p := by
  have hz : Commute (P 1) (downRun T 2 p) :=
    h.commute_idem (downRun_mem X 2 p) (by omega) (by omega) (by omega)
  have hc0 := h.commute_idem_block (j := 1) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  rw [idB, idB, mul_assoc (P 1)]
  refine h.mul_idem_block (by omega) (by omega) (by omega) (by omega)
    (idem_mul_mul_idem hc0 hz.eq) fun c hc hc' => ?_
  rw [mul_assoc, mul_assoc]
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hD : Commute (P 1) (downRun T 3 m) :=
      h.commute_idem (downRun_mem X 3 m) (by omega) (by omega) (by omega)
    rw [downRun_succ', mul_assoc (downRun T 3 m), ← mul_assoc _ (downRun T 3 m),
      ← mul_assoc (P 1), (hc0.mul_right hD).eq, mul_assoc,
      h.cross_sq 1 2 (by omega) (by omega) (by omega) (by omega), mul_zero]
  · obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    rw [idem_mul_congr hc0.eq (h.cross_mul_downRun (j := 1) (lo := 2) (m := p) (c := c) (by omega)
        (by omega) (by omega) (by omega) (by omega)).symm, ← mul_assoc (P 1),
      h.idem_block_mul_cross (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- The projection to `j i^(p+1)` commutes with the merges of one more strand. -/
theorem idA_mul_downRun_mul_projA (hn : p + 3 ≤ n) :
    idA P X T p * downRun T 2 p * projA P X T (p + 1) =
      projA P X T p * downRun T 1 (p + 1) := by
  have hc0 := h.commute_idem_block (j := 0) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  have e1 : P 0 * (downRun T 2 p * upRun T 1 (p + 1)) =
      P 0 * (upRun T 1 p * downRun T 1 (p + 1)) := by
    rw [h.downRun_mul_upRun_shift (lo := 1) (by omega) (Nat.lt_succ_self p) (by omega) (by omega),
      upRun_succ, downRun_succ, mul_assoc]
  rw [projA, ← mul_assoc, h.idA_mul_downRun_mul_idA hn, projA, idA]
  simp only [mul_assoc]
  rw [idem_mul_congr hc0.eq e1]

end IsLinearMarked

end FoamCat
