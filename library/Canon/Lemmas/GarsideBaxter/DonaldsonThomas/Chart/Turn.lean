/-
The normal form of the turn from one side of a triangle to the next.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass

/-!
# Turning in a triangle

The frame of the side from the second to the third flag of a generic triple is, up to a scalar, the
table of forms of the vertex ratios with its rows reversed and with alternating signs, times the
frame of the first side.  Followed by a crossing it is upper triangular, and neighbouring diagonal
entries differ by the product of the coordinates of one level at the second flag.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.turnMatrix`,
  `GarsideBaxter.DonaldsonThomas.frameMatrix_rotateFrames`: the turn.
* `GarsideBaxter.DonaldsonThomas.exists_turn_mul_crossMatrix`: a step round the second flag.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The matrix of the turn from the first side of a triangle to the next one. -/
def turnMatrix (ρ : ℕ → ℕ → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (-1) ^ (i : ℕ) * edgeMatrix ρ i.rev j

/-- The forms at the left edge of a table that starts with ones start with a one. -/
theorem tableRow_zero_first {ρ : ℕ → ℕ → K} (h0 : ∀ c, ρ 0 c = 1) (c : ℕ) (hm : 0 < m) :
    tableRow ρ c 0 (⟨0, hm⟩ : Fin m) = 1 := by
  induction c with
  | zero => simp [tableRow]
  | succ c ih =>
    simp only [tableRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h0, one_mul, zero_add, ih]
    rw [tableRow_eq_zero (Or.inl Nat.zero_lt_one), add_zero]

/-- **The turn to the next side.** -/
theorem frameMatrix_rotateFrames {g : Fin 3 → Matrix (Fin m) (Fin m) K} (hg : IsGenericFrames g)
    (hm : 0 < m) : ∃ κ : K, κ ≠ 0 ∧ frameMatrix (rotateFrames g) =
      κ • (turnMatrix (tableFactor m (frameVertexRatio g)) * frameMatrix g) := by
  obtain ⟨κ₀, hκ₀, hv⟩ := frameMatrix_mulVec_first hg hm
  refine ⟨κ₀⁻¹, inv_ne_zero hκ₀, funext fun i => ?_⟩
  set ρ := tableFactor m (frameVertexRatio g)
  set w : Fin m → K := tableRow ρ (m - 1 - i) 0
  have hw : edgeMatrix ρ i.rev = w := by
    show tableRow ρ (i.rev : ℕ) 0 = _
    rw [show (i.rev : ℕ) = m - 1 - i by rw [Fin.val_rev]; omega]
  obtain ⟨k, hk⟩ : ∃ k : K,
      frameMatrix (rotateFrames g) i = k • (w ᵥ* frameMatrix g) := by
    obtain ⟨κ, -, hκ⟩ := frameRow_eq_tableRow hg (c := m - 1 - i) (by omega)
    have e := hκ 0 (by omega)
    rw [show m - 1 - 0 - (m - 1 - i) = (i : ℕ) by omega] at e
    refine ⟨(-1) ^ (i : ℕ) / frameMinor (rotateFrames g) i (m - 1 - i) 1 *
      (frameMinor g 0 i (m - 1 - i + 1) * κ), ?_⟩
    rw [mul_smul _ (frameMinor g 0 i _ * κ), mul_smul (frameMinor g 0 i _) κ, ← e]
    rw [frameRow.eq_def g 0, smul_smul (frameMinor g 0 i _), pow_zero,
      mul_one_div_cancel (hg _ _ _ (by omega)), one_smul]
    show frameRow (rotateFrames g) i (m - 1 - i) 0 = _
    rw [frameRow]
    congr 1
  have e : k * κ₀ = (-1) ^ (i : ℕ) := by
    have h1 : frameMatrix (rotateFrames g) i ⬝ᵥ colVec (g 0) 0 = (-1) ^ (i : ℕ) := by
      show frameRow (rotateFrames g) i (m - 1 - i) 0 ⬝ᵥ _ = _
      rw [frameRow_dotProduct _ (by omega)]
      have hne := hg.rotate i (m - 1 - i) 1 (by omega)
      have hd : frameMinor (rotateFrames g) i (m - 1 - i) (0 + 1) =
          rowsDet (prefixCols (rotateFrames g 0) i ++ (prefixCols (rotateFrames g 1) (m - 1 - i) ++
            (prefixCols (rotateFrames g 2) 0 ++ [colVec (g 0) 0]))) := by
        simp [frameMinor, prefixCols_succ, rotateFrames_two]
      rw [← hd, div_mul_cancel₀ _ hne]
    rw [hk, smul_dotProduct, ← dotProduct_mulVec, hv, dotProduct_single, smul_eq_mul,
      show w ⟨0, hm⟩ = 1 from tableRow_zero_first (tableFactor_zero _) _ hm, one_mul] at h1
    exact h1
  rw [hk]
  show _ = κ₀⁻¹ • ((turnMatrix ρ : Matrix (Fin m) (Fin m) K) * frameMatrix g) i
  rw [Matrix.mul_apply_eq_vecMul,
    show turnMatrix ρ i = ((-1 : K) ^ (i : ℕ)) • w from funext fun j => by
      simp [turnMatrix, hw],
    smul_vecMul, smul_smul, ← e]
  congr 1
  field_simp

/-- The product of the values of a function of the triples with weight `n` at the corner `j`. -/
def levelProduct {R : Type*} [CommMonoid R] (r : TripleIndex m → R) (j : Fin 3) (n : ℕ) : R :=
  ∏ a ∈ Finset.univ.filter (fun a : TripleIndex m => a.1 j = n), r a

/-- A product along a level of nonzero values is not zero. -/
theorem levelProduct_ne_zero {r : TripleIndex m → K} (hr : ∀ a, r a ≠ 0) (j : Fin 3) (n : ℕ) :
    levelProduct r j n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => hr a

/-- The product over a level at the second corner along its weights at the first one. -/
theorem levelProduct_one_eq_prod (r : ℕ → ℕ → ℕ → K) {c n : ℕ} (hn : 0 < n)
    (h : c + n + 1 = m) :
    levelProduct (fun a : TripleIndex m => r (a.1 0) (a.1 1) (a.1 2)) 1 n =
      ∏ t ∈ Finset.range c, r (t + 1) n (c - t) := by
  have hmem : ∀ t < c, ![t + 1, n, c - t] ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := fun t ht => by
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    refine ⟨by simp; omega, fun i => ?_⟩
    fin_cases i <;> simp <;> omega
  symm
  refine Finset.prod_bij (fun t ht => ⟨_, hmem t (Finset.mem_range.1 ht)⟩)
    (fun t _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) (fun t _ t' _ e => ?_)
    (fun a ha => ?_) fun t _ => rfl
  · simpa using congrFun (Subtype.ext_iff.1 e) 0
  · obtain ⟨a, hsum⟩ := a
    have ha1 : a 1 = n := (Finset.mem_filter.1 ha).2
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 hsum
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
    have h0 := hpos 0
    have h2 := hpos 2
    refine ⟨a 0 - 1, Finset.mem_range.2 (by omega), Subtype.ext (funext fun i => ?_)⟩
    fin_cases i <;> simp <;> omega

/-- The last entry of a form at the left edge of a table. -/
theorem tableRow_last (ρ : ℕ → ℕ → K) {c a : ℕ} (h : a + c < m) :
    tableRow ρ c a (⟨a + c, h⟩ : Fin m) = ∏ t ∈ Finset.range c, ρ (a + t) (c - 1 - t) := by
  induction c generalizing a with
  | zero => simp [tableRow]
  | succ c ih =>
    simp only [tableRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [tableRow_eq_zero (a := a) (c := c) (Or.inr (by simp only; omega)), zero_add,
      show (⟨a + (c + 1), h⟩ : Fin m) = ⟨a + 1 + c, by omega⟩ from Fin.ext (by simp only; omega),
      ih (by omega), Finset.prod_range_succ', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1 <;> omega

/-- Neighbouring forms at the left edge differ in their last entry by a level product. -/
theorem tableRow_last_succ {r : ℕ → ℕ → ℕ → K} {c n : ℕ} (hn : 0 < n) (h : c + n + 1 = m)
    (hr : ∀ a b e, a + b + e + 3 = m → r (a + 1) (b + 1) (e + 1) ≠ 0) :
    tableRow (tableFactor m r) c 0 (⟨c, by omega⟩ : Fin m) =
      tableRow (tableFactor m r) (c + 1) 0 (⟨c + 1, by omega⟩ : Fin m) *
        levelProduct (fun a : TripleIndex m => r (a.1 0) (a.1 1) (a.1 2)) 1 n := by
  have e1 := tableRow_last (tableFactor m r) (a := 0) (c := c) (m := m) (by omega)
  have e2 := tableRow_last (tableFactor m r) (a := 0) (c := c + 1) (m := m) (by omega)
  simp only [Nat.zero_add] at e1 e2
  rw [e1, e2, levelProduct_one_eq_prod r hn h, Finset.prod_range_succ', tableFactor_zero, mul_one,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  have hne := hr t (n - 1) (c - 1 - t) (by omega)
  simp only [tableFactor, Finset.prod_range_succ, mul_inv]
  rw [show c + 1 - 1 - (t + 1) = c - 1 - t by omega, show c - t = c - 1 - t + 1 by omega,
    show m - 2 - (c - 1 - t) - t = n by omega]
  rw [show n - 1 + 1 = n by omega] at hne
  field_simp

/-- The diagonal of a step round a flag: a crossing with the edge functions `ξ`, then a turn at the
corner `j` of a triangle with the vertex functions `r`. -/
def stepDiagonal {R : Type*} [CommMonoid R] (r : TripleIndex m → R) (ξ : ℕ → R) (j : Fin 3)
    (i : Fin m) : R :=
  ∏ n ∈ Finset.range (i : ℕ), ξ (n + 1) * levelProduct r j (n + 1)

/-- **A turn after a crossing is upper triangular**, with the diagonal of the levels. -/
theorem exists_turn_mul_crossMatrix {r : ℕ → ℕ → ℕ → K}
    (hr : ∀ a b c, a + b + c + 3 = m → r (a + 1) (b + 1) (c + 1) ≠ 0) (ξ : ℕ → K) (hm : 0 < m) :
    ∃ c : K, c ≠ 0 ∧
      ((turnMatrix (tableFactor m r) : Matrix (Fin m) (Fin m) K) *
        crossMatrix ξ).IsUpperTriangular ∧
      ∀ i : Fin m, ((turnMatrix (tableFactor m r) : Matrix (Fin m) (Fin m) K) *
        (crossMatrix ξ : Matrix (Fin m) (Fin m) K)) i i =
          c * stepDiagonal (fun a => r (a.1 0) (a.1 1) (a.1 2)) ξ 1 i := by
  set ρ := tableFactor m r
  set Ξ : ℕ → K := fun n => ∏ k ∈ Finset.range n, ξ (k + 1)
  have happ : ∀ i j : Fin m, ((turnMatrix ρ : Matrix (Fin m) (Fin m) K) *
      (crossMatrix ξ : Matrix (Fin m) (Fin m) K)) i j =
      (-1) ^ (i : ℕ) * tableRow ρ (i.rev : ℕ) 0 j.rev * ((-1) ^ (j.rev : ℕ) * Ξ j) := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
    · simp only [turnMatrix, crossMatrix, edgeMatrix, of_apply, Fin.rev_rev, if_true, Ξ]
    · intro k _ hk
      rw [crossMatrix, of_apply, if_neg fun h => hk (by rw [h, Fin.rev_rev]), mul_zero]
    · simp
  have hρ : IsFullTable m ρ := isFullTable_tableFactor hr
  refine ⟨(-1) ^ (m - 1) * tableRow ρ (m - 1) 0 (⟨m - 1, by omega⟩ : Fin m), ?_, ?_, fun i => ?_⟩
  · have := tableRow_last_ne_zero hρ (a := 0) (c := m - 1) (m := m) (by omega)
    simp only [Nat.zero_add] at this
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) this
  · intro i j hji
    rw [happ, tableRow_eq_zero (Or.inr ?_), mul_zero, zero_mul]
    have : (j : ℕ) < i := hji
    simp only [Fin.val_rev]
    omega
  · have hsign : (-1 : K) ^ (i : ℕ) * (-1) ^ (i.rev : ℕ) = (-1) ^ (m - 1) := by
      rw [← pow_add, Fin.val_rev, show (i : ℕ) + (m - ((i : ℕ) + 1)) = m - 1 by omega]
    have key : ∀ n (hn : n < m),
        tableRow ρ (m - 1 - n) 0 (⟨m - 1 - n, by omega⟩ : Fin m) =
          tableRow ρ (m - 1) 0 (⟨m - 1, by omega⟩ : Fin m) * ∏ k ∈ Finset.range n,
            levelProduct (fun a : TripleIndex m => r (a.1 0) (a.1 1) (a.1 2)) 1 (k + 1) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [tableRow_last_succ (n := n + 1) (by omega) (by omega) hr, Finset.prod_range_succ,
          ← mul_assoc, ← ih (by omega)]
        congr 1
        congr 1
        · omega
        · exact Fin.ext (by simp only; omega)
    have e := key i i.2
    have hrev : i.rev = (⟨m - 1 - i, by omega⟩ : Fin m) :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [happ, ← hsign, hrev]
    simp only [stepDiagonal, Finset.prod_mul_distrib, Ξ]
    linear_combination ((-1 : K) ^ (i : ℕ) * (-1) ^ (m - 1 - (i : ℕ)) *
      ∏ k ∈ Finset.range (i : ℕ), ξ (k + 1)) * e

end GarsideBaxter.DonaldsonThomas
