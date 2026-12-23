/-
The column of the half slide for the idempotents crossing-then-staircase.
-/
import Canon.Lemmas.FoamCategories.Invariance.MarkedColumn

/-!
# The column of the half slide in the idempotents of the divided powers

The column of `Canon.Lemmas.FoamCategories.Invariance.MarkedColumn` cuts blocks by the idempotents
staircase-then-crossing; the divided powers of the 2-category are cut by crossing-then-staircase.
An element `x` between two idempotents of the first kind gives `FoamCat.cornerMap`, the crossing
of the source block, `x`, and the staircase of the target block, and this respects products
(`FoamCat.IsLinearMarked.cornerMap_mul`).  So the contraction of a column holds for the
idempotents `FoamCat.kIdem` (`FoamCat.IsLinearMarked.inclA_projA_corner` and its companions), and
the projections commute with the merges of one more strand.

## Main definitions

* `FoamCat.kIdem`, `FoamCat.cornerMap`, `FoamCat.MergedColumn`.
-/

namespace FoamCat

open KLRAlgebra MarkedColumn

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {a b : k} {P X T : ℕ → A}
  {n p : ℕ}

section Defs

variable (P X T)

/-- The idempotent of a sequence times the crossing and the staircase of a block. -/
def kIdem (j lo N : ℕ) : A :=
  P j * (nilLong (fun c => T (lo + c)) N * nilStair (fun c => X (lo + c)) N)

/-- An element with the crossing of a source block before it and the staircase of a target block
after it. -/
def cornerMap (lo N lo' N' : ℕ) (x : A) : A :=
  nilLong (fun c => T (lo + c)) N * x * nilStair (fun c => X (lo' + c)) N'

end Defs

/-- The corner map respects multiples. -/
theorem cornerMap_smul (lo N lo' N' : ℕ) (r : k) (x : A) :
    cornerMap X T lo N lo' N' (r • x) = r • cornerMap X T lo N lo' N' x := by
  rw [cornerMap, cornerMap, mul_smul_comm, smul_mul_assoc]

/-- The corner map respects sums. -/
theorem cornerMap_add (lo N lo' N' : ℕ) (x y : A) :
    cornerMap X T lo N lo' N' (x + y) =
      cornerMap X T lo N lo' N' x + cornerMap X T lo N lo' N' y := by
  rw [cornerMap, cornerMap, cornerMap, mul_add, add_mul]

namespace IsLinearMarked

variable (h : IsLinearMarked a b P X T n)

include h

/-- The idempotent staircase-then-crossing of a block, cut by a sequence, goes to the idempotent
crossing-then-staircase. -/
theorem cornerMap_idem {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n) (hjb : j < lo ∨ lo + N ≤ j) :
    cornerMap X T lo N lo N (P j * blockIdem X T lo N) = kIdem P X T j lo N := by
  have hL : Commute (P j) (nilLong (fun c => T (lo + c)) N) :=
    h.commute_idem (nilLong_shift_mem lo N) hN hj hjb
  have h1 := (h.isNilHeckeAt hj hN hjb).long_mul_stair_mul_long (m := N) le_rfl
  rw [cornerMap, kIdem, blockIdem]
  simp only [← mul_assoc]
  rw [← hL.eq]
  have h2 := congrArg (· * nilStair (fun c => X (lo + c)) N) h1
  simp only [mul_assoc] at h2 ⊢
  exact h2

/-- An element fixed on its right by the idempotent of a block at a sequence is fixed by the
idempotent of the block. -/
theorem mul_blockIdem_of_fixed {j lo N : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) {x : A} (hx : x * (P j * blockIdem X T lo N) = x) :
    x * blockIdem X T lo N = x := by
  have hc := h.commute_idem_block hj hN hjb
  calc x * blockIdem X T lo N
      = x * (P j * (blockIdem X T lo N * blockIdem X T lo N)) := by
        conv_lhs => rw [← hx]
        simp only [mul_assoc]
    _ = x := by rw [h.idem_mul_blockIdem_mul_self hj hN hjb, hx]

/-- The corner map respects products through an idempotent that fixes the first factor. -/
theorem cornerMap_mul {j lo N lo₀ N₀ lo₁ N₁ : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) {x : A} (hx : x * (P j * blockIdem X T lo N) = x) (y : A) :
    cornerMap X T lo₀ N₀ lo N x * cornerMap X T lo N lo₁ N₁ y =
      cornerMap X T lo₀ N₀ lo₁ N₁ (x * y) := by
  have e := h.mul_blockIdem_of_fixed hj hN hjb hx
  rw [blockIdem, ← mul_assoc] at e
  simp only [cornerMap, ← mul_assoc]
  simp only [mul_assoc (nilLong (fun c => T (lo₀ + c)) N₀)]
  rw [e]

/-- The idempotent absorbs the corner map of an element that it fixes on the left. -/
theorem kIdem_mul_cornerMap {j lo N lo₁ N₁ : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) {x : A} (hx : P j * blockIdem X T lo N * x = x) :
    kIdem P X T j lo N * cornerMap X T lo N lo₁ N₁ x = cornerMap X T lo N lo₁ N₁ x := by
  rw [← h.cornerMap_idem hj hN hjb, h.cornerMap_mul hj hN hjb ?_, hx]
  rw [mul_assoc, ← mul_assoc (blockIdem X T lo N), ← (h.commute_idem_block hj hN hjb).eq,
    mul_assoc, ← mul_assoc, h.idem j hj, h.idem_mul_blockIdem_mul_self hj hN hjb]

/-- The idempotent absorbs the corner map of an element that it fixes on the right. -/
theorem cornerMap_mul_kIdem {j lo N lo₀ N₀ : ℕ} (hj : j < n) (hN : lo + N ≤ n)
    (hjb : j < lo ∨ lo + N ≤ j) {x : A} (hx : x * (P j * blockIdem X T lo N) = x) :
    cornerMap X T lo₀ N₀ lo N x * kIdem P X T j lo N = cornerMap X T lo₀ N₀ lo N x := by
  rw [← h.cornerMap_idem hj hN hjb, h.cornerMap_mul hj hN hjb hx, hx]

end IsLinearMarked

/-- The maps of the column between the idempotents crossing-then-staircase on `p + 2` strands. -/
structure MergedColumn (A : Type*) where
  /-- the crossing -/
  cross : A
  /-- the thick crossing -/
  low : A
  /-- the projection of `j i i^(p)` -/
  projA : A
  /-- the projection of `i j i^(p)` -/
  projB : A
  /-- the inclusion of `j i^(p+1)` -/
  inclA : A
  /-- the inclusion of `i^(p+1) j` -/
  inclB : A
  /-- the homotopy -/
  back : A

variable (b P X T) in
/-- The column between the idempotents crossing-then-staircase, normalised by the unit `-a`. -/
def cornerColumn (u : kˣ) (p : ℕ) : MergedColumn A where
  cross := cornerMap X T 2 p 2 p (crossAB P X T p)
  low := cornerMap X T 1 (p + 1) 0 (p + 1) (crossLW P X T p)
  projA := cornerMap X T 2 p 1 (p + 1) (projA P X T p)
  projB := cornerMap X T 2 p 0 (p + 1) (projB P X T p)
  inclA := ((u⁻¹ ^ p : kˣ) : k) • cornerMap X T 1 (p + 1) 2 p (inclA (-(u : k)) b P X T p)
  inclB := ((u⁻¹ ^ p : kˣ) : k) • cornerMap X T 0 (p + 1) 2 p (inclB P X T p)
  back := ((u⁻¹ ^ p : kˣ) : k) • cornerMap X T 2 p 2 p (htpy (-(u : k)) b P X T p)

/-- An element that is a product with an idempotent on its left is fixed by it on the left. -/
theorem mul_eq_self_of_idem {e : A} (he : e * e = e) (z : A) : e * (e * z) = e * z := by
  rw [← mul_assoc, he]

namespace IsLinearMarked

variable {u : kˣ} (h : IsLinearMarked (-(u : k)) b P X T n) (hn : p + 2 ≤ n)

include h hn

/-- The projection after the inclusion at `j i^(p+1)`. -/
theorem inclA_projA_corner :
    (cornerColumn b P X T u p).inclA * (cornerColumn b P X T u p).projA =
      kIdem P X T 0 1 (p + 1) := by
  simp only [cornerColumn, smul_mul_assoc]
  rw [h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.inclA_mul_idA hn),
    h.inclA_mul_projA hn, neg_neg, cornerMap_smul, idL,
    h.cornerMap_idem (by omega) (by omega) (by omega), smul_smul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul]

/-- The projection after the inclusion at `i^(p+1) j`. -/
theorem inclB_projB_corner :
    (cornerColumn b P X T u p).inclB * (cornerColumn b P X T u p).projB =
      kIdem P X T (p + 1) 0 (p + 1) := by
  simp only [cornerColumn, smul_mul_assoc]
  rw [h.cornerMap_mul (j := 1) (by omega) (by omega) (by omega) (h.inclB_mul_idB hn),
    h.inclB_mul_projB hn, neg_neg, cornerMap_smul, idW,
    h.cornerMap_idem (by omega) (by omega) (by omega), smul_smul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul]

/-- The homotopy followed by the projection. -/
theorem back_projA_corner :
    (cornerColumn b P X T u p).back * (cornerColumn b P X T u p).projA = 0 := by
  simp only [cornerColumn, smul_mul_assoc]
  rw [h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.htpy_mul_idA hn),
    h.htpy_mul_projA hn]
  simp [cornerMap]

/-- The square of the crossings and the projections. -/
theorem cross_projB_corner :
    (cornerColumn b P X T u p).cross * (cornerColumn b P X T u p).projB =
      (cornerColumn b P X T u p).projA * (cornerColumn b P X T u p).low := by
  simp only [cornerColumn]
  rw [h.cornerMap_mul (j := 1) (by omega) (by omega) (by omega) (h.crossAB_mul_idB hn),
    h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.projA_mul_idL hn),
    h.crossAB_mul_projB hn]

/-- The square of the crossings and the inclusions. -/
theorem inclA_cross_corner :
    (cornerColumn b P X T u p).inclA * (cornerColumn b P X T u p).cross =
      (cornerColumn b P X T u p).low * (cornerColumn b P X T u p).inclB := by
  simp only [cornerColumn, smul_mul_assoc, mul_smul_comm]
  rw [h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.inclA_mul_idA hn),
    h.cornerMap_mul (j := p + 1) (by omega) (by omega) (by omega) (h.crossLW_mul_idW hn),
    h.crossLW_mul_inclB hn]

/-- The decomposition of `j i i^(p)`. -/
theorem totalA_corner :
    (cornerColumn b P X T u p).projA * (cornerColumn b P X T u p).inclA +
        (cornerColumn b P X T u p).cross * (cornerColumn b P X T u p).back =
      kIdem P X T 0 2 p := by
  simp only [cornerColumn, mul_smul_comm]
  rw [h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.projA_mul_idL hn),
    h.cornerMap_mul (j := 1) (by omega) (by omega) (by omega) (h.crossAB_mul_idB hn), ← smul_add,
    ← cornerMap_add, h.projA_mul_inclA_add hn, neg_neg, cornerMap_smul, idA,
    h.cornerMap_idem (by omega) (by omega) (by omega), smul_smul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul]

/-- The decomposition of `i j i^(p)`. -/
theorem totalB_corner :
    (cornerColumn b P X T u p).projB * (cornerColumn b P X T u p).inclB +
        (cornerColumn b P X T u p).back * (cornerColumn b P X T u p).cross =
      kIdem P X T 1 2 p := by
  simp only [cornerColumn, smul_mul_assoc, mul_smul_comm]
  rw [h.cornerMap_mul (j := p + 1) (by omega) (by omega) (by omega) (h.projB_mul_idW hn),
    h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.htpy_mul_idA hn), ← smul_add,
    ← cornerMap_add, h.projB_mul_inclB_add hn, neg_neg, cornerMap_smul, idB,
    h.cornerMap_idem (by omega) (by omega) (by omega), smul_smul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul]

omit hn in
/-- Two idempotents of neighbouring sizes multiply to the corner map of a merge. -/
theorem kIdem_mul_kIdem_succ {j lo N : ℕ} (hj : j < n) (hN : lo + N + 1 ≤ n)
    (hjb : j < lo ∨ lo + N + 1 ≤ j) :
    kIdem P X T j lo N * kIdem P X T j lo (N + 1) =
      cornerMap X T lo N lo (N + 1) (P j * blockIdem X T lo N * downRun T lo N) := by
  have hL : Commute (P j) (nilLong (fun c => T (lo + c)) N) :=
    h.commute_idem (nilLong_shift_mem lo N) (by omega) hj (by omega)
  have hS : Commute (P j) (nilStair (fun c => X (lo + c)) N) :=
    h.commute_idem (nilStair_shift_mem lo N) (by omega) hj (by omega)
  have e : nilLong (fun c => T (lo + c)) (N + 1) =
      nilLong (fun c => T (lo + c)) N * downRun T lo N := nilLong_succ _ N
  rw [kIdem, kIdem, e, cornerMap, blockIdem]
  simp only [← mul_assoc, ← hL.eq]
  simp only [mul_assoc]
  rw [← hS.left_comm, ← hL.left_comm, ← mul_assoc (P j) (P j), h.idem j hj]

omit hn in
/-- The projection to `j i^(p+1)` commutes with the merges of one more strand. -/
theorem merge_projA_corner (hn : p + 3 ≤ n) :
    kIdem P X T 0 2 p * kIdem P X T 0 2 (p + 1) * (cornerColumn b P X T u (p + 1)).projA =
      (cornerColumn b P X T u p).projA * (kIdem P X T 0 1 (p + 1) * kIdem P X T 0 1 (p + 2)) := by
  simp only [cornerColumn]
  rw [h.kIdem_mul_kIdem_succ (by omega) (by omega) (by omega),
    h.kIdem_mul_kIdem_succ (lo := 1) (N := p + 1) (by omega) (by omega) (by omega),
    h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega),
    h.cornerMap_mul (j := 0) (by omega) (by omega) (by omega) (h.projA_mul_idL (by omega)),
    ← mul_assoc (projA P X T p)]
  · congr 1
    rw [show P 0 * blockIdem X T 1 (p + 1) = idL P X T p from rfl, h.projA_mul_idL (by omega)]
    exact h.idA_mul_downRun_mul_projA hn
  · exact h.idA_mul_downRun_mul_idA hn

omit hn in
/-- On `i^(p+1) j` the merge of one more strand is the new strand crossing the marked one, then
the merge. -/
theorem kIdem_mul_cross_mul_kIdem (hn : p + 3 ≤ n) :
    kIdem P X T (p + 1) 0 (p + 1) * T (p + 1) * kIdem P X T (p + 2) 0 (p + 2) =
      cornerMap X T 0 (p + 1) 0 (p + 2) (idW P X T p * (T (p + 1) * downRun T 0 (p + 1))) := by
  have hL : Commute (P (p + 1)) (nilLong (fun c => T (0 + c)) (p + 1)) :=
    h.commute_idem (nilLong_shift_mem 0 (p + 1)) (by omega) (by omega) (by omega)
  have hS : Commute (P (p + 1)) (nilStair (fun c => X (0 + c)) (p + 1)) :=
    h.commute_idem (nilStair_shift_mem 0 (p + 1)) (by omega) (by omega) (by omega)
  have hTL : Commute (T (p + 1)) (nilLong (fun c => T (0 + c)) (p + 1)) :=
    (h.commute_block (nilLong_shift_mem 0 (p + 1))
      (cross_mem_blockRing le_rfl (Nat.lt_succ_self _)) (by omega) (by omega)).symm
  have e : nilLong (fun c => T (0 + c)) (p + 2) =
      nilLong (fun c => T (0 + c)) (p + 1) * downRun T 0 (p + 1) := nilLong_succ _ (p + 1)
  have hT : T (p + 1) * P (p + 2) = P (p + 1) * T (p + 1) :=
    (h.cross_idem_lo (p + 1) (by omega)).symm
  rw [kIdem, kIdem, e, cornerMap, idW, blockIdem]
  simp only [← mul_assoc, ← hL.eq]
  simp only [mul_assoc]
  rw [← mul_assoc (T (p + 1)) (P (p + 2)), hT, mul_assoc, ← hS.left_comm, ← hL.left_comm,
    ← mul_assoc (P (p + 1)) (P (p + 1)), h.idem (p + 1) (by omega), hTL.left_comm]

omit hn in
/-- The projection to `i^(p+1) j` carries the merge of one more strand to the merge after the
crossing. -/
theorem idB_mul_downRun_mul_projB (hn : p + 3 ≤ n) :
    idB P X T p * downRun T 2 p * MarkedColumn.projB P X T (p + 1) =
      MarkedColumn.projB P X T p * (T (p + 1) * downRun T 0 (p + 1)) := by
  have hc0 := h.commute_idem_block (j := 1) (lo := 2) (N := p) (by omega) (by omega) (by omega)
  have hzU : P 1 * upRun T 1 p = upRun T 1 p * P (p + 1) := by
    rw [add_comm p 1, h.idem_mul_upRun (by omega)]
  have hzT : P (p + 1) * T (p + 1) = T (p + 1) * P (p + 2) :=
    h.cross_idem_lo (p + 1) (by omega)
  have hT : Commute (upRun T 0 p) (T (p + 1)) :=
    h.commute_block (upRun_mem X 0 p) (cross_mem_blockRing le_rfl (Nat.lt_succ_self _))
      (by omega) (by omega)
  have s1 : P (p + 2) * (downRun T 1 p * upRun T 0 (p + 1)) =
      P (p + 2) * (upRun T 0 (p + 1) * downRun T 0 p) :=
    h.downRun_mul_upRun_shift (lo := 0) (by omega) (Nat.lt_succ_self p) (by omega) (by omega)
  have e1 : P 1 * (downRun T 2 p * (upRun T 1 (p + 1) * upRun T 0 (p + 1))) =
      P 1 * (upRun T 1 p * (upRun T 0 p * (T (p + 1) * downRun T 0 (p + 1)))) := by
    calc P 1 * (downRun T 2 p * (upRun T 1 (p + 1) * upRun T 0 (p + 1)))
        = P 1 * (downRun T 2 p * upRun T 1 (p + 1)) * upRun T 0 (p + 1) := by
          simp only [mul_assoc]
      _ = P 1 * (upRun T 1 p * (T (p + 1) * (downRun T 1 p * upRun T 0 (p + 1)))) := by
          rw [h.downRun_mul_upRun_shift (lo := 1) (by omega) (Nat.lt_succ_self p) (Or.inl rfl)
            (by omega), upRun_succ, add_comm 1 p]
          simp only [mul_assoc]
      _ = P 1 * (upRun T 1 p * (T (p + 1) * (upRun T 0 (p + 1) * downRun T 0 p))) := by
          rw [idem_mul_congr hzU (idem_mul_congr hzT s1)]
      _ = P 1 * (upRun T 1 p * (upRun T 0 p * (T (p + 1) * downRun T 0 (p + 1)))) := by
          rw [upRun_succ, downRun_succ, zero_add]
          simp only [mul_assoc, hT.symm.left_comm]
  rw [MarkedColumn.projB, ← mul_assoc (idB P X T p * downRun T 2 p),
    h.idB_mul_downRun_mul_idB hn, MarkedColumn.projB, idB]
  simp only [mul_assoc]
  rw [idem_mul_congr hc0.eq e1]

omit hn in
/-- The projection to `i^(p+1) j` commutes with the merges of one more strand. -/
theorem merge_projB_corner (hn : p + 3 ≤ n) :
    kIdem P X T 1 2 p * kIdem P X T 1 2 (p + 1) * (cornerColumn b P X T u (p + 1)).projB =
      (cornerColumn b P X T u p).projB *
        (kIdem P X T (p + 1) 0 (p + 1) * T (p + 1) * kIdem P X T (p + 2) 0 (p + 2)) := by
  simp only [cornerColumn]
  rw [h.kIdem_mul_kIdem_succ (by omega) (by omega) (by omega), h.kIdem_mul_cross_mul_kIdem hn,
    h.cornerMap_mul (j := 1) (by omega) (by omega) (by omega),
    h.cornerMap_mul (j := p + 1) (by omega) (by omega) (by omega) (h.projB_mul_idW (by omega)),
    ← mul_assoc (MarkedColumn.projB P X T p) (idW P X T p), h.projB_mul_idW (by omega)]
  · exact congrArg _ (h.idB_mul_downRun_mul_projB hn)
  · exact h.idB_mul_downRun_mul_idB hn

end IsLinearMarked

end FoamCat
