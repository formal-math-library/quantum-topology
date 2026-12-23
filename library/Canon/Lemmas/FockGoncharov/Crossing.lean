/-
The change between the two frames of a side.
-/
import Canon.Lemmas.FockGoncharov.TriangleFrame

/-!
# The crossing of a side

The frames that two triangles give to their common side differ by an antidiagonal matrix, whose
entries are signed products of the edge ratios.

## Main definitions and statements

* `FockGoncharov.frameEdgeRatio`, `FockGoncharov.crossMatrix`.
* `FockGoncharov.frameMatrix_crossing`: the two frames of a side.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The edge ratio at `a` of the side from `A` to `C`, with the further vertices `D` and `T` on
the two sides. -/
def frameEdgeRatio (g : Fin 3 → Matrix (Fin m) (Fin m) K)
    (t : Matrix (Fin m) (Fin m) K) (a : ℕ) : K :=
  frameMinor g a (m - a - 1) 1 *
      rowsDet (prefixCols (g 0) (a - 1) ++ ([colVec t 0] ++ prefixCols (g 1) (m - a))) /
    (frameMinor g (a - 1) (m - a) 1 *
      rowsDet (prefixCols (g 0) a ++ ([colVec t 0] ++ prefixCols (g 1) (m - a - 1))))

/-- The antidiagonal matrix of the crossing of a side with edge ratios `x`. -/
def crossMatrix {R : Type*} [CommRing R] (x : ℕ → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if j = i.rev then (-1) ^ (i : ℕ) * ∏ k ∈ Finset.range (i.rev : ℕ), x (k + 1) else 0

/-- **The crossing of a side.** -/
theorem frameMatrix_crossing {g : Fin 3 → Matrix (Fin m) (Fin m) K}
    {t : Matrix (Fin m) (Fin m) K} (hg : IsGenericFrames g)
    (hg' : IsGenericFrames ![g 1, g 0, t]) (hm : 0 < m) :
    ∃ κ : K, κ ≠ 0 ∧ frameMatrix ![g 1, g 0, t] =
      κ • (crossMatrix (frameEdgeRatio g t) * frameMatrix g) := by
  let B : ℕ → K := fun a =>
    rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) (m - 1 - a) ++ [colVec t 0]))
  let q : ℕ → K := fun a => frameMinor g a (m - 1 - a) 1 / B a
  have hswap : ∀ (a : ℕ) (x : Fin m → K), a < m →
      rowsDet (prefixCols (g 1) (m - 1 - a) ++ (prefixCols (g 0) a ++ [x])) =
        (-1) ^ ((m - 1 - a) * a) *
          rowsDet (prefixCols (g 0) a ++ (prefixCols (g 1) (m - 1 - a) ++ [x])) := fun a x ha => by
    have h1 := rowsDet_append_comm [] (prefixCols (g 1) (m - 1 - a)) (prefixCols (g 0) a) [x]
      (by simp; omega)
    simpa using h1
  have hB : ∀ a < m, B a ≠ 0 := fun a ha h0 => by
    refine hg' (m - 1 - a) a 1 (by omega) ?_
    simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      prefixCols_succ, prefixCols_zero, List.nil_append]
    rw [hswap a _ ha]
    simp [B] at h0
    simp [h0]
  have hq : ∀ a < m, q a =
      q 0 * ((-1) ^ a * ∏ k ∈ Finset.range a, frameEdgeRatio g t (k + 1)) := by
    intro a
    induction a with
    | zero => exact fun _ => by simp
    | succ a ih =>
      intro ha
      have h1 : ∀ n b : ℕ, n + b + 1 ≤ m →
          rowsDet (prefixCols (g 0) n ++ ([colVec t 0] ++ prefixCols (g 1) b)) = (-1) ^ b *
            rowsDet (prefixCols (g 0) n ++ (prefixCols (g 1) b ++ [colVec t 0])) := fun n b h => by
        have h1 := rowsDet_move (prefixCols (g 0) n) (prefixCols (g 1) b) [] (colVec t 0)
          (by simp; omega)
        simpa using h1
      have e : frameEdgeRatio g t (a + 1) = -(q (a + 1) / q a) := by
        rw [frameEdgeRatio, Nat.add_sub_cancel, h1 _ _ (by omega), h1 _ _ (by omega)]
        simp only [q, B, show m - (a + 1) = m - 1 - (a + 1) + 1 by omega,
          show m - 1 - a = m - 1 - (a + 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]
        have := hg (a + 1) (m - 1 - (a + 1)) 1 (by omega)
        have := hg a (m - 1 - (a + 1) + 1) 1 (by omega)
        have b1 := hB (a + 1) ha
        have b2 := hB a (by omega)
        simp only [B, show m - 1 - a = m - 1 - (a + 1) + 1 by omega] at b1 b2
        have b3 : ((-1 : K) ^ (m - 1 - (a + 1))) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp
      have hqa : q a ≠ 0 := div_ne_zero (hg _ _ _ (by omega)) (hB a (by omega))
      have hq1 : q (a + 1) = -(frameEdgeRatio g t (a + 1) * q a) := by
        rw [e]
        field_simp
      rw [hq1, ih (by omega), Finset.prod_range_succ, pow_succ]
      ring
  refine ⟨q 0, div_ne_zero (hg _ _ _ (by omega)) (hB 0 hm), ?_⟩
  ext i j
  have hrev : (i.rev : ℕ) = m - 1 - i := by simp [Fin.val_rev]; omega
  have hrow : frameRow g (i.rev : ℕ) (m - 1 - (i.rev : ℕ)) 0 j = frameMatrix g i.rev j := rfl
  show frameRow ![g 1, g 0, t] i (m - 1 - i) 0 j = _
  simp only [Matrix.smul_apply, crossMatrix, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i.rev (fun k _ hk => by simp [hk]) (by simp), ← hrow, if_pos rfl]
  have hq' := hq (i.rev : ℕ) i.rev.2
  have hi : m - 1 - (i.rev : ℕ) = i := by omega
  simp only [frameRow, frameMinor, frameCovector, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, prefixCols_succ, prefixCols_zero,
    List.nil_append, hi]
  have h2 := hswap (i.rev : ℕ) (colVec t 0) i.rev.2
  have h3 := hswap (i.rev : ℕ) (Pi.single j 1) i.rev.2
  rw [hi] at h2 h3
  rw [← hrev, h2, h3]
  have hs : ((-1 : K) ^ ((i : ℕ) * (i.rev : ℕ))) ≠ 0 := pow_ne_zero _ (by norm_num)
  have b1 := hB _ i.rev.2
  have b2 := hg (i.rev : ℕ) i 1 (by omega)
  rw [show q (i.rev : ℕ) = frameMinor g (i.rev : ℕ) i 1 / B (i.rev : ℕ) by simp only [q, hi],
    div_eq_iff b1] at hq'
  simp only [frameMinor, prefixCols_succ, prefixCols_zero, List.nil_append, B, hi] at hq' b1 b2 ⊢
  generalize q 0 = Q at hq' ⊢
  generalize ∏ k ∈ Finset.range (i.rev : ℕ), frameEdgeRatio g t (k + 1) = p at hq' ⊢
  rw [hq'] at b2 ⊢
  simp only [mul_ne_zero_iff] at b2
  have hQ := b2.1.1
  have hp := b2.1.2.2
  have sq : ((-1 : K) ^ (i.rev : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  field_simp

end FockGoncharov
