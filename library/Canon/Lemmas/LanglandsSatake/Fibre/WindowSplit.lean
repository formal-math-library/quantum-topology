import Canon.Lemmas.LanglandsSatake.Fibre.Window
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Windows at coprime polynomials

For monic polynomials `F`, `G` that generate the unit ideal the window of `F G` is the sum of
those of `F` and of `G`.  With `F = f ^ 2` and `G = h ^ 2` a lattice between `f h` and `1 / (f h)`
is the pair of its completions at `f` and at `h`: the multiplier `r h`, `r h ^ 2 ≡ 1` modulo
`f ^ 2`, places the window of `f` in that of `f h` as the vectors that vanish at `h`.

## Main definitions

* `LanglandsSatake.windowSplit`, `LanglandsSatake.windowSplitInv`: the map and its inverse.

## Main results

* `LanglandsSatake.windowSplit_mul_inv`, `LanglandsSatake.windowSplitInv_mul`: they are inverse.
* `LanglandsSatake.exists_windowSplit_inverse`: the windows of two coprime monic polynomials.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

variable {R : Type*} [CommRing R] {n m m' M : ℕ} {F G p q p' q' : R[X]}

/-- The windows of `F` and of `G` in that of `F G`: multiplication by `p G` and by `q F`. -/
def windowSplit (n m m' M : ℕ) (F G p q : R[X]) :
    Matrix (Fin n × Fin m ⊕ Fin n × Fin m') (Fin n × Fin M) R :=
  Matrix.fromRows (windowMatrix (F * G) m M ((p * G) • 1))
    (windowMatrix (F * G) m' M ((q * F) • 1))

/-- The components at `F` and at `G`: multiplication by `p'` and by `q'`. -/
def windowSplitInv (n m m' M : ℕ) (F G p' q' : R[X]) :
    Matrix (Fin n × Fin M) (Fin n × Fin m ⊕ Fin n × Fin m') R :=
  Matrix.fromCols (windowMatrix F M m (p' • 1)) (windowMatrix G M m' (q' • 1))

/-- The components of a vector. -/
theorem vecMul_windowSplitInv (z : Fin n × Fin M → R) :
    z ᵥ* windowSplitInv n m m' M F G p' q' =
      Sum.elim (windowRemainder F n m (p' • windowLift n M z))
        (windowRemainder G n m' (q' • windowLift n M z)) := by
  simp [windowSplitInv, Matrix.vecMul_fromCols, vecMul_windowMatrix, Matrix.smul_mulVec]

variable (hF : F.Monic) (hm : F.natDegree = m) (hG : G.Monic) (hm' : G.natDegree = m')
  (hM : (F * G).natDegree = M)

include hF hm hG hm' hM

/-- The components of a sum of the two windows are the given ones. -/
theorem windowSplit_mul_inv (hp : F ∣ p' * (p * G) - 1) (hq : G ∣ q' * (q * F) - 1) :
    windowSplit n m m' M F G p q * windowSplitInv n m m' M F G p' q' = 1 := by
  have hone : ∀ {E : R[X]} {l : ℕ} (r : R[X]) (_ : E.Monic) (_ : E.natDegree = l), E ∣ r - 1 →
      windowMatrix E l l (r • (1 : Matrix (Fin n) (Fin n) R[X])) = 1 := fun r hE hl h => by
    refine (windowMatrix_congr hE hl fun a b => ?_).trans (windowMatrix_one hE hl)
    rw [Matrix.smul_apply, smul_eq_mul]
    obtain ⟨c, hc⟩ := h
    exact ⟨c * (1 : Matrix (Fin n) (Fin n) R[X]) a b, by rw [← mul_assoc, ← hc]; ring⟩
  have hzero : ∀ {E : R[X]} {l l' : ℕ} (r : R[X]) (_ : E.Monic) (_ : E.natDegree = l'), E ∣ r →
      windowMatrix E l l' (r • (1 : Matrix (Fin n) (Fin n) R[X])) = 0 := fun r hE hl h => by
    refine Matrix.ext fun i j => congrFun ((windowRemainder_eq_zero_iff hE hl _).2 fun b => ?_) j
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact h.mul_right _
  rw [windowSplit, windowSplitInv, Matrix.fromRows_mul_fromCols,
    windowMatrix_mul (hF.mul hG) hM hF hm _ _ fun a b => dvd_mul_of_dvd_left (dvd_mul_right F G) _,
    windowMatrix_mul (hF.mul hG) hM hG hm' _ _ fun a b => dvd_mul_of_dvd_left (dvd_mul_left G F) _,
    windowMatrix_mul (hF.mul hG) hM hF hm _ _ fun a b => dvd_mul_of_dvd_left (dvd_mul_right F G) _,
    windowMatrix_mul (hF.mul hG) hM hG hm' _ _ fun a b => dvd_mul_of_dvd_left (dvd_mul_left G F) _]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  rw [hone _ hF hm (by simpa [mul_comm, mul_assoc, mul_left_comm] using hp),
    hone _ hG hm' (by simpa [mul_comm, mul_assoc, mul_left_comm] using hq),
    hzero _ hG hm' (dvd_mul_of_dvd_left (dvd_mul_left G p) q' |> fun h => by
      simpa [mul_comm] using h),
    hzero _ hF hm (dvd_mul_of_dvd_left (dvd_mul_left F q) p' |> fun h => by
      simpa [mul_comm] using h), Matrix.fromBlocks_one]

/-- A vector is the sum of its components. -/
theorem windowSplitInv_mul (hFG : IsCoprime F G) (hp : F ∣ p' * (p * G) - 1)
    (hq : G ∣ q' * (q * F) - 1) :
    windowSplitInv n m m' M F G p' q' * windowSplit n m m' M F G p q = 1 := by
  have hFGm := hF.mul hG
  rw [windowSplit, windowSplitInv, Matrix.fromCols_mul_fromRows,
    windowMatrix_mul hF hm hFGm hM _ _ fun a b => ⟨p * (1 : Matrix (Fin n) (Fin n) R[X]) a b, by
      rw [Matrix.smul_apply, smul_eq_mul]; ring⟩,
    windowMatrix_mul hG hm' hFGm hM _ _ fun a b => ⟨q * (1 : Matrix (Fin n) (Fin n) R[X]) a b, by
      rw [Matrix.smul_apply, smul_eq_mul]; ring⟩]
  refine Matrix.ext_iff_vecMul.2 fun z => ?_
  simp only [Matrix.vecMul_add, vecMul_windowMatrix, ← map_add,
    Matrix.vecMul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  refine (windowRemainder_congr hFGm hM (w := windowLift n M z) fun b => ?_).trans
    (windowRemainder_windowLift hFGm hM z)
  rw [Pi.smul_apply, smul_eq_mul, ← sub_one_mul]
  refine Dvd.dvd.mul_right (hFG.mul_dvd ?_ ?_) _
  · obtain ⟨c, hc⟩ := hp
    exact ⟨c + q * q', by linear_combination hc⟩
  · obtain ⟨c, hc⟩ := hq
    exact ⟨c + p * p', by linear_combination hc⟩

omit hF hm hG hm' hM

/-- **Coprime windows.**  For coprime monic `f`, `h` of degrees `a`, `c` the window of `f h` is
the sum of those of `f` and `h`, by multipliers `r h`, `s f` with `r h ^ 2 ≡ 1` modulo `f ^ 2`
and `s f ^ 2 ≡ 1` modulo `h ^ 2`. -/
theorem exists_windowSplit_inverse {f h : R[X]} {a c : ℕ} (hf : f.Monic) (hfa : f.natDegree = a)
    (hh : h.Monic) (hhc : h.natDegree = c) (hfh : IsCoprime f h) :
    ∃ r s : R[X], f ^ 2 ∣ r * h ^ 2 - 1 ∧ h ^ 2 ∣ s * f ^ 2 - 1 ∧
      windowSplit n (2 * a) (2 * c) (2 * (a + c)) (f ^ 2) (h ^ 2) (r * h) (s * f) *
        windowSplitInv n (2 * a) (2 * c) (2 * (a + c)) (f ^ 2) (h ^ 2) (r * h) (s * f) = 1 ∧
      windowSplitInv n (2 * a) (2 * c) (2 * (a + c)) (f ^ 2) (h ^ 2) (r * h) (s * f) *
        windowSplit n (2 * a) (2 * c) (2 * (a + c)) (f ^ 2) (h ^ 2) (r * h) (s * f) = 1 := by
  nontriviality R
  have hco : IsCoprime (f ^ 2) (h ^ 2) := hfh.pow
  obtain ⟨s, r, hsr⟩ := hco
  have hr : f ^ 2 ∣ r * h ^ 2 - 1 := ⟨-s, by linear_combination hsr⟩
  have hs : h ^ 2 ∣ s * f ^ 2 - 1 := ⟨-r, by linear_combination hsr⟩
  have hdeg : (f ^ 2 * h ^ 2).natDegree = 2 * (a + c) := by
    rw [(hf.pow 2).natDegree_mul (hh.pow 2), hf.natDegree_pow, hh.natDegree_pow, hfa, hhc,
      Nat.mul_add]
  have hfd : (f ^ 2).natDegree = 2 * a := by rw [hf.natDegree_pow, hfa]
  have hhd : (h ^ 2).natDegree = 2 * c := by rw [hh.natDegree_pow, hhc]
  have hp : f ^ 2 ∣ r * h * (r * h * h ^ 2) - 1 :=
    hr.trans ⟨r * h ^ 2 + 1, by ring⟩
  have hq : h ^ 2 ∣ s * f * (s * f * f ^ 2) - 1 :=
    hs.trans ⟨s * f ^ 2 + 1, by ring⟩
  exact ⟨r, s, hr, hs, windowSplit_mul_inv (hf.pow 2) hfd (hh.pow 2) hhd hdeg hp hq,
    windowSplitInv_mul (hf.pow 2) hfd (hh.pow 2) hhd hdeg hfh.pow hp hq⟩

end LanglandsSatake

end
