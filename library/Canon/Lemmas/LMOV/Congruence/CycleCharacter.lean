/-
The character at a long cycle in the Hecke algebra at a root of unity.
-/
import Canon.Lemmas.LMOV.Congruence.CentralValue
import Mathlib.Algebra.DualNumber

/-!
# The character at the long cycle

The coefficient of `p_n` in a Schur function of degree `n` is carried by the hooks, where it is
`(-1) ^ leg / n`.  On the Hecke algebra on `n` strands the alternating sum of the hook characters
is `[n]` times the coefficient of `δ` in the Markov trace in which a circle is worth `δ` and a
crossing `1`, so it is divisible by `[n]`; both are trace families with values in dual numbers.
For a central element it follows that the eigenvalues on the hooks lie in the ground ring and
are congruent to each other modulo `[n]`.

## Main results

* `LMOV.Congruence.cycleCharacter_eq`: the values at the cycle of length `n`.
* `LMOV.Congruence.bundleNum_dvd_cycleCharacter_trace`: the divisibility by `[n]`.
* `LMOV.Congruence.exists_hook_eigenvalues`: the congruence of the eigenvalues of central
  elements.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep JacobiTrudi YoungDiagram

/-- The sign `(-1) ^ leg` of a hook, and `0` for the other diagrams. -/
def hookSign (ν : YoungDiagram) : ℤ :=
  if ν.rowLen 1 ≤ 1 then (-1) ^ (ν.colLen 0 - 1) else 0

section Hooks

variable {ν : YoungDiagram}

/-- A diagram with cells has a first row and a first column. -/
theorem rowLen_zero_pos_and_colLen_zero_pos (hν : 0 < ν.card) :
    0 < ν.rowLen 0 ∧ 0 < ν.colLen 0 := by
  have h : 0 < ν.colLen 0 := Nat.pos_of_ne_zero fun h => by
    have := YoungDiagram.sum_rowLen (μ := ν) (n := 0) (by omega)
    simp only [Finset.range_zero, Finset.sum_empty] at this
    omega
  exact ⟨mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h), h⟩

/-- A hook has rows of one cell below the first one. -/
theorem rowLen_eq_one_of_hook (hν : ν.rowLen 1 ≤ 1) {i : ℕ} (hi : 0 < i)
    (hi' : i < ν.colLen 0) : ν.rowLen i = 1 := by
  have h1 : 0 < ν.rowLen i := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 hi')
  have h2 := ν.rowLen_anti 1 i hi
  omega

/-- The cells of a hook are those of its row and of its column. -/
theorem card_add_one_of_hook (hν : ν.rowLen 1 ≤ 1) (hpos : 0 < ν.card) :
    ν.card + 1 = ν.rowLen 0 + ν.colLen 0 := by
  obtain ⟨N, hN⟩ : ∃ N, ν.colLen 0 = N + 1 :=
    ⟨ν.colLen 0 - 1, by have := (rowLen_zero_pos_and_colLen_zero_pos hpos).2; omega⟩
  rw [← YoungDiagram.sum_rowLen le_rfl, hN, Finset.sum_range_succ',
    Finset.sum_congr rfl fun i hi => rowLen_eq_one_of_hook hν i.succ_pos
      (by rw [Finset.mem_range] at hi; omega)]
  simp
  omega

variable {C : Type*} [CommRing C]

open TrivSqZeroExt in
/-- A Jacobi–Trudi determinant in dual numbers with infinitesimal entries `h_k`, `k > 0`. -/
theorem snd_jtDet (h : ℕ → DualNumber C) (h0 : h 0 = 1) (hfst : ∀ k, (h (k + 1)).fst = 0)
    {n : ℕ} (hν : ν.card = n) (hn : 0 < n) :
    (jtDet h (ν.rowSeq (ν.colLen 0))).snd = hookSign ν * (h n).snd := by
  classical
  obtain ⟨hr, hc⟩ := rowLen_zero_pos_and_colLen_zero_pos (ν := ν) (by omega)
  obtain ⟨N, hN⟩ : ∃ N, ν.colLen 0 = N + 1 := ⟨ν.colLen 0 - 1, by omega⟩
  rw [hN]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (N + 1)) (Fin (N + 1)) (DualNumber C),
      M = Matrix.of fun i j : Fin (N + 1) => extend h ((ν.rowSeq (N + 1) i : ℤ) - i + j) :=
    ⟨_, rfl⟩
  have hentry : ∀ i j, (M i j).fst = if (ν.rowLen i : ℤ) - i + j = 0 then 1 else 0 := by
    intro i j
    rw [hM, Matrix.of_apply, rowSeq]
    rcases lt_trichotomy ((ν.rowLen i : ℤ) - i + j) 0 with hd | hd | hd
    · rw [extend_of_neg h hd, if_neg hd.ne, fst_zero]
    · rw [if_pos hd, hd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, extend_natCast, h0, fst_one]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, (ν.rowLen i : ℤ) - i + j = ((k + 1 : ℕ) : ℤ) :=
        ⟨((ν.rowLen i : ℤ) - i + j - 1).toNat, by omega⟩
      rw [hk, extend_natCast, hfst, if_neg (by omega)]
  have hrow : ∀ j : Fin (N + 1), M 0 j = h (ν.rowLen 0 + j) := by
    intro j
    rw [hM, Matrix.of_apply, rowSeq, ← extend_natCast h (ν.rowLen 0 + j)]
    simp
  have hterm : ∀ j : Fin (N + 1),
      ((-1) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det).snd =
      (-1) ^ (j : ℕ) * (h (ν.rowLen 0 + j)).snd *
        (M.submatrix Fin.succ j.succAbove).det.fst := by
    intro j
    obtain ⟨k, hk⟩ : ∃ k, ν.rowLen 0 + (j : ℕ) = k + 1 := ⟨ν.rowLen 0 + j - 1, by omega⟩
    rw [hrow, hk, show ((-1 : DualNumber C)) ^ (j : ℕ) = inlHom C C ((-1) ^ (j : ℕ)) by
      rw [map_pow, map_neg, map_one], inlHom_apply]
    simp [snd_mul, fst_mul, hfst]
  have hdet : ∀ j : Fin (N + 1), (M.submatrix Fin.succ j.succAbove).det.fst =
      if ν.rowLen 1 ≤ 1 ∧ j = Fin.last N then 1 else 0 := by
    intro j
    rw [← fstHom_apply C, AlgHom.map_det]
    obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin N) (Fin N) C,
        D = Matrix.of fun a b => (M a.succ (j.succAbove b)).fst := ⟨_, rfl⟩
    rw [show (fstHom C C C).mapMatrix (M.submatrix Fin.succ j.succAbove) = D from hD.symm ▸ rfl]
    by_cases hh : ν.rowLen 1 ≤ 1
    · have hD' : ∀ a b, D a b = if ((j.succAbove b : Fin (N + 1)) : ℕ) = (a : ℕ) then 1 else 0 := by
        intro a b
        rw [hD, Matrix.of_apply, hentry, Fin.val_succ,
          rowLen_eq_one_of_hook hh (by omega) (by omega)]
        exact if_congr (by omega) rfl rfl
      by_cases hj : j = Fin.last N
      · subst hj
        rw [if_pos ⟨hh, rfl⟩, show D = 1 from Matrix.ext fun a b => by
          rw [hD', Fin.succAbove_last, Fin.val_castSucc, Matrix.one_apply]
          exact if_congr ⟨fun e => Fin.ext e.symm, fun e => by rw [e]⟩ rfl rfl]
        exact Matrix.det_one
      · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
        rw [if_neg fun e => hj e.2]
        refine Matrix.det_eq_zero_of_column_eq_zero b fun a => ?_
        rw [hD', hb, if_neg (by simp; omega)]
    · rw [if_neg fun e => hh e.1]
      have hN1 : 0 < N := by
        by_contra h1
        exact hh (by rw [rowLen_eq_zero_of_colLen_le (N := 1) (by omega) le_rfl]; omega)
      refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hN1⟩ fun b => ?_
      rw [hD, Matrix.of_apply, hentry, if_neg]
      simp only [Fin.succ_mk, zero_add]
      omega
  rw [jtDet, ← hM, Matrix.det_succ_row_zero, snd_sum, Finset.sum_congr rfl fun j _ =>
    (hterm j).trans (by rw [hdet]), hookSign]
  by_cases hh : ν.rowLen 1 ≤ 1
  · rw [Finset.sum_eq_single (Fin.last N) (fun j _ hj => by simp [hj]) (by simp),
      if_pos hh, if_pos ⟨hh, rfl⟩, mul_one, Fin.val_last, hN, Nat.add_sub_cancel]
    have := card_add_one_of_hook hh (by omega)
    rw [show ν.rowLen 0 + N = n by omega]
    simp
  · simp [hh]

end Hooks

section Values

open SymmetricFunction MvPolynomial TrivSqZeroExt

/-- The substitution of the infinitesimal for one variable reads its linear coefficient. -/
theorem snd_aeval_single (a : ℕ) (p : MvPolynomial ℕ ℚ) :
    (aeval (fun i => if i = a then (inr 1 : DualNumber ℚ) else 0) p).snd =
      coeff (Finsupp.single a 1) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, snd_add, hp, hq, coeff_add]
  | monomial d r =>
    rw [aeval_monomial, coeff_monomial]
    by_cases hd : d.support ⊆ {a}
    · obtain ⟨e, he⟩ : ∃ e, d = Finsupp.single a e :=
        ⟨d a, Finsupp.support_subset_singleton.1 hd⟩
      subst he
      rw [Finsupp.prod_single_index
        (h := fun i k => (if i = a then (inr 1 : DualNumber ℚ) else 0) ^ k) (pow_zero _),
        if_pos rfl]
      match e with
      | 0 => simp [algebraMap_eq_inl, eq_comm (a := (0 : ℕ →₀ ℕ))]
      | 1 => simp [algebraMap_eq_inl]
      | e + 2 =>
        rw [if_neg fun h => by
          have := DFunLike.congr_fun h a
          simp at this, pow_add, pow_two, inr_mul_inr, mul_zero, mul_zero, snd_zero]
    · obtain ⟨i, hi, hia⟩ := Finset.not_subset.1 hd
      rw [Finset.mem_singleton] at hia
      rw [if_neg fun h => hia (by
          subst h
          exact Finset.mem_singleton.1 (Finsupp.support_single_subset hi)), Finsupp.prod,
        Finset.prod_eq_zero hi (by rw [if_neg hia, zero_pow (Finsupp.mem_support_iff.1 hi)]),
        mul_zero, snd_zero]

/-- Newton's recursion for infinitesimal power sums. -/
theorem completeOfPowerSum_infinitesimal (b : ℕ → DualNumber ℚ) (hb : ∀ k, (b (k + 1)).fst = 0)
    (k : ℕ) : completeOfPowerSum b (k + 1) = ((k : ℚ) + 1)⁻¹ • b (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [completeOfPowerSum, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => ?_, zero_add]
    · simp [completeOfPowerSum]
    · obtain ⟨d, hd⟩ : ∃ d, k - (i.castSucc : ℕ) = d + 1 :=
        ⟨k - (i.castSucc : ℕ) - 1, by have := i.2; simp only [Fin.val_castSucc]; omega⟩
      rw [hd, ih d (by omega), Algebra.mul_smul_comm]
      exact TrivSqZeroExt.ext (by simp [hb]) (by simp [hb])

/-- **The values at the cycle of length `n`.** -/
theorem cycleCharacter_eq {n : ℕ} (hn : 0 < n) {ν : YoungDiagram} (hν : ν.card = n) :
    cycleCharacter n ν = hookSign ν := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℕ → DualNumber ℚ,
      b = fun j => if j - 1 = n - 1 then inr 1 else 0 := ⟨_, rfl⟩
  have hb0 : ∀ k, (b (k + 1)).fst = 0 := fun k => by
    rw [hb]
    dsimp only
    split_ifs <;> simp
  have hφ : aeval (fun i => if i = n - 1 then (inr 1 : DualNumber ℚ) else 0)
      (powerSumExpansion ν) = jtDet (completeOfPowerSum b) (ν.rowSeq (ν.colLen 0)) := by
    rw [powerSumExpansion]
    refine (DFunLike.congr_fun (show (aeval _).comp (specializePowerSum _) =
      specializePowerSum b from MvPolynomial.algHom_ext fun m => ?_) (schur ℚ ν)).trans
      (map_schur (h := completeOfPowerSum b) (specializePowerSum b).toRingHom
        (by rw [completeOfPowerSum]) (fun m => ?_) ν le_rfl)
    · simp only [AlgHom.comp_apply, specializePowerSum, aeval_X]
      rw [map_completeOfPowerSum, hb]
      refine congrArg (fun p => completeOfPowerSum p (m + 1)) (funext fun j => ?_)
      simp
    · simp [specializePowerSum]
  have hcn : (completeOfPowerSum b n).snd = (n : ℚ)⁻¹ := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [completeOfPowerSum_infinitesimal b hb0, hb]
    simp
  rw [cycleCharacter, LMOV.schurCoeff, ← snd_aeval_single, hφ,
    snd_jtDet _ (by rw [completeOfPowerSum]) (fun k => by
      rw [completeOfPowerSum_infinitesimal b hb0, fst_smul, hb0, smul_zero]) hν hn, hcn]
  rw [mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), mul_one]

end Values

section TopTrace

open Polynomial TrivSqZeroExt

variable {R R' : Type*} [CommRing R] [CommRing R'] {t : Rˣ}

/-- The base change commutes with the inclusions of the tower. -/
theorem mapUnit_incl (f : R →+* R') {n : ℕ} (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    mapUnit f t (n + 1) (incl _ _ (Nat.le_succ n) x) =
      incl _ _ (Nat.le_succ n) (mapUnit f t n x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, mapUnit_algebraMap, mapUnit_algebraMap, AlgHom.commutes]
  | gen i => rw [incl_T, mapUnit_T, mapUnit_T, incl_T]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- The base change of a product through the last generator. -/
theorem mapUnit_mid (f : R →+* R') {m : ℕ} (x y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    mapUnit f t (m + 1 + 1) (Induced.up m x * Induced.gen (m + 1) m * Induced.up m y) =
      Induced.up m (mapUnit f t (m + 1) x) * Induced.gen (m + 1) m *
        Induced.up m (mapUnit f t (m + 1) y) := by
  have hup : ∀ w, mapUnit f t (m + 1 + 1) (Induced.up m w) =
      Induced.up m (mapUnit f t (m + 1) w) := mapUnit_incl f
  rw [map_mul (mapUnit f t _), map_mul (mapUnit f t _), hup, hup,
    Induced.gen_of_lt (Nat.lt_succ_self m), Induced.gen_of_lt (Nat.lt_succ_self m), mapUnit_T]

/-- The Ocneanu trace, as a polynomial in its parameter, has degree below the number of
strands. -/
theorem natDegree_family_le : ∀ (n : ℕ) (x : HeckeAlgebraB R ((t : R) - 1) t n),
    (Induced.family (X : R[X]) n (mapUnit C t n x)).natDegree ≤ n - 1 := by
  intro n
  have hs : ∀ n, n ≤ 1 → ∀ x : HeckeAlgebraB R ((t : R) - 1) t n,
      (Induced.family (X : R[X]) n (mapUnit C t n x)).natDegree = 0 := fun n hn x => by
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one hn x
    rw [mapUnit_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, Induced.family_one,
      smul_eq_mul, mul_one, natDegree_C]
  induction n with
  | zero => exact fun x => (hs 0 (Nat.zero_le 1) x).le
  | succ n ih =>
    cases n with
    | zero => exact fun x => (hs 1 le_rfl x).le
    | succ m =>
      intro x
      induction x using Induced.induction_up with
      | hup y =>
        rw [show (Induced.up m y : HeckeAlgebraB R ((t : R) - 1) t (m + 1 + 1)) =
          incl _ _ (Nat.le_succ (m + 1)) y from rfl, mapUnit_incl, Induced.family_incl]
        exact (ih y).trans (by omega)
      | hmid y y' =>
        rw [mapUnit_mid]
        refine (congrArg natDegree (Induced.trGen_mid _ m _ _)).le.trans ?_
        rw [← map_mul (mapUnit C t _)]
        refine natDegree_mul_le.trans ?_
        have h1 := ih (y * y')
        have h2 := natDegree_X_le (R := R)
        simp only [Induced.family] at h1
        omega
      | hadd y y' hy hy' =>
        rw [map_add, map_add]
        exact (natDegree_add_le _ _).trans (max_le hy hy')

/-- The coefficient of the largest possible power of the parameter in the Ocneanu trace: the
Markov trace with a crossing worth `1`, divided by the value `δ` of a circle, at `δ = 0`. -/
def topTrace (t : Rˣ) (n : ℕ) : HeckeAlgebraB R ((t : R) - 1) t n →ₗ[R] R where
  toFun x := (Induced.family (X : R[X]) n (mapUnit C t n x)).coeff (n - 1)
  map_add' x y := by rw [map_add, map_add, coeff_add]
  map_smul' r x := by rw [mapUnit_smul, map_smul, smul_eq_mul, coeff_C_mul]; rfl

/-- The value, unfolded. -/
theorem topTrace_apply (n : ℕ) (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    topTrace t n x = (Induced.family (X : R[X]) n (mapUnit C t n x)).coeff (n - 1) :=
  rfl

/-- The value at `1` on at most one strand. -/
theorem topTrace_one {n : ℕ} (hn : n ≤ 1) : topTrace t n 1 = 1 := by
  rw [topTrace_apply, map_one, Induced.family_one, show n - 1 = 0 by omega, coeff_one_zero]

/-- The trace property. -/
theorem topTrace_comm (n : ℕ) (x y : HeckeAlgebraB R ((t : R) - 1) t n) :
    topTrace t n (x * y) = topTrace t n (y * x) := by
  rw [topTrace_apply, topTrace_apply, map_mul (mapUnit C t n), map_mul (mapUnit C t n),
    Induced.family_comm]

/-- The trace vanishes on the algebra one step below. -/
theorem topTrace_incl (n : ℕ) (x : HeckeAlgebraB R ((t : R) - 1) t (n + 1)) :
    topTrace t (n + 1 + 1) (incl _ _ (Nat.le_succ (n + 1)) x) = 0 := by
  rw [topTrace_apply, mapUnit_incl, Induced.family_incl]
  have := natDegree_family_le (t := t) (n + 1) x
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A crossing is worth `1`. -/
theorem topTrace_mid (n : ℕ) (x y : HeckeAlgebraB R ((t : R) - 1) t (n + 1)) :
    topTrace t (n + 1 + 1) (Induced.up n x * Induced.gen (n + 1) n * Induced.up n y) =
      topTrace t (n + 1) (x * y) := by
  rw [topTrace_apply, topTrace_apply, mapUnit_mid, map_mul (mapUnit C t _)]
  refine (congrArg (fun p : R[X] => p.coeff (n + 1 + 1 - 1)) (Induced.trGen_mid _ n _ _)).trans ?_
  exact coeff_X_mul _ _

/-- The trace commutes with base change. -/
theorem map_topTrace (f : R →+* R') : ∀ (n : ℕ) (x : HeckeAlgebraB R ((t : R) - 1) t n),
    f (topTrace t n x) = topTrace (Units.map (f : R →* R') t) n (mapUnit f t n x) := by
  intro n
  have hs : ∀ n, n ≤ 1 → ∀ x : HeckeAlgebraB R ((t : R) - 1) t n,
      f (topTrace t n x) = topTrace (Units.map (f : R →* R') t) n (mapUnit f t n x) :=
    fun n hn x => by
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one hn x
    rw [mapUnit_algebraMap]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul (topTrace t n),
      map_smul (topTrace (Units.map (f : R →* R') t) n), topTrace_one hn, smul_eq_mul, mul_one]
  induction n with
  | zero => exact hs 0 (Nat.zero_le 1)
  | succ n ih =>
    cases n with
    | zero => exact hs 1 le_rfl
    | succ m =>
      intro x
      induction x using Induced.induction_up with
      | hup y =>
        rw [show (Induced.up m y : HeckeAlgebraB R ((t : R) - 1) t (m + 1 + 1)) =
          incl _ _ (Nat.le_succ (m + 1)) y from rfl, mapUnit_incl, topTrace_incl, topTrace_incl,
          map_zero]
      | hmid y y' => rw [mapUnit_mid, topTrace_mid, topTrace_mid, ih, map_mul]
      | hadd y y' hy hy' => simp only [map_add, hy, hy']

variable {K : Type*} [Field K] {u : Kˣ}

/-- The family with values in dual numbers given by the top trace. -/
def dualFamily (u : Kˣ) :
    ∀ n, HeckeAlgebraB K ((u : K) - 1) u n →ₗ[K] DualNumber K
  | 0 => (Algebra.linearMap K (DualNumber K)).comp (topTrace u 0)
  | n + 1 => (inrHom K K).comp (topTrace u (n + 1))

/-- The family on strands. -/
theorem dualFamily_succ (n : ℕ) (x : HeckeAlgebraB K ((u : K) - 1) u (n + 1)) :
    dualFamily u (n + 1) x = inr (topTrace u (n + 1) x) :=
  rfl

/-- An added cycle of strands. -/
theorem topTrace_incl_mul_cw (q m : ℕ) (hq : q ≤ m) (y : HeckeAlgebraB K ((u : K) - 1) u q) :
    topTrace u (m + 1) (incl _ _ (hq.trans (Nat.le_succ m)) y * Induced.cw m q) =
      if q = 0 then topTrace u q y else 0 := by
  induction m, hq using Nat.le_induction with
  | base =>
    rw [Induced.cw_of_le le_rfl, mul_one]
    cases q with
    | zero =>
      obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) y
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, topTrace_one le_rfl, topTrace_one (Nat.zero_le 1), if_pos rfl]
    | succ k => rw [if_neg k.succ_ne_zero, topTrace_incl]
  | succ m hq ih =>
    have e : incl _ _ (Nat.le_succ (m + 1)) (incl _ _ (hq.trans (Nat.le_succ m)) y) =
        incl ((u : K) - 1) (u : K) ((hq.trans (Nat.le_succ m)).trans (Nat.le_succ (m + 1))) y :=
      incl_incl _ _ _ _ y
    rw [Induced.cw_succ_eq hq, ← mul_assoc, ← e,
      show (incl _ _ (Nat.le_succ (m + 1)) (incl _ _ (hq.trans (Nat.le_succ m)) y) :
        HeckeAlgebraB K ((u : K) - 1) u (m + 1 + 1)) =
        Induced.up m (incl _ _ (hq.trans (Nat.le_succ m)) y) from rfl, ← map_mul (Induced.up m)]
    have h := topTrace_mid (t := u) m (incl _ _ (hq.trans (Nat.le_succ m)) y * Induced.cw m q) 1
    rw [map_one, mul_one, mul_one] at h
    exact h.trans ih

/-- **The family with values in dual numbers is a trace family.** -/
theorem isTraceFamily_dualFamily : IsTraceFamily u (dualFamily u) := by
  have h0 : dualFamily u 0 1 = 1 := by
    simp [dualFamily, topTrace_one]
  have hc : ∀ n x y, dualFamily u n (x * y) = dualFamily u n (y * x) := fun n x y => by
    cases n <;> simp [dualFamily, topTrace_comm _ x y]
  refine ⟨h0, hc, fun k l x y => Induced.map_incl_mul_shift_of_blocks
    (μ := LinearMap.mul K (DualNumber K)) (e := (1 : DualNumber K)) (τ := dualFamily u)
    (A := fun _ => (inr 1 : DualNumber K)) mul_assoc mul_one h0 hc (fun q m hq z => ?_) k l x y⟩
  rw [dualFamily_succ, topTrace_incl_mul_cw q m hq z]
  cases q with
  | zero =>
    exact TrivSqZeroExt.ext (by simp [dualFamily, algebraMap_eq_inl])
      (by simp [dualFamily, algebraMap_eq_inl])
  | succ q => simp [dualFamily_succ]

/-- The value at a row is infinitesimal, with inverse the quantum integer. -/
theorem rowValue_dualFamily (hu : Admissible u) (k : ℕ) :
    (rowValue (dualFamily u) hu (k + 1)).fst = 0 ∧
      (rowValue (dualFamily u) hu (k + 1)).snd * qnum u ((k : ℤ) + 1) = 1 := by
  refine ⟨by rw [rowValue, dualFamily_succ, fst_inr], ?_⟩
  have hfam := isTraceFamily_dualFamily (u := u)
  have h := markov_matUnit_row_mul_prod hu (dualFamily u) (inr 1) 1
    (by rw [dualFamily_succ, topTrace_one le_rfl]) hfam.map_mul_comm
    (fun m x => by rw [dualFamily_succ, dualFamily_succ, topTrace_incl, inr_zero, inr_mul_inr])
    (fun m x => by
      rw [one_mul, dualFamily_succ, dualFamily_succ]
      refine congrArg inr ?_
      have h := topTrace_mid (t := u) m x 1
      rw [map_one, mul_one, mul_one, Induced.gen_of_lt (Nat.lt_succ_self m)] at h
      exact h) k
  rw [Finset.prod_range_succ' (fun j : ℕ => inr 1 + algebraMap K (DualNumber K) (qnum u j) * 1),
    ← map_prod, Nat.cast_zero, qnum_zero, map_zero, zero_mul, add_zero, dualFamily_succ,
    algebraMap_eq_inl', inr_mul_inl] at h
  have h' := congrArg snd h
  have hne : ∏ j ∈ Finset.range k, qnum u ((j : ℤ) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => (hu.isUnit_qnum (by omega)).ne_zero
  refine mul_right_cancel₀ hne ?_
  rw [rowValue, dualFamily_succ, snd_inr, mul_assoc, mul_comm (qnum u _),
    ← Finset.prod_range_succ (fun j : ℕ => qnum u ((j : ℤ) + 1)), one_mul]
  rw [snd_inr] at h'
  simp only [mul_one, snd_mul, snd_inr, ← fstHom_apply K, map_prod] at h'
  simpa [mul_comm, algebraMap_eq_inl] using h'

variable [CharZero K]

/-- **The characteristic map at the long cycle.** The alternating sum of the hook characters is
`[n]` times the top trace. -/
theorem sum_cycleCharacter_mul_blockTrace [DecidableEq YoungDiagram] (hu : Admissible u) {n : ℕ}
    (hn : 0 < n) (x : HeckeAlgebraB K ((u : K) - 1) u n) :
    ∑ ν ∈ LMOV.diagramsOfSize n, (cycleCharacter n ν : K) *
        Matrix.blockTrace (seminormalRep hu n x) Std.shape ν =
      qnum u n * topTrace u n x := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hfam := isTraceFamily_dualFamily (u := u)
  have h := congrArg snd (hfam.apply_eq_sum_blockTrace hu x)
  rw [dualFamily_succ, snd_inr, snd_sum] at h
  have himg : (Finset.univ : Finset (Std (k + 1))).image Std.shape =
      LMOV.diagramsOfSize (k + 1) := by
    ext ν
    rw [Finset.mem_image, LMOV.mem_diagramsOfSize]
    refine ⟨fun ⟨U, _, hU⟩ => hU ▸ U.card_shape, fun hν => ?_⟩
    obtain ⟨U, hU, -⟩ := exists_std_rowReading ν hν
    exact ⟨U, Finset.mem_univ _, hU⟩
  rw [h, himg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [LMOV.mem_diagramsOfSize] at hν
  rw [snd_smul, snd_jtDet _ (hfam.rowValue_zero hu) (fun j => (rowValue_dualFamily hu j).1) hν hn,
    cycleCharacter_eq hn hν, smul_eq_mul]
  have h1 := (rowValue_dualFamily hu k).2
  push_cast
  linear_combination -(Matrix.blockTrace (seminormalRep hu (k + 1) x) Std.shape ν *
    (hookSign ν : K)) * h1

end TopTrace

section Divisibility

variable {R : Type*} [CommRing R] {s : Rˣ} {K : Type*} [Field K] [CharZero K] {f : R →+* K}
  (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))

/-- **The alternating sum of the hook characters is divisible by `[n]`.** -/
theorem bundleNum_dvd_cycleCharacter_trace [DecidableEq YoungDiagram] {n : ℕ} (hn : 0 < n)
    (g : Hk s n) :
    ∃ r : R, ∑ ν ∈ LMOV.diagramsOfSize n, (cycleCharacter n ν : K) *
        Matrix.blockTrace (seminormalRep ht n (mapUnit f (s ^ 2) n g)) Std.shape ν =
      f (bundleNum s n * r) := by
  refine ⟨((s ^ (n - 1) : Rˣ) : R) * topTrace (s ^ 2) n g, ?_⟩
  rw [sum_cycleCharacter_mul_blockTrace ht hn, ← map_topTrace, ← map_qnum, ← map_mul, bundleNum]
  congr 1
  rw [show ((s⁻¹ ^ (n - 1) : Rˣ) : R) * qnum (s ^ 2) n * (((s ^ (n - 1) : Rˣ) : R) *
      topTrace (s ^ 2) n g) = ((s⁻¹ ^ (n - 1) * s ^ (n - 1) : Rˣ) : R) *
        (qnum (s ^ 2) n * topTrace (s ^ 2) n g) by push_cast; ring,
    inv_pow, inv_mul_cancel, Units.val_one, one_mul]

end Divisibility

section HookTableaux

variable {n : ℕ}

/-- The last cell of a hook tableau ends the row or the column. -/
theorem content_last_of_hook (U : Std (n + 1)) (hn : 0 < n) (hU : U.shape.rowLen 1 ≤ 1) :
    (U.shape.colLen 0 ≤ n ∧ U.content (Fin.last n) = (n : ℤ) + 1 - U.shape.colLen 0) ∨
      (2 ≤ U.shape.colLen 0 ∧ U.content (Fin.last n) = 1 - U.shape.colLen 0) := by
  have hcard := card_add_one_of_hook hU (by rw [show U.shape.card = n + 1 from U.card_shape]; omega)
  rw [show U.shape.card = n + 1 from U.card_shape] at hcard
  obtain ⟨a, b, hab⟩ : ∃ a b, U.box (Fin.last n) = (a, b) := ⟨_, _, rfl⟩
  have hmem : (a, b) ∈ U.shape := Std.mem_shape.2 ⟨_, hab⟩
  have hright : (a, b + 1) ∉ U.shape := fun h => by
    obtain ⟨i, hi⟩ := Std.mem_shape.1 h
    obtain ⟨k, hk, hk'⟩ := U.isStdSeq.2.2 i (by rw [hi]; exact b.succ_pos)
    rw [hi] at hk'
    simp only [add_tsub_cancel_right] at hk'
    exact absurd (U.isStdSeq.1 (hk'.trans hab.symm) ▸ hk) (not_lt.2 (Fin.le_last i))
  have hbelow : (a + 1, b) ∉ U.shape := fun h => by
    obtain ⟨i, hi⟩ := Std.mem_shape.1 h
    obtain ⟨k, hk, hk'⟩ := U.isStdSeq.2.1 i (by rw [hi]; exact a.succ_pos)
    rw [hi] at hk'
    simp only [add_tsub_cancel_right] at hk'
    exact absurd (U.isStdSeq.1 (hk'.trans hab.symm) ▸ hk) (not_lt.2 (Fin.le_last i))
  rw [Std.content, hab]
  rw [mem_iff_lt_rowLen] at hmem hright
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine Or.inr ⟨?_, ?_⟩
      · omega
      · exfalso
        rw [mem_iff_lt_colLen] at hbelow
        omega
    · refine Or.inl ⟨by omega, ?_⟩
      simp only
      omega
  · have := U.shape.rowLen_anti 1 a ha
    obtain rfl : b = 0 := by omega
    have h := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hmem)
    rw [mem_iff_lt_colLen] at hbelow
    refine Or.inr ⟨by omega, ?_⟩
    simp only
    omega

/-- Every leg shorter than the number of cells has a hook tableau, ending in the row if the row
has more than one cell. -/
theorem exists_hook_std {j : ℕ} (hj : j ≤ n) :
    ∃ U : Std (n + 1), U.shape.rowLen 1 ≤ 1 ∧ U.shape.colLen 0 = j + 1 ∧
      (j < n → U.content (Fin.last n) = (n : ℤ) - j) := by
  obtain ⟨ν, hN, hrow⟩ := exists_rowSeq_eq
    (fun i : Fin (j + 1) => if (i : ℕ) = 0 then n + 1 - j else 1)
    (fun a b hab => by
      have hab' : (a : ℕ) ≤ b := hab
      dsimp only
      split_ifs <;> omega)
  have hrow' : ∀ i : Fin (j + 1), ν.rowLen i = if (i : ℕ) = 0 then n + 1 - j else 1 :=
    fun i => congrFun hrow i
  have h0 := hrow' 0
  rw [Fin.val_zero, if_pos rfl] at h0
  have h1 : ν.rowLen 1 ≤ 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [rowLen_eq_zero_of_colLen_le hN le_rfl]
      exact Nat.zero_le _
    · have := hrow' ⟨1, by omega⟩
      simp only [one_ne_zero, if_false] at this
      omega
  have hcol : ν.colLen 0 = j + 1 := by
    refine le_antisymm hN (Nat.succ_le_of_lt (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 ?_)))
    have := hrow' ⟨j, by omega⟩
    simp only at this
    split_ifs at this <;> omega
  have hcard : ν.card = n + 1 := by
    have := card_add_one_of_hook h1 (by
      rw [← YoungDiagram.sum_rowLen hN, Finset.sum_range_succ']
      omega)
    omega
  obtain ⟨U, hU, hcolr⟩ := exists_std_colReading ν hcard
  subst hU
  refine ⟨U, h1, hcol, fun hjn => ?_⟩
  rcases content_last_of_hook U (by omega) h1 with h | ⟨h2, h⟩
  · rw [h.2, hcol]
    push_cast
    ring
  · exfalso
    -- the first column is filled before the end of the row
    obtain ⟨i, hi⟩ := Std.mem_shape.1 (mem_iff_lt_rowLen.2 (show 1 < U.shape.rowLen 0 by omega))
    rcases (Fin.le_last i).eq_or_lt with rfl | hlt
    · rw [Std.content, hi] at h
      simp only at h
      omega
    · obtain ⟨a, b, hab⟩ : ∃ a b, U.box (Fin.last n) = (a, b) := ⟨_, _, rfl⟩
      have := hcolr i _ hlt
      rw [hi, hab] at this
      rw [Std.content, hab] at h
      simp only at this h
      have hm : (a, b) ∈ U.shape := Std.mem_shape.2 ⟨_, hab⟩
      rw [mem_iff_lt_rowLen] at hm
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · omega
      · have := U.shape.rowLen_anti 1 a ha
        omega

end HookTableaux

section Central

open Polynomial

variable {R : Type*} [CommRing R] {s : Rˣ} {K : Type*} [Field K] {f : R →+* K}
  (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))

/-- The base change of the Jucys–Murphy elements. -/
theorem mapUnit_jm (m : ℕ) : ∀ j : ℕ, mapUnit f (s ^ 2) m (jm (s ^ 2) m j) =
    jm (Units.map (f : R →* K) (s ^ 2)) m j
  | 0 => by rw [jm_zero, jm_zero, map_zero]
  | j + 1 => by
    have hg : mapUnit f (s ^ 2) m (genN (((s ^ 2 : Rˣ) : R) - 1) (s ^ 2 : Rˣ) m j) =
        genN _ _ m j := by
      rw [genN, genN]
      split_ifs
      · rw [mapUnit_T]
      · rw [map_zero]
    rw [jm_succ, jm_succ, mapUnit_smul, map_add, map_mul, map_mul, hg, mapUnit_jm m j]
    rfl

include ht in
/-- Polynomials in the last Jucys–Murphy element act diagonally. -/
theorem seminormalRep_aeval_jm (m : ℕ) (P : R[X]) :
    seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) (aeval (jm (s ^ 2) (m + 1) m) P)) =
      Matrix.diagonal fun U : Std (m + 1) =>
        f (P.eval (qnum (s ^ 2) (U.content (Fin.last m)))) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add, hP, hQ, Matrix.diagonal_add]
    simp [eval_add]
  | monomial k a =>
    rw [aeval_monomial, map_mul (mapUnit f (s ^ 2) (m + 1)), mapUnit_algebraMap, map_mul,
      AlgHom.commutes, map_pow (mapUnit f (s ^ 2) (m + 1)), map_pow (seminormalRep ht (m + 1)),
      mapUnit_jm,
      show jm (Units.map (f : R →* K) (s ^ 2)) (m + 1) m =
        jm (Units.map (f : R →* K) (s ^ 2)) (m + 1) (Fin.last m).val from rfl,
      seminormalRep_jm ht (Fin.last m), Matrix.diagonal_pow, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun U => ?_)
    simp [eval_monomial, map_qnum]

end Central

section Congruence

open Polynomial

variable {R : Type*} [CommRing R] {s : Rˣ} {K : Type*} [Field K] [CharZero K] {f : R →+* K}
  (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))

include ht in
/-- The congruence of the diagonal entries with signs. -/
theorem exists_sum_hook_diag_eq {n : ℕ} (hn : 0 < n) (g : Hk s n) :
    ∃ r : R, ∑ U : Std n, (hookSign U.shape : K) *
        seminormalRep ht n (mapUnit f (s ^ 2) n g) U U = f (qnum (s ^ 2) n * r) := by
  classical
  obtain ⟨r, hr⟩ := bundleNum_dvd_cycleCharacter_trace ht hn g
  refine ⟨((s⁻¹ ^ (n - 1) : Rˣ) : R) * r, ?_⟩
  rw [mul_left_comm, ← mul_assoc, show ((s⁻¹ ^ (n - 1) : Rˣ) : R) * qnum (s ^ 2) n =
    bundleNum s n from rfl, ← hr,
    ← Finset.sum_fiberwise_of_maps_to (g := Std.shape) (t := LMOV.diagramsOfSize n)
      fun U _ => LMOV.mem_diagramsOfSize.2 U.card_shape]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Matrix.blockTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [(Finset.mem_filter.1 hU).2, cycleCharacter_eq hn (LMOV.mem_diagramsOfSize.1 hν)]
  norm_cast

/-- The quantum integers shorter than the order of the root of unity are units. -/
theorem isUnit_qnum_of_natAbs_lt {n : ℕ} {ε : R} (hp : IsRootParam s n ε) {d : ℤ} (h0 : d ≠ 0)
    (hd : d.natAbs < n) : IsUnit (qnum (s ^ 2) d) := by
  have h := hp.isUnit_qnum d.natAbs (by omega) hd
  rcases Int.natAbs_eq d with e | e
  · rwa [e]
  · rw [e, qnum_neg]
    exact ((isUnit_zp _ _).mul h).neg

variable (hf : Function.Injective f)

omit [CharZero K] in
include ht in
/-- The diagonal of a product with a central element. -/
theorem seminormalRep_central_mul {n : ℕ} {c : Hk s n} (hc : ∀ x, c * x = x * c) (g : Hk s n)
    (U : Std n) :
    seminormalRep ht n (mapUnit f (s ^ 2) n (c * g)) U U =
      seminormalRep ht n (mapUnit f (s ^ 2) n c) U U *
        seminormalRep ht n (mapUnit f (s ^ 2) n g) U U := by
  rw [map_mul (mapUnit f (s ^ 2) n), map_mul (seminormalRep ht n), Matrix.mul_apply,
    Fintype.sum_eq_single U fun V hV => by
      rw [seminormalRep_apply_of_comm ht (mapUnit_mul_comm s f hc) hV.symm, zero_mul]]

include ht in
/-- The eigenvalue of a central element on a hook lies in the ground ring. -/
theorem exists_eigenvalue {n : ℕ} {ε : R} (hp : IsRootParam s n ε) {c : Hk s n}
    (hc : ∀ x, c * x = x * c) (U : Std n) (hU : U.shape.rowLen 1 ≤ 1) :
    ∃ w : R, seminormalRep ht n (mapUnit f (s ^ 2) n c) U U = f w := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.two_le; omega⟩
  obtain ⟨y, -, -, hy⟩ := exists_shapeElt s f ht (ν := U.shape) U.card_shape
  obtain ⟨d, hd⟩ := hp.hookScalar_dvd s (ν := U.shape) U.card_shape
  obtain ⟨r, hr⟩ := bundleNum_dvd_cycleCharacter_trace ht m.succ_pos (c * y)
  have hU' : U.shape ∈ LMOV.diagramsOfSize (m + 1) := LMOV.mem_diagramsOfSize.2 U.card_shape
  rw [Finset.sum_eq_single_of_mem U.shape hU' fun ν hν hne => ?_,
    cycleCharacter_eq m.succ_pos U.card_shape, blockTrace_central_mul s f ht hc y rfl, hy,
    if_pos rfl, hookSign, if_pos hU, hd] at hr
  · refine ⟨(-1) ^ (U.shape.colLen 0 - 1) * (d * r), mul_right_cancel₀
      (map_hookScalar_ne_zero s f ht U.shape) ?_⟩
    have hsq : ((-1 : K) ^ (U.shape.colLen 0 - 1)) * (-1) ^ (U.shape.colLen 0 - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [map_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one] at hr
    simp only [map_mul, map_pow, map_neg, map_one]
    linear_combination ((-1 : K) ^ (U.shape.colLen 0 - 1)) * hr -
      (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) c) U U *
        f (hookScalar s U.shape)) * hsq
  · obtain ⟨V, rfl, -⟩ := exists_std_rowReading ν (LMOV.mem_diagramsOfSize.1 hν)
    rw [blockTrace_central_mul s f ht hc y rfl, hy, if_neg hne, mul_zero, mul_zero]

/-- The number of hook tableaux with a given leg and a given last content. -/
def hookCount (m l : ℕ) (d : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Std (m + 1) => U.shape.rowLen 1 ≤ 1 ∧ U.shape.colLen 0 = l + 1 ∧
    U.content (Fin.last m) = d).card

include ht hf in
/-- The relation between the eigenvalues at two neighbouring hooks. -/
theorem hookCount_relation {m : ℕ} {ε : R} (hp : IsRootParam s (m + 1) ε) {c : Hk s (m + 1)}
    (hc : ∀ x, c * x = x * c) (w : ℕ → R)
    (hw : ∀ U : Std (m + 1), U.shape.rowLen 1 ≤ 1 →
      seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) c) U U = f (w (U.shape.colLen 0 - 1)))
    {j : ℕ} (hj : j < m) :
    qnum (s ^ 2) (m + 1 : ℕ) ∣ (hookCount m j ((m : ℤ) - j) : R) * w j -
      (hookCount m (j + 1) (-((j : ℤ) + 1)) : R) * w (j + 1) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.range (m + 1)).erase (m - j) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : R[X], P = ∏ r ∈ S, (X - Polynomial.C (qnum (s ^ 2) (r : ℤ))) :=
    ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := exists_sum_hook_diag_eq ht m.succ_pos
    (c * aeval (jm (s ^ 2) (m + 1) m) P)
  obtain ⟨T, hT⟩ : ∃ T : Std (m + 1) → R, T = fun U => if U.shape.rowLen 1 ≤ 1 then
      (-1) ^ (U.shape.colLen 0 - 1) * w (U.shape.colLen 0 - 1) *
        P.eval (qnum (s ^ 2) (U.content (Fin.last m))) else 0 := ⟨_, rfl⟩
  have hTr : ∑ U, T U = qnum (s ^ 2) (m + 1 : ℕ) * r := by
    refine hf ((map_sum f _ _).trans (Eq.trans ?_ hr))
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [seminormalRep_central_mul ht hc, seminormalRep_aeval_jm ht m P, Matrix.diagonal_apply_eq,
      hT, hookSign]
    dsimp only
    split_ifs with hh
    · rw [hw U hh]
      push_cast
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    · simp
  obtain ⟨π, hπ⟩ : ∃ π : R →+* R ⧸ Ideal.span {qnum (s ^ 2) (m + 1 : ℕ)},
      π = Ideal.Quotient.mk _ := ⟨_, rfl⟩
  have hq0 : π (qnum (s ^ 2) (m + 1 : ℕ)) = 0 := by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hper : ∀ d : ℤ, π (qnum (s ^ 2) (d + (m + 1 : ℕ))) = π (qnum (s ^ 2) d) := fun d => by
    rw [qnum_add, map_add, map_mul, hq0, mul_zero, add_zero]
  have hev : ∀ d e : ℤ, π (qnum (s ^ 2) d) = π (qnum (s ^ 2) e) →
      π (P.eval (qnum (s ^ 2) d)) = π (P.eval (qnum (s ^ 2) e)) := fun d e h => by
    rw [← eval₂_at_apply, ← eval₂_at_apply, h]
  have hzero : ∀ r ∈ S, π (P.eval (qnum (s ^ 2) (r : ℤ))) = 0 := fun r hr => by
    rw [hP, eval_prod, Finset.prod_eq_zero hr (by simp), map_zero]
  obtain ⟨u, hu⟩ : ∃ u, u = π (P.eval (qnum (s ^ 2) ((m : ℤ) - j))) := ⟨_, rfl⟩
  have huu : IsUnit u := by
    rw [hu, hP, eval_prod]
    refine ((IsUnit.prod_iff.2 fun r hr => ?_)).map π
    rw [hS, Finset.mem_erase, Finset.mem_range] at hr
    rw [eval_sub, eval_X, eval_C, qnum_sub_qnum]
    exact (isUnit_zp _ _).mul (isUnit_qnum_of_natAbs_lt hp (by omega) (by omega))
  have hterm : ∀ U, π (T U) =
      (if U.shape.rowLen 1 ≤ 1 ∧ U.shape.colLen 0 = j + 1 ∧
        U.content (Fin.last m) = (m : ℤ) - j then (-1) ^ j * u * π (w j) else 0) -
      if U.shape.rowLen 1 ≤ 1 ∧ U.shape.colLen 0 = j + 1 + 1 ∧
        U.content (Fin.last m) = -((j : ℤ) + 1) then (-1) ^ j * u * π (w (j + 1)) else 0 := by
    intro U
    rw [hT]
    dsimp only
    by_cases hh : U.shape.rowLen 1 ≤ 1
    · rw [if_pos hh]
      simp only [hh, true_and, map_mul, map_pow, map_neg, map_one]
      rcases content_last_of_hook U (by omega) hh with ⟨hl, hd⟩ | ⟨hl, hd⟩
      · have hpos := (rowLen_zero_pos_and_colLen_zero_pos (ν := U.shape)
          (by rw [show U.shape.card = m + 1 from U.card_shape]; omega)).2
        obtain ⟨l, hl'⟩ : ∃ l, U.shape.colLen 0 = l + 1 := ⟨U.shape.colLen 0 - 1, by omega⟩
        have hd' : U.content (Fin.last m) = ((m - l : ℕ) : ℤ) := by omega
        rw [hl', Nat.add_sub_cancel]
        by_cases e : l = j
        · subst e
          rw [if_pos ⟨rfl, by omega⟩, if_neg (by omega), hd', hu, show ((m - l : ℕ) : ℤ) =
            (m : ℤ) - l by omega]
          ring
        · rw [if_neg (by omega), if_neg (by omega), hd', hzero _ (by
            rw [hS, Finset.mem_erase, Finset.mem_range]; omega)]
          ring
      · obtain ⟨l, hl'⟩ : ∃ l, U.shape.colLen 0 = l + 1 := ⟨U.shape.colLen 0 - 1, by omega⟩
        have hb := card_add_one_of_hook hh
          (by rw [show U.shape.card = m + 1 from U.card_shape]; omega)
        have hr0 := (rowLen_zero_pos_and_colLen_zero_pos (ν := U.shape)
          (by rw [show U.shape.card = m + 1 from U.card_shape]; omega)).1
        rw [show U.shape.card = m + 1 from U.card_shape] at hb
        have hd' : U.content (Fin.last m) = -(l : ℤ) := by omega
        have hsh : π (qnum (s ^ 2) (U.content (Fin.last m))) =
            π (qnum (s ^ 2) ((m + 1 - l : ℕ) : ℤ)) := by
          rw [hd', ← hper]
          congr 2
          omega
        rw [hev _ _ hsh, hl', Nat.add_sub_cancel]
        by_cases e : l = j + 1
        · subst e
          rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, hu,
            show ((m + 1 - (j + 1) : ℕ) : ℤ) = (m : ℤ) - j by omega,
            pow_succ (-1 : R ⧸ Ideal.span {qnum (s ^ 2) ((m + 1 : ℕ) : ℤ)})]
          ring
        · rw [if_neg (by omega), if_neg (by omega), hzero _ (by
            rw [hS, Finset.mem_erase, Finset.mem_range]; omega)]
          ring
    · simp [hh]
  have h0 := congrArg π hTr
  rw [map_sum, map_mul, hq0, zero_mul, Finset.sum_congr rfl fun U _ => hterm U,
    Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h0
  have h1 : (-1) ^ j * u * ((hookCount m j ((m : ℤ) - j) : R ⧸ _) * π (w j) -
      (hookCount m (j + 1) (-((j : ℤ) + 1)) : R ⧸ _) * π (w (j + 1))) = 0 := by
    rw [← h0]
    simp only [hookCount]
    ring
  have h2 := ((isUnit_one.neg.pow j).mul huu).mul_right_eq_zero.1 h1
  rw [← map_natCast π, ← map_natCast π, ← map_mul, ← map_mul, ← map_sub, hπ,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  exact h2

variable [Algebra ℚ R]

include ht hf in
/-- **Congruence of the eigenvalues.** A central element acts on the hooks by scalars in the
ground ring, congruent to each other modulo `[n]`. -/
theorem exists_hook_eigenvalues {n : ℕ} {ε : R} (hp : IsRootParam s n ε) {c : Hk s n}
    (hc : ∀ x, c * x = x * c) :
    ∃ w : ℕ → R, (∀ U : Std n, U.shape.rowLen 1 ≤ 1 →
        seminormalRep ht n (mapUnit f (s ^ 2) n c) U U = f (w (U.shape.colLen 0 - 1))) ∧
      ∀ i j, i < n → j < n → bundleNum s n ∣ w i - w j := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.two_le; omega⟩
  have hex : ∀ l, ∃ v : R, ∀ U : Std (m + 1), U.shape.rowLen 1 ≤ 1 →
      U.shape.colLen 0 - 1 = l →
      seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) c) U U = f v := fun l => by
    by_cases hl : ∃ U : Std (m + 1), U.shape.rowLen 1 ≤ 1 ∧ U.shape.colLen 0 - 1 = l
    · obtain ⟨V, hV, hVl⟩ := hl
      obtain ⟨v, hv⟩ := exists_eigenvalue ht hp hc V hV
      refine ⟨v, fun U hU hUl => ?_⟩
      rw [seminormalRep_apply_self_of_comm ht (mapUnit_mul_comm s f hc) (U := U) (V := V), hv]
      have hcu := card_add_one_of_hook hU
        (by rw [show U.shape.card = m + 1 from U.card_shape]; omega)
      have hcv := card_add_one_of_hook hV
        (by rw [show V.shape.card = m + 1 from V.card_shape]; omega)
      have hpu := rowLen_zero_pos_and_colLen_zero_pos (ν := U.shape)
        (by rw [show U.shape.card = m + 1 from U.card_shape]; omega)
      have hpv := rowLen_zero_pos_and_colLen_zero_pos (ν := V.shape)
        (by rw [show V.shape.card = m + 1 from V.card_shape]; omega)
      rw [show U.shape.card = m + 1 from U.card_shape] at hcu
      rw [show V.shape.card = m + 1 from V.card_shape] at hcv
      refine YoungDiagram.eq_of_forall_rowLen_eq fun i => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · omega
      rcases lt_or_ge i (U.shape.colLen 0) with hi' | hi'
      · rw [rowLen_eq_one_of_hook hU hi hi', rowLen_eq_one_of_hook hV hi (by omega)]
      · rw [rowLen_eq_zero_of_colLen_le le_rfl hi',
          rowLen_eq_zero_of_colLen_le le_rfl (show V.shape.colLen 0 ≤ i by omega)]
    · exact ⟨0, fun U hU hUl => absurd ⟨U, hU, hUl⟩ hl⟩
  choose w hw using hex
  refine ⟨w, fun U hU => hw _ U hU rfl, ?_⟩
  have hstep : ∀ j, j < m → qnum (s ^ 2) (m + 1 : ℕ) ∣ w j - w (j + 1) := by
    intro j hj
    have h1 := hookCount_relation ht hf hp hc w (fun U hU => hw _ U hU rfl) hj
    have h2 := hookCount_relation ht hf hp (c := 1) (fun x => by rw [one_mul, mul_one])
      (fun _ => 1) (fun U _ => by rw [map_one, map_one, Matrix.one_apply_eq, map_one]) hj
    have hA : 0 < hookCount m j ((m : ℤ) - j) := by
      obtain ⟨U, hU, hUl, hUd⟩ := exists_hook_std (n := m) (j := j) hj.le
      exact Finset.card_pos.2 ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU, hUl, hUd hj⟩⟩
    have hu : IsUnit ((hookCount m j ((m : ℤ) - j) : ℕ) : R) := by
      rw [← map_natCast (algebraMap ℚ R)]
      exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hA.ne')).map _
    refine (hu.dvd_mul_left).1 ?_
    have := dvd_sub h1 (h2.mul_right (w (j + 1)))
    convert this using 1
    ring
  have hall : ∀ j, j ≤ m → qnum (s ^ 2) (m + 1 : ℕ) ∣ w 0 - w j := by
    intro j
    induction j with
    | zero => intro _; rw [sub_self]; exact dvd_zero _
    | succ j ih =>
      intro hj
      simpa using dvd_add (ih (by omega)) (hstep j (by omega))
  intro i j hi hj
  rw [bundleNum, (Units.isUnit _).mul_left_dvd]
  simpa using dvd_sub (hall j (by omega)) (hall i (by omega))

end Congruence

end LMOV.Congruence
