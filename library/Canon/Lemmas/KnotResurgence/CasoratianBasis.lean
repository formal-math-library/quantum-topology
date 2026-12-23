/-
Solutions of a q-difference equation with a non-zero Casoratian.
-/
import Canon.KnotResurgence.QDifference
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The basis law of the Casoratian

On a stretch where neither outer coefficient of a q-difference equation of order `r` vanishes, a
solution is determined by `r` consecutive values.  So solutions with a non-zero Casoratian are a
basis of the solutions there, and their Casoratian vanishes nowhere on it.

## Main results

* `QDifference.IsSolution.eq_zero_of_window`: a solution with `r` consecutive zeros vanishes.
* `QDifference.existsUnique_combination_of_casoratian_ne_zero`: the basis law.
* `QDifference.casoratian_ne_zero_of_casoratian_ne_zero`: the Casoratian vanishes nowhere.
* `QDifference.casoratian_ne_zero_of_linearIndependent`: independence gives a Casoratian that
  vanishes nowhere, where no outer coefficient vanishes.
* `QDifference.IsFundamentalSystem.existsUnique_combination`: a fundamental system is then a
  basis of the solutions.
-/

noncomputable section

open scoped LaurentPolynomial

namespace QDifference

variable {r : ℕ} {a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]} {q : ℂˣ} {y : ℤ → ℂ} {A B m : ℤ}

/-- The solutions are a vector space. -/
theorem IsSolution.sum {f : Fin r → ℤ → ℂ} (hf : ∀ j, IsSolution a q (f j)) (c : Fin r → ℂ) :
    IsSolution a q fun k => ∑ j, c j * f j k := by
  intro k
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : ∀ i : Fin (r + 1), coefficientAt q (q ^ k) (a i) * (c j * f j (k + i)) =
      c j * (coefficientAt q (q ^ k) (a i) * f j (k + i)) := fun i => by ring
  simp only [h, ← Finset.mul_sum, hf j k, mul_zero]

/-- The difference of two solutions is a solution. -/
theorem IsSolution.sub {y' : ℤ → ℂ} (h : IsSolution a q y) (h' : IsSolution a q y') :
    IsSolution a q (y - y') := by
  intro k
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h k, h' k, sub_zero]

/-- A solution with `r` consecutive zeros vanishes on every stretch, around them, on which neither
outer coefficient does. -/
theorem IsSolution.eq_zero_of_window (h : IsSolution a q y) (hA : A ≤ m) (hB : m ≤ B)
    (ha : ∀ n, A ≤ n → n < B → coefficientAt q (q ^ n) (a 0) ≠ 0 ∧
      coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0)
    (hy : ∀ i : Fin r, y (m + i) = 0) {k : ℤ} (hAk : A ≤ k) (hkB : k < B + r) : y k = 0 := by
  have hwin : ∀ k, m ≤ k → k < m + r → y k = 0 := fun k h1 h2 => by
    have := hy ⟨(k - m).toNat, by omega⟩
    rwa [Fin.val_mk, show m + ((k - m).toNat : ℤ) = k by omega] at this
  have hup : ∀ d : ℕ, ∀ k, m ≤ k → k < m + r + d → k < B + r → y k = 0 := by
    intro d
    induction d with
    | zero => exact fun k h1 h2 _ => hwin k h1 (by simpa using h2)
    | succ d ih =>
      intro k h1 h2 h3
      by_cases hk : k < m + r + d
      · exact ih k h1 hk h3
      have hs := h (k - r)
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => ?_, zero_add, Fin.val_last,
        sub_add_cancel] at hs
      · exact (mul_eq_zero.1 hs).resolve_left (ha _ (by omega) (by omega)).2
      · rw [Fin.val_castSucc, ih _ (by omega) (by omega) (by omega), mul_zero]
  have hdown : ∀ d : ℕ, ∀ k, m - d ≤ k → k < m + r → A ≤ k → y k = 0 := by
    intro d
    induction d with
    | zero => exact fun k h1 h2 _ => hwin k (by simpa using h1) h2
    | succ d ih =>
      intro k h1 h2 h3
      by_cases hk : m - d ≤ k
      · exact ih k hk h2 h3
      have hs := h k
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero, Fin.val_zero,
        Nat.cast_zero, add_zero] at hs
      · exact (mul_eq_zero.1 hs).resolve_left (ha _ h3 (by omega)).1
      · rw [Fin.val_succ, ih _ (by omega) (by have := i.2; omega) (by omega), mul_zero]
  by_cases hk : m ≤ k
  · exact hup (k + 1 - m).toNat k hk (by omega) hkB
  · exact hdown (m - k).toNat k (by omega) (by omega) hAk

variable {f : Fin r → ℤ → ℂ}

/-- **The basis law**: solutions with a non-zero Casoratian at one argument span the solutions
freely on every stretch around it on which neither outer coefficient vanishes. -/
theorem existsUnique_combination_of_casoratian_ne_zero (hf : ∀ j, IsSolution a q (f j))
    (hA : A ≤ m) (hB : m ≤ B)
    (ha : ∀ n, A ≤ n → n < B → coefficientAt q (q ^ n) (a 0) ≠ 0 ∧
      coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0)
    (hdet : (Matrix.of fun i j : Fin r => f j (m + i)).det ≠ 0) (hy : IsSolution a q y) :
    ∃! c : Fin r → ℂ, ∀ k, A ≤ k → k < B + r → y k = ∑ j, c j * f j k := by
  set M := Matrix.of fun i j : Fin r => f j (m + i)
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (Ne.isUnit hdet)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hu) fun i : Fin r => y (m + i)
  have hM : ∀ c' i, (M.mulVec c') i = ∑ j, c' j * f j (m + i) := fun c' i => by
    simp [M, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨c, fun k hAk hkB => ?_, fun c' hc' => ?_⟩
  · refine sub_eq_zero.1 ((hy.sub (IsSolution.sum hf c)).eq_zero_of_window hA hB ha (fun i => ?_)
      hAk hkB)
    simp [← hM c i, congrFun hc i]
  · refine Matrix.mulVec_injective_iff_isUnit.2 hu (funext fun i => ?_)
    rw [hM, congrFun hc i, hc' (m + i) (by omega) (by have := i.2; omega)]

/-- A Casoratian that is non-zero at one argument is non-zero at all arguments of a stretch around
it on which neither outer coefficient vanishes. -/
theorem casoratian_ne_zero_of_casoratian_ne_zero (hf : ∀ j, IsSolution a q (f j))
    (hA : A ≤ m) (hB : m ≤ B)
    (ha : ∀ n, A ≤ n → n < B → coefficientAt q (q ^ n) (a 0) ≠ 0 ∧
      coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0)
    (hdet : (Matrix.of fun i j : Fin r => f j (m + i)).det ≠ 0) {n : ℤ} (hAn : A ≤ n)
    (hnB : n ≤ B) : (Matrix.of fun i j : Fin r => f j (n + i)).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hsol := IsSolution.sum hf c
  have hzero : ∀ i : Fin r, (fun k => ∑ j, c j * f j k) (m + i) = 0 := fun i =>
    hsol.eq_zero_of_window hAn hnB ha (fun l => by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc l) (by omega)
      (by have := i.2; omega)
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.1
    ⟨c, hc0, funext fun i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using hzero i⟩)

/-- A Casoratian that is non-zero at `m` makes the members give the values of every sequence on
the window at `m`. -/
theorem exists_combination_of_casoratian_ne_zero
    (hdet : (Matrix.of fun i j : Fin r => f j (m + i)).det ≠ 0) (v : Fin r → ℂ) :
    ∃ c : Fin r → ℂ, ∀ i : Fin r, v i = ∑ j, c j * f j (m + i) := by
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet))) v
  exact ⟨c, fun i => by simp [← congrFun hc i, Matrix.mulVec, dotProduct, mul_comm]⟩

/-- Sequences whose Casoratian is non-zero at some argument are linearly independent. -/
theorem linearIndependent_of_casoratian_ne_zero
    (hdet : (Matrix.of fun i j : Fin r => f j (m + i)).det ≠ 0) : LinearIndependent ℂ f :=
  Fintype.linearIndependent_iff.2 fun g hg => congrFun <| by
    by_contra hne
    refine hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨g, hne, funext fun i => ?_⟩)
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg (m + i)

/-- Solutions whose Casoratian vanishes nowhere meet both clauses of a fundamental system. -/
theorem clauses_of_casoratian_ne_zero
    (h : ∀ m : ℤ, (Matrix.of fun i j : Fin r => f j (m + i)).det ≠ 0) :
    LinearIndependent ℂ f ∧ ∀ y : ℤ → ℂ, IsSolution a q y → ∀ m : ℤ,
      ∃ c : Fin r → ℂ, ∀ i : Fin r, y (m + i) = ∑ j, c j * f j (m + i) :=
  ⟨linearIndependent_of_casoratian_ne_zero (h 0), fun y _ m =>
    exists_combination_of_casoratian_ne_zero (h m) fun i => y (m + i)⟩

/-- Where no outer coefficient vanishes, independent solutions have a non-zero Casoratian at every
argument. -/
theorem casoratian_ne_zero_of_linearIndependent (hf : ∀ j, IsSolution a q (f j))
    (hli : LinearIndependent ℂ f)
    (ha : ∀ n : ℤ,
      coefficientAt q (q ^ n) (a 0) ≠ 0 ∧ coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0)
    (m : ℤ) : (Matrix.of fun i j : Fin r => f j (m + i)).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c (funext fun k => ?_)))
  have := (IsSolution.sum hf c).eq_zero_of_window (A := min m k) (B := max m k + 1) (m := m)
    (min_le_left _ _) (by omega) (fun n _ _ => ha n)
    (fun i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i) (k := k)
    (min_le_right _ _) (by omega)
  simpa using this

/-- For a fundamental system of an equation without zeros of the outer coefficients the Casoratian
vanishes nowhere. -/
theorem IsFundamentalSystem.casoratian_ne_zero {U : Set ℂ} {F : Fin r → ℂ → ℤ → ℂ}
    (hF : IsFundamentalSystem a U F) (hq : (q : ℂ) ∈ U)
    (ha : ∀ n : ℤ,
      coefficientAt q (q ^ n) (a 0) ≠ 0 ∧ coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0)
    (m : ℤ) : (Matrix.of fun i j : Fin r => F j q (m + i)).det ≠ 0 :=
  casoratian_ne_zero_of_linearIndependent (hF.2 q hq).1 (hF.2 q hq).2.1 ha m

/-- A fundamental system of an equation without zeros of the outer coefficients is a basis of the
solutions. -/
theorem IsFundamentalSystem.existsUnique_combination {U : Set ℂ} {F : Fin r → ℂ → ℤ → ℂ}
    (hF : IsFundamentalSystem a U F) (hq : (q : ℂ) ∈ U)
    (ha : ∀ n : ℤ,
      coefficientAt q (q ^ n) (a 0) ≠ 0 ∧ coefficientAt q (q ^ n) (a (Fin.last r)) ≠ 0)
    (hy : IsSolution a q y) : ∃! c : Fin r → ℂ, ∀ k, y k = ∑ j, c j * F j q k := by
  have hsol := (hF.2 q hq).1
  have hbase : ∀ N : ℕ, ∃! c : Fin r → ℂ, ∀ k, 0 - (N : ℤ) ≤ k → k < 0 + (N : ℤ) + r →
      y k = ∑ j, c j * F j q k := fun N =>
    existsUnique_combination_of_casoratian_ne_zero hsol (by omega) (by omega)
      (fun n _ _ => ha n) (hF.casoratian_ne_zero hq ha 0) hy
  obtain ⟨c, hc, hcu⟩ := hbase 0
  refine ⟨c, fun k => ?_, fun c' hc' => hcu c' fun k _ _ => hc' k⟩
  obtain ⟨d, hd, -⟩ := hbase k.natAbs.succ
  rw [hd k (by omega) (by omega), hcu d fun k _ _ => hd k (by omega) (by omega)]

end QDifference

end
