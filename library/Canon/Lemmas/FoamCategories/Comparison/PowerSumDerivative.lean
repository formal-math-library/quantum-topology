/-
Derivatives of power sums in elementary symmetric polynomials.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.PowerSum
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The telescoping quotients on the diagonal

On the diagonal a telescoping quotient is a partial derivative, and the partial derivative of the
power sum `p_{N+1}` by `e_j` is `± (N + 1) e_{N+1-j}` modulo the elementary symmetric polynomials
before `e_{N+1-j}`.

* `FoamCat.telescopingQuotient_self`: the diagonal.
* `FoamCat.pderiv_powerSumInElementary_sub_mem`: the derivative of the power sum.
-/

open MvPolynomial

namespace FoamCat

variable {k : Type*} [CommRing k]

/-- The chain rule. -/
theorem pderiv_aeval {σ τ : Type*} [Fintype τ] (g : τ → MvPolynomial σ k) (i : σ)
    (P : MvPolynomial τ k) :
    pderiv i (aeval g P) = ∑ j, aeval g (pderiv j P) * pderiv i (g j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, pderiv_X, Pi.single_apply, apply_ite (aeval g), map_zero, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Difference quotients commute with ring homomorphisms. -/
theorem map_differenceQuotient {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (p : Polynomial A) (a b : A) :
    φ (p.differenceQuotient a b) = (p.map φ).differenceQuotient (φ a) (φ b) := by
  rw [Polynomial.differenceQuotient, Polynomial.differenceQuotient, ← Polynomial.eval_map_apply,
    Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C _)]
  simp

/-- A difference quotient on the diagonal is the derivative. -/
theorem differenceQuotient_self {A : Type*} [CommRing A] (p : Polynomial A) (a : A) :
    p.differenceQuotient a a = p.derivative.eval a := by
  have h := congrArg (fun q => q.derivative.eval a)
    ((Polynomial.mul_divByMonic_eq_iff_isRoot (a := a) (p := p - Polynomial.C (p.eval a))).2
      (by simp))
  simpa [Polynomial.differenceQuotient] using h

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {m : ℕ}

/-- Telescoping quotients commute with homomorphisms of algebras. -/
theorem map_telescopingQuotient (φ : A →ₐ[k] B) (h : MvPolynomial (Fin m) k) (a b : Fin m → A)
    (i : Fin m) :
    φ (telescopingQuotient k h a b i) = telescopingQuotient k h (φ ∘ a) (φ ∘ b) i := by
  rw [telescopingQuotient, ← AlgHom.coe_toRingHom, map_differenceQuotient, telescopingQuotient]
  congr 1
  rw [← Polynomial.coe_mapRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_) h
  · simp [Polynomial.algebraMap_apply]
  · rcases lt_trichotomy j i with h' | h' | h'
    · simp [h']
    · simp [h']
    · simp [h'.not_gt, h'.ne']

/-- A telescoping quotient on the diagonal is the partial derivative. -/
theorem telescopingQuotient_self (h : MvPolynomial (Fin m) k) (a : Fin m → A) (i : Fin m) :
    telescopingQuotient k h a a i = aeval a (pderiv i h) := by
  set v : Fin m → Polynomial A :=
    fun j => if j < i then Polynomial.C (a j) else if j = i then Polynomial.X
      else Polynomial.C (a j) with hv
  have hev : ∀ q : MvPolynomial (Fin m) k, (aeval v q).eval (a i) = aeval a q := fun q => by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.coe_restrictScalars' (R := k)
      (Polynomial.aeval (a i)), ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun g => aeval g q) (_root_.funext fun j => ?_)
    simp only [hv, AlgHom.coe_restrictScalars', Polynomial.coe_aeval_eq_eval]
    split_ifs with h₁ h₂ <;> simp [*]
  rw [telescopingQuotient, differenceQuotient_self]
  show (aeval v h).derivative.eval (a i) = _
  induction h using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, hev, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
    congr 1
    · simp only [hv]
      split_ifs with h₁ h₂ <;> simp [*]
    · simp only [hv, pderiv_X, Pi.single_apply]
      rcases lt_trichotomy l i with h₁ | h₁ | h₁
      · simp [h₁, h₁.ne]
      · simp [h₁]
      · simp [h₁.not_gt, h₁.ne']

variable (k)

/-- Newton's identity in the elementary symmetric polynomials. -/
theorem powerSumInElementary_newton (r n : ℕ) :
    powerSumInElementary k r n =
      (-1 : MvPolynomial (Fin r) k) ^ n * ((n + 1 : ℕ) : MvPolynomial (Fin r) k) *
          (if h : n < r then X ⟨n, h⟩ else 0) +
        ∑ l : Fin r, if (l : ℕ) < n then
          (-1) ^ (l : ℕ) * X l * powerSumInElementary k r (n - 1 - l) else 0 := by
  refine powerSumInElementary_unique k ?_
  have hX : ∀ h : ℕ, aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1))
      (if hh : h < r then (X ⟨h, hh⟩ : MvPolynomial (Fin r) k) else 0) =
        esymm (Fin r) k (h + 1) := fun h => by
    split_ifs with hh
    · simp
    · rw [map_zero, esymm, Finset.powersetCard_eq_empty.2 (by simp; omega), Finset.sum_empty]
  rw [map_add, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, hX, map_sum,
    psum_eq_mul_esymm_sub_sum _ _ (n + 1) (Nat.succ_pos n), sub_eq_add_neg,
    show n + 1 + 1 = n + 2 from rfl, pow_add, neg_one_sq, mul_one]
  congr 1
  simp only [apply_ite (aeval fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)), map_mul, map_pow,
    map_neg, map_one, map_zero, aeval_X, aeval_esymm_powerSum]
  rw [← Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range
    (fun l => if l < n then (-1 : MvPolynomial (Fin r) k) ^ l * esymm (Fin r) k (l + 1) *
      psum (Fin r) k (n - 1 - l + 1) else 0), Finset.sum_filter]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ' _ (n + 1),
    Finset.sum_range_succ]
  simp only [Set.mem_Ioo, lt_self_iff_false, and_false, false_and, if_false, add_zero]
  have hhigh : ∀ l, r ≤ l → esymm (Fin r) k (l + 1) = 0 := fun l hl => by
    rw [esymm, Finset.powersetCard_eq_empty.2 (by simp; omega), Finset.sum_empty]
  rw [Finset.sum_subset (Finset.range_mono (le_max_left r n)) fun l _ hl => by
      rw [hhigh l (by simpa using hl), mul_zero, zero_mul, ite_self],
    Finset.sum_subset (Finset.range_mono (le_max_right r n)) fun l _ hl => by
      simp only [Finset.mem_range, not_lt] at hl
      rw [if_neg (by omega)]]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l < n
  · rw [if_pos hl, if_pos ⟨l.succ_pos, by omega⟩, show n + 1 - (l + 1) = n - 1 - l + 1 by omega,
      pow_succ]
    ring
  · rw [if_neg hl, if_neg (by omega)]

/-- The derivative of the power sum `p_{N+1}` by `e_j` is `± (N + 1) e_{N+1-j}` modulo the
elementary symmetric polynomials before `e_{N+1-j}`. -/
theorem pderiv_powerSumInElementary_sub_mem {r N : ℕ} (i j : Fin r) (hij : (i : ℕ) + j + 1 = N) :
    pderiv j (powerSumInElementary k r N) -
        (-1) ^ (N + 1) * ((N + 1 : ℕ) : MvPolynomial (Fin r) k) * X i ∈
      Ideal.span (X '' {l : Fin r | l < i}) := by
  classical
  let φ : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k :=
    aeval fun l => if l < i then 0 else X l
  have hφ : ∀ p : MvPolynomial (Fin r) k, p - φ p ∈ Ideal.span (X '' {l : Fin r | l < i}) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p l hp =>
      rw [map_mul, show φ (X l) = if l < i then 0 else X l by simp [φ]]
      split_ifs with hl
      · rw [mul_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, hl, rfl⟩)
      · rw [← sub_mul]
        exact Ideal.mul_mem_right _ _ hp
  have hsum : ∀ n ≤ i.val, φ (powerSumInElementary k r n) =
      if n = i then
        (-1 : MvPolynomial (Fin r) k) ^ n * ((n + 1 : ℕ) : MvPolynomial (Fin r) k) * X i
      else 0 := by
    intro n hn
    rw [powerSumInElementary_newton, map_add, map_sum, Finset.sum_eq_zero fun l _ => ?_, add_zero,
      dif_pos (lt_of_le_of_lt hn i.isLt), map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    · simp only [φ, aeval_X, Fin.lt_def]
      split_ifs with h₁ h₂ h₃ <;> first | omega | simp
      subst h₃
      simp
    · split_ifs with hl
      · simp [φ, show l < i from Fin.lt_def.2 (by omega)]
      · exact map_zero _
  have hder : ∀ n ≤ N, φ (pderiv j (powerSumInElementary k r n)) =
      if n = j then (-1 : MvPolynomial (Fin r) k) ^ n * ((n + 1 : ℕ) : MvPolynomial (Fin r) k) else
        if n = N then (-1) ^ (N + 1) * ((N + 1 : ℕ) : MvPolynomial (Fin r) k) * X i else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rw [powerSumInElementary_newton, map_add (pderiv j), map_sum (pderiv j), map_add φ,
        map_sum φ]
      have hfirst : φ (pderiv j ((-1) ^ n * ((n + 1 : ℕ) : MvPolynomial (Fin r) k) *
          if h : n < r then X ⟨n, h⟩ else 0)) =
          if n = j then (-1) ^ n * ((n + 1 : ℕ) : MvPolynomial (Fin r) k) else 0 := by
        have hc : pderiv j
            ((-1 : MvPolynomial (Fin r) k) ^ n * ((n + 1 : ℕ) : MvPolynomial (Fin r) k)) = 0 := by
          simp
        rw [pderiv_mul, hc, zero_mul, zero_add]
        split_ifs with h₁ h₂ h₂
        · rw [show (⟨n, h₁⟩ : Fin r) = j from Fin.ext h₂]
          simp
        · simp [Fin.ext_iff, h₂]
        · exact absurd (h₂ ▸ j.isLt) h₁
        · simp
      have hterm : ∀ l : Fin r, φ (pderiv j (if (l : ℕ) < n then
            (-1) ^ (l : ℕ) * X l * powerSumInElementary k r (n - 1 - l) else 0)) =
          (if l = j ∧ n = N then
            (-1) ^ (N + 1) * ((i + 1 : ℕ) : MvPolynomial (Fin r) k) * X i else 0) +
          if l = i ∧ n = N then
            (-1) ^ (N + 1) * ((j + 1 : ℕ) : MvPolynomial (Fin r) k) * X i else 0 := by
        intro l
        by_cases hl : (l : ℕ) < n
        · have hsign : (-1 : MvPolynomial (Fin r) k) ^ (N + 1) =
              (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) := by
            rw [← hij, pow_succ, pow_succ, pow_add]
            ring
          have hX : φ (X l) = if l < i then 0 else X l := by simp [φ]
          rw [if_pos hl, pderiv_mul, pderiv_mul]
          simp only [pderiv_pow, map_neg, neg_zero, mul_zero, zero_mul, zero_add,
            Derivation.map_one_eq_zero, pderiv_X, map_add, map_mul, map_pow, map_one, hX]
          refine congrArg₂ (· + ·) ?_ ?_
          · by_cases hlj : l = j
            · subst hlj
              rw [Pi.single_eq_same, map_one, mul_one, hsum _ (by omega)]
              by_cases hnN : n = N
              · subst n
                rw [if_pos (by omega), if_pos ⟨rfl, rfl⟩, show N - 1 - l = i.val by omega, hsign]
                ring
              · rw [if_neg (by omega), if_neg (by simp [hnN]), mul_zero]
            · simp [hlj]
          · rw [ih _ (by omega) (by omega)]
            by_cases hli : l = i
            · subst hli
              rw [if_neg (lt_irrefl _)]
              by_cases hnN : n = N
              · subst n
                rw [if_pos (by omega), if_pos ⟨rfl, rfl⟩, show N - 1 - l = j.val by omega, hsign]
                ring
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [hnN]), mul_zero]
            · rw [if_neg (show ¬(l = i ∧ n = N) by simp [hli])]
              rcases lt_or_gt_of_ne hli with h | h
              · simp [h]
              · have := Fin.lt_def.1 h
                rw [if_neg h.not_gt, if_neg (by omega), if_neg (by omega), mul_zero]
        · have h₃ : ¬(l = j ∧ n = N) := fun h => hl (by rw [h.1, h.2]; omega)
          have h₄ : ¬(l = i ∧ n = N) := fun h => hl (by rw [h.1, h.2]; omega)
          simp [if_neg hl, h₃, h₄]
      rw [hfirst, Finset.sum_congr rfl fun l _ => hterm l]
      simp only [Finset.sum_add_distrib]
      by_cases hnN : n = N
      · subst n
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← hij]
        push_cast
        ring
      · simp [hnN]
  have hne : N ≠ j := by omega
  have h := hφ (pderiv j (powerSumInElementary k r N))
  rwa [hder N le_rfl, if_neg hne, if_pos rfl] at h

end FoamCat
