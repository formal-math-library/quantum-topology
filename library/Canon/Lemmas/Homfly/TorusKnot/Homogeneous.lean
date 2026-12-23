/-
The degrees of framed products and their cumulants in power sums.
-/
import Canon.Lemmas.Homfly.TorusKnot.Insertion
import Canon.Lemmas.SymmetricFunction.PowerSumBasis

/-!
# Degrees of framed products

With `p_k` of degree `k` the vertex operator of index `n` raises the degree by `n`: the shift
replaces a part of degree `j` by the `j`-th power of its variable and the vertex puts `n + j` back.
So a framed product and its cumulant are homogeneous of degree the sum of their exponents.

## Main results

* `Homfly.TorusKnot.isWeightedHomogeneous_vertexOp`: the degree of a vertex operator.
* `Homfly.TorusKnot.isWeightedHomogeneous_cumulant_gPos`: the degree of a cumulant.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace Homfly.TorusKnot

section Ring

variable {R : Type*} [CommRing R]

/-- The coefficient of `z^j` has degree `d - j`, and there are none beyond `z^d`. -/
def IsShiftHomogeneous (P : Polynomial (MvPolynomial ℕ R)) (d : ℕ) : Prop :=
  ∀ j, P.coeff j = 0 ∨ ∃ e, e + j = d ∧ IsWeightedHomogeneous partWeight (P.coeff j) e

/-- The unit has degree `0`. -/
theorem IsShiftHomogeneous.one : IsShiftHomogeneous (1 : Polynomial (MvPolynomial ℕ R)) 0 := by
  intro j
  rcases eq_or_ne j 0 with rfl | hj
  · exact Or.inr ⟨0, rfl, by simpa using isWeightedHomogeneous_one R partWeight⟩
  · exact Or.inl (by simp [Polynomial.coeff_one, hj])

/-- Sums of the same degree. -/
theorem IsShiftHomogeneous.add {P Q : Polynomial (MvPolynomial ℕ R)} {d : ℕ}
    (hP : IsShiftHomogeneous P d) (hQ : IsShiftHomogeneous Q d) :
    IsShiftHomogeneous (P + Q) d := by
  intro j
  rw [Polynomial.coeff_add]
  rcases hP j with hp | ⟨e, he, hp⟩
  · rw [hp, zero_add]
    exact hQ j
  · rcases hQ j with hq | ⟨e', he', hq⟩
    · exact Or.inr ⟨e, he, by rwa [hq, add_zero]⟩
    · obtain rfl : e' = e := by omega
      exact Or.inr ⟨e', he, hp.add hq⟩

/-- Degrees add under products. -/
theorem IsShiftHomogeneous.mul {P Q : Polynomial (MvPolynomial ℕ R)} {d d' : ℕ}
    (hP : IsShiftHomogeneous P d) (hQ : IsShiftHomogeneous Q d') :
    IsShiftHomogeneous (P * Q) (d + d') := by
  intro j
  by_cases hj : j ≤ d + d'
  · refine Or.inr ⟨d + d' - j, Nat.sub_add_cancel hj, ?_⟩
    rw [Polynomial.coeff_mul]
    refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases hP x.1 with hp | ⟨e, he, hp⟩
    · simpa [hp] using isWeightedHomogeneous_zero R partWeight _
    rcases hQ x.2 with hq | ⟨e', he', hq⟩
    · simpa [hq] using isWeightedHomogeneous_zero R partWeight _
    have h : e + e' = d + d' - j := by omega
    exact h ▸ hp.mul hq
  · refine Or.inl ?_
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases hP x.1 with hp | ⟨e, he, hp⟩
    · rw [hp, zero_mul]
    rcases hQ x.2 with hq | ⟨e', he', hq⟩
    · rw [hq, mul_zero]
    omega

/-- Powers multiply degrees. -/
theorem IsShiftHomogeneous.pow {P : Polynomial (MvPolynomial ℕ R)} {d : ℕ}
    (hP : IsShiftHomogeneous P d) (k : ℕ) : IsShiftHomogeneous (P ^ k) (k * d) := by
  induction k with
  | zero => simpa using IsShiftHomogeneous.one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

/-- Homogeneous terms of equal total degree have a homogeneous sum over splittings. -/
theorem isWeightedHomogeneous_splitSum {α : Type*} (size : α → ℕ) :
    ∀ (K : List α) (F : List α → List α → MvPolynomial ℕ R) (n : ℕ),
      (∀ S T, (S.map size).sum + (T.map size).sum = (K.map size).sum →
        IsWeightedHomogeneous partWeight (F S T) n) →
      IsWeightedHomogeneous partWeight (splitSum K F) n
  | [], F, n, h => by
    rw [splitSum_nil]
    exact h _ _ (by simp)
  | x :: K, F, n, h => by
    rw [splitSum_cons]
    exact (isWeightedHomogeneous_splitSum size K _ n fun S T hST => h _ _ (by simp; omega)).add
      (isWeightedHomogeneous_splitSum size K _ n fun S T hST => h _ _ (by simp; omega))

end Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The vertex has the degree of its index. -/
theorem isWeightedHomogeneous_vertexCoeff (a : R) (n : ℕ) :
    IsWeightedHomogeneous partWeight (vertexCoeff a n) n := by
  have h : vertexCoeff a n =
      aeval (fun j : ℕ => C (varsigma (((j + 1 : ℕ) : R) * a)) * X j)
        (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) n) := by
    rw [map_completeOfPowerSum, vertexCoeff]
    exact completeOfPowerSum_congr (fun k hk => by
      rw [aeval_X, Nat.sub_add_cancel hk]) n
  rw [h]
  exact isWeightedHomogeneous_aeval (fun j => (isWeightedHomogeneous_X _ partWeight j).C_mul _)
    (isWeightedHomogeneous_completeOfPowerSum n)

/-- The shift splits the degree between `z` and what remains. -/
theorem isShiftHomogeneous_shift (a : R) {G : MvPolynomial ℕ (LaurentSeries R)} {d : ℕ}
    (hG : IsWeightedHomogeneous partWeight G d) : IsShiftHomogeneous (shift a G) d := by
  classical
  have hbase : ∀ j, IsShiftHomogeneous (Polynomial.C (X j : MvPolynomial ℕ (LaurentSeries R)) +
      Polynomial.C (C (varsigma (((j + 1 : ℕ) : R) * a))) * Polynomial.X ^ (j + 1))
      (partWeight j) := fun j => by
    refine IsShiftHomogeneous.add (fun i => ?_) fun i => ?_
    · rcases eq_or_ne i 0 with rfl | hi
      · exact Or.inr ⟨partWeight j, rfl, by
        rw [Polynomial.coeff_C_zero]
        exact isWeightedHomogeneous_X _ partWeight j⟩
      · exact Or.inl (by simp [Polynomial.coeff_C, hi])
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · exact Or.inr ⟨0, by simp [partWeight, hi], isWeightedHomogeneous_C _ _⟩
      · exact Or.inl rfl
  rw [shift, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (IsShiftHomogeneous · d) (fun _ _ => IsShiftHomogeneous.add)
    (fun _ => Or.inl (by simp)) fun μ hμ => ?_
  rw [← hG (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum]
  have hC : IsShiftHomogeneous
      (Polynomial.C (C (coeff μ G) : MvPolynomial ℕ (LaurentSeries R))) 0 := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · exact Or.inr ⟨0, rfl, by simpa using isWeightedHomogeneous_C partWeight (coeff μ G)⟩
    · exact Or.inl (by simp [Polynomial.coeff_C, hi])
  rw [← zero_add (∑ j ∈ μ.support, μ j • partWeight j)]
  refine IsShiftHomogeneous.mul (by simpa using hC) ?_
  induction μ.support using Finset.induction_on with
  | empty => simpa using IsShiftHomogeneous.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ((hbase j).pow (μ j)).mul ih

/-- **The degree of a vertex operator.** -/
theorem isWeightedHomogeneous_vertexOp (a : R) (n : ℕ) {G : MvPolynomial ℕ (LaurentSeries R)}
    {d : ℕ} (hG : IsWeightedHomogeneous partWeight G d) :
    IsWeightedHomogeneous partWeight (vertexOp a (n : ℤ) G) (n + d) := by
  show IsWeightedHomogeneous partWeight
    ((shift a G).sum fun j c => vertexCoeffInt a ((n : ℤ) + j) * c) _
  rw [Polynomial.sum_def]
  refine IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  obtain h | ⟨e, he, h⟩ := isShiftHomogeneous_shift a hG j
  · exact absurd h (Polynomial.mem_support_iff.1 hj)
  · rw [vertexCoeffInt, if_pos (by omega), show ((n : ℤ) + j).toNat = n + j by omega,
      show n + d = (n + j) + e by omega]
    exact (isWeightedHomogeneous_vertexCoeff a (n + j)).mul h

/-- A framed product has the degree of the sum of its exponents. -/
theorem isWeightedHomogeneous_gPos (f : ℂ) (K : List ℕ+) :
    IsWeightedHomogeneous partWeight (gPos f K) (K.map PNat.val).sum := by
  induction K with
  | nil => simpa [gPos_nil] using isWeightedHomogeneous_one (LaurentSeries ℂ) partWeight
  | cons k K ih =>
    rw [gPos, toInts, List.map_cons, framedProduct_cons, List.map_cons, List.sum_cons]
    exact (isWeightedHomogeneous_vertexOp _ _ ih).C_mul _

/-- **A cumulant has the degree of the sum of its exponents.** -/
theorem isWeightedHomogeneous_cumulant_gPos (f : ℂ) (m : ℕ+) (K : List ℕ+) :
    IsWeightedHomogeneous partWeight (cumulant (gPos f) m K)
      ((m : ℕ) + (K.map PNat.val).sum) := by
  induction hn : K.length using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    subst hn
    rw [cumulant, connectedPart_eq]
    refine IsWeightedHomogeneous.sub ?_ ?_
    · simpa using isWeightedHomogeneous_gPos f (m :: K)
    · have hlen : ∀ S T : List ℕ+, S.length + T.length = K.length →
          (if T = [] then 0 else connectedPart (fun S => gPos f (m :: S)) (gPos f) S * gPos f T) =
          if S.length < K.length then cumulant (gPos f) m S * gPos f T else 0 := fun S T h => by
        rcases T with _ | ⟨t, T⟩
        · rw [if_pos rfl, if_neg (by simp at h; omega)]
        · rw [if_neg (by simp), if_pos (by simp at h; omega)]
          rfl
      rw [splitSum_congr hlen]
      refine isWeightedHomogeneous_splitSum PNat.val K _ _ fun S T hST => ?_
      split_ifs with hS
      · rw [← hST, ← add_assoc]
        exact (ih _ hS S rfl).mul (isWeightedHomogeneous_gPos f T)
      · exact isWeightedHomogeneous_zero _ _ _

end Homfly.TorusKnot
