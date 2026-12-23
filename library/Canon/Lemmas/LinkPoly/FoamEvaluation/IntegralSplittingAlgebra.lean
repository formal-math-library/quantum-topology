/-
Inverting a product through an integral middle.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesTransfer
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.CharP.Algebra

/-!
# Inverting a product through an integral middle

Let `C` and `X` be rectangular matrices of rational functions for which `X * C` is a matrix of
integral symmetric polynomials that respects weights.  The characteristic polynomial of `X * C`
then has integers as coefficients, and so has that of `C * X`.  If the determinant of `C * X`
is invertible, the identity is `C * Q * X` with `Q` of the same kind, by Cayley–Hamilton.

* `GlFoam.exists_int_charpoly_coeff`: the coefficients are integers.
* `GlFoam.exists_middle_inverse`: the inverse through the middle.
* `GlFoam.det_mul_eq_one_or_neg_one`: the test for an invertible determinant modulo primes.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open Polynomial (X C)

variable {N : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of the characteristic polynomial of a matrix that respects weights have
degree zero. -/
theorem isSymDegree_charpoly_coeff (P : Matrix ι ι (SymPoly N ℤ)) (d : ι → ℤ)
    (hP : ∀ a b, IsSymDegree (P a b) (d a - d b)) (i : ℕ) :
    IsSymDegree (P.charpoly.coeff i) 0 := by
  classical
  have hentry : ∀ a b j, IsSymDegree ((Matrix.charmatrix P a b).coeff j) (d a - d b) := by
    intro a b j
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, sub_eq_add_neg]
    refine IsSymDegree.add ?_ (IsSymDegree.neg ?_)
    · rw [Matrix.diagonal_apply]
      split_ifs with hab
      · subst hab
        rw [sub_self, Polynomial.coeff_X]
        split_ifs
        exacts [IsSymDegree.one, IsSymDegree.zero _]
      · rw [Polynomial.coeff_zero]
        exact IsSymDegree.zero _
    · rw [Polynomial.coeff_C]
      split_ifs
      exacts [hP a b, IsSymDegree.zero _]
  have hprod : ∀ (σ : Equiv.Perm ι) (s : Finset ι) j,
      IsSymDegree ((∏ x ∈ s, Matrix.charmatrix P (σ x) x).coeff j) (∑ x ∈ s, (d (σ x) - d x)) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty =>
      intro j
      rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
      split_ifs
      exacts [IsSymDegree.one, IsSymDegree.zero _]
    | insert a s ha ih =>
      intro j
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
      exact IsSymDegree.sum _ _ fun x _ => (hentry _ _ _).mul (ih _)
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine IsSymDegree.sum _ _ fun σ _ => ?_
  have h := hprod σ Finset.univ i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ d, sub_self] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · simpa using h
  · simpa using h.neg

variable {m : Type*} [Fintype m] [DecidableEq m]
  (U : Matrix m ι (RatFunInt N))
  (V : Matrix ι m (RatFunInt N)) (P : Matrix ι ι (SymPoly N ℤ))
  (d : ι → ℤ)

/-- **Integral coefficients.**  If `V * U` is a matrix of integral symmetric polynomials that
respects weights, the characteristic polynomial of `U * V` has integers as coefficients. -/
theorem exists_int_charpoly_coeff (hP : ∀ a b, IsSymDegree (P a b) (d a - d b))
    (hVU : V * U = P.map (algebraMap (SymPoly N ℤ) (RatFunInt N))) (i : ℕ) :
    ∃ z : ℤ, (U * V).charpoly.coeff i = z := by
  have key := congrArg (fun q => Polynomial.coeff q (i + Fintype.card ι))
    (Matrix.charpoly_mul_comm' U V)
  simp only [Polynomial.coeff_X_pow_mul] at key
  rw [key, hVU, ← RingHom.mapMatrix_apply]
  rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_X_pow_mul']
  split_ifs
  · rw [Polynomial.coeff_map, (isSymDegree_charpoly_coeff P d hP _).eq_algebraMap]
    exact ⟨_, by rw [eq_intCast, map_intCast]⟩
  · exact ⟨0, by simp⟩

omit [DecidableEq m] in
/-- The matrices that respect weights are closed under powers. -/
theorem isSymDegree_pow (hP : ∀ a b, IsSymDegree (P a b) (d a - d b)) :
    ∀ (n : ℕ) a b, IsSymDegree ((P ^ n) a b) (d a - d b) := by
  intro n
  induction n with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    split_ifs with hab
    · subst hab
      rw [sub_self]
      exact IsSymDegree.one
    · exact IsSymDegree.zero _
  | succ n ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    refine IsSymDegree.sum _ _ fun c _ => ?_
    convert (ih a c).mul (hP c b) using 1
    ring

/-- **The inverse through the middle.**  If moreover the determinant of `U * V` is `1` or `-1`,
the identity is `U * Q * V` with `Q` integral and respecting the weights. -/
theorem exists_middle_inverse (hP : ∀ a b, IsSymDegree (P a b) (d a - d b))
    (hVU : V * U = P.map (algebraMap (SymPoly N ℤ) (RatFunInt N)))
        (hdet : (U * V).det = 1 ∨ (U * V).det = -1) :
    ∃ Q : Matrix ι ι (SymPoly N ℤ), (∀ a b, IsSymDegree (Q a b) (d a - d b)) ∧
      U * Q.map (algebraMap (SymPoly N ℤ) (RatFunInt N)) * V = 1 := by
  classical
  choose z hz using exists_int_charpoly_coeff U V P d hP hVU
  set M := U * V with hM
  set n := Fintype.card m
  have hpow : ∀ j : ℕ, M ^ (j + 1) = U * (P ^ j).map (algebraMap (SymPoly N ℤ) (RatFunInt N)) * V
      := by
    intro j
    induction j with
    | zero => rw [pow_one, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ P, Matrix.map_mul, ← hVU, hM]
      simp only [Matrix.mul_assoc]
  have hCH : (0 : Matrix m m _) = ∑ j ∈ Finset.range n, z (j + 1) • M ^ (j + 1) + z 0 • 1 := by
    have h := Polynomial.aeval_eq_sum_range' (R := RatFunInt N)
      (p := M.charpoly) (n := n + 1) (by rw [M.charpoly_natDegree_eq_dim]; omega) M
    rw [Matrix.aeval_self_charpoly, Finset.sum_range_succ' (n := n)] at h
    simp only [hz, pow_zero, Int.cast_smul_eq_zsmul] at h
    exact h
  obtain ⟨ε, hε, hz0⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ z 0 = ε := by
    have h := M.det_eq_sign_charpoly_coeff
    rw [hz] at h
    refine ⟨z 0, ?_, rfl⟩
    have h2 : ((z 0 * z 0 : ℤ) : RatFunInt N) = (1 : ℤ) := by
      push_cast
      calc (z 0 : RatFunInt N) * z 0
          = ((-1) ^ n * (z 0 : _)) * ((-1) ^ n * (z 0 : _)) := by
            rw [mul_mul_mul_comm, ← pow_add, (Even.add_self n).neg_one_pow, one_mul]
        _ = M.det * M.det := by rw [h]
        _ = 1 := by rcases hdet with h' | h' <;> rw [h'] <;> ring
    have : CharZero (RatFunInt N) :=
      charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
        (RatFunInt N))
    exact Int.cast_injective (α := RatFunInt N) h2
  refine ⟨∑ j ∈ Finset.range n, (-(ε * z (j + 1))) • P ^ j, fun a b => ?_, ?_⟩
  · rw [Matrix.sum_apply]
    refine IsSymDegree.sum _ _ fun j _ => ?_
    rw [Matrix.smul_apply, zsmul_eq_mul]
    have hc : IsSymDegree (((-(ε * z (j + 1))) : ℤ) : SymPoly N ℤ) ((2 : ℤ) * (0 : ℕ)) := by
      refine IsSymDegree.of_isHomogeneous ?_
      rw [show (((-(ε * z (j + 1))) : ℤ) : SymPoly N ℤ).1 = MvPolynomial.C (-(ε * z (j + 1))) from
        by simp]
      exact MvPolynomial.isHomogeneous_C _ _
    convert hc.mul (isSymDegree_pow P d hP j a b) using 1
    simp
  · rw [hz0] at hCH
    rw [← RingHom.mapMatrix_apply, map_sum, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ (c : ℤ) (j : ℕ),
        U * (algebraMap (SymPoly N ℤ) (RatFunInt N)).mapMatrix (c • P ^ j) * V = c • M ^ (j + 1)
            := fun c j => by
      rw [map_zsmul, RingHom.mapMatrix_apply,
        ← Int.cast_smul_eq_zsmul (RatFunInt N), Matrix.mul_smul,
        Matrix.smul_mul, ← hpow, Int.cast_smul_eq_zsmul]
    rw [Finset.sum_congr rfl fun j _ => hterm (-(ε * z (j + 1))) j]
    simp only [neg_smul, mul_smul, Finset.sum_neg_distrib]
    rw [show ∑ j ∈ Finset.range n, ε • z (j + 1) • M ^ (j + 1) =
        ε • ∑ j ∈ Finset.range n, z (j + 1) • M ^ (j + 1) from
          (map_sum (zsmulAddGroupHom (α := Matrix m m (RatFunInt N)) ε)
            _ _).symm]
    rw [eq_neg_of_add_eq_zero_left hCH.symm, zsmul_neg, neg_neg, ← mul_zsmul, hε, one_zsmul]

/-- **The test modulo primes.**  A product of rectangular matrices with values at every reduction
modulo a prime, whose reductions have no kernel from the outer sides, has determinant `1` or `-1`
if that is an integer. -/
theorem det_mul_eq_one_or_neg_one {μ : Type*} [Fintype μ] [DecidableEq μ]
    (A : Matrix m μ (RatFunInt N))
    (B : Matrix μ m (RatFunInt N)) (e : m ≃ μ)
    (hz : ∃ z : ℤ, (A * B).det = z)
    (hA : ∀ (p : ℕ) [Fact p.Prime] a b, A a b ∈ specialisable (modPrimeHom N p))
    (hB : ∀ (p : ℕ) [Fact p.Prime] a b, B a b ∈ specialisable (modPrimeHom N p))
    (hAk : ∀ (p : ℕ) [Fact p.Prime] v,
      Matrix.vecMul v (A.map (specialValue (modPrimeHom N p))) = 0 → v = 0)
    (hBk : ∀ (p : ℕ) [Fact p.Prime] v,
      Matrix.mulVec (B.map (specialValue (modPrimeHom N p))) v = 0 → v = 0) :
    (A * B).det = 1 ∨ (A * B).det = -1 := by
  obtain ⟨z, hz⟩ := hz
  have key : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ z := by
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    let g := modPrimeHom N p
    let A' : Matrix m μ (specialisable g) := fun a b => ⟨A a b, hA p a b⟩
    let B' : Matrix μ m (specialisable g) := fun a b => ⟨B a b, hB p a b⟩
    have hAB : (A' * B').det = ⟨A * B |>.det, by rw [hz]; exact intCast_mem _ z⟩ := by
      refine Subtype.ext ?_
      show (specialisable g).subtype (A' * B').det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
      rfl
    have h1 : ((A.map (specialValue g)) * (B.map (specialValue g))).det = (z : _) := by
      have h := congrArg (specialiseHom g) hAB
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul] at h
      refine h.trans ?_
      rw [show (⟨(A * B).det, by rw [hz]; exact intCast_mem _ z⟩ : specialisable g) =
        (z : specialisable g) from Subtype.ext (by simpa using hz), map_intCast]
    rw [det_mul_eq_mul_det _ _ e] at h1
    have h2 : ((z : ℤ) : FractionRing (MvPolynomial (Fin N) (ZMod p))) = 0 := by
      rw [← map_intCast ((algebraMap (MvPolynomial (Fin N) (ZMod p))
        (FractionRing (MvPolynomial (Fin N) (ZMod p)))).comp MvPolynomial.C) z,
        (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hdvd, map_zero]
    exact mul_ne_zero (det_submatrix_ne_zero_of_vecMul _ e (hAk p))
      (det_submatrix_ne_zero_of_mulVec _ e (hBk p)) (h1.trans h2)
  have h1 : z.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact key p hp (Int.natCast_dvd.2 hdvd)
  rcases Int.natAbs_eq_iff.1 h1 with h | h <;> rw [hz, h]
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

end GlFoam
