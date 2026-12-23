/-
Moving integral splittings along relations between webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingAlgebra

/-!
# Integral splittings and relations

Let combinations of foams lead from shifted webs to a web and back, with as many colourings on
both sides, such that the stacks of their colour matrices have no kernel on the outer side modulo
any prime.  Splittings of the shifted webs then give one of the web, and a splitting of the web
gives one of every shifted web.  No sign of a weight enters: the two stacks compose to a matrix
whose determinant is an integer, and it is prime to every prime.

* `GlFoam.HasIntegralSplitting.of_relation`: from the shifted webs to the web.
* `GlFoam.HasIntegralSplitting.of_relation_summand`: from the web to a shifted web.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- The entries of a matrix of combinations of foams have values wherever the variables are kept
apart. -/
theorem mem_specialisable_of_mem_matrixPart {L : Type*} [Field L]
    {g : MvPolynomial (Fin N) ℤ →+* L}
    (hg : Function.Injective fun i : Fin N => g (MvPolynomial.X i)) {s : ℤ}
    {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N} (RatFunInt N)}
    (hM : M ∈ matrixPart N Γ Γ' s) (γ : {γ // γ ∈ Γ.colourings N})
    (γ' : {γ // γ ∈ Γ'.colourings N}) : M γ γ' ∈ specialisable g := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨p, n, W, -, -, -, rfl⟩ := hM
    exact mul_mem (algebraMap_mem_specialisable g p.1)
      (colourMatrix_mem_specialisable hg W γ.1 γ'.1)
  | zero => exact zero_mem _
  | add A B _ _ hA hB => exact add_mem hA hB
  | smul a A _ hA => exact zsmul_mem hA a

/-- A determinant up to sign is the constant coefficient of the characteristic polynomial. -/
theorem det_eq_intCast_of_coeff {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m (RatFunInt N)}
    {z : ℤ} (h : M.charpoly.coeff 0 = z) : ∃ w : ℤ, M.det = w :=
  ⟨(-1) ^ Fintype.card m * z, by rw [M.det_eq_sign_charpoly_coeff, h]; push_cast; rfl⟩

/-- The products in the two orders through indices of the same size have one determinant. -/
theorem det_mul_comm_of_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (RatFunInt N)) (B : Matrix n m (RatFunInt N)) (e : m ≃ n) : (A * B).det =
        (B * A).det := by
  rw [det_mul_eq_mul_det A B e, det_mul_eq_mul_det B A e.symm, mul_comm]
  congr 1
  · rw [← Matrix.det_submatrix_equiv_self e (B.submatrix id e.symm)]
    simp [Matrix.submatrix_submatrix, Function.comp_def]
    rfl
  · rw [← Matrix.det_submatrix_equiv_self e (A.submatrix e.symm id)]
    simp [Matrix.submatrix_submatrix, Function.comp_def]
    rfl

namespace HasIntegralSplitting

variable {ι : Type*} [Fintype ι] {Γs : ι → PlaneWeb} {s : ι → ℤ}
  (f : ∀ l, Matrix {γ // γ ∈ (Γs l).colourings N} {γ // γ ∈ Γ.colourings N}
    (RatFunInt N))
  (g : ∀ l, Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ (Γs l).colourings N}
    (RatFunInt N))
  (hf : ∀ l, f l ∈ matrixPart N (Γs l) Γ (s l)) (hg : ∀ l, g l ∈ matrixPart N Γ (Γs l) (-s l))
  (hcard : Fintype.card (Σ l, {γ // γ ∈ (Γs l).colourings N}) =
    Fintype.card {γ // γ ∈ Γ.colourings N})
  (hfk : ∀ (p : ℕ) [Fact p.Prime] (x : {γ // γ ∈ Γ.colourings N} →
      FractionRing (MvPolynomial (Fin N) (ZMod p))),
    (∀ l, Matrix.mulVec ((f l).map (specialValue (modPrimeHom N p))) x = 0) → x = 0)
  (hgk : ∀ (p : ℕ) [Fact p.Prime] (x : {γ // γ ∈ Γ.colourings N} →
      FractionRing (MvPolynomial (Fin N) (ZMod p))),
    (∀ l, Matrix.vecMul x ((g l).map (specialValue (modPrimeHom N p))) = 0) → x = 0)

include hf hg hcard hfk hgk

/-- The stacks compose to a determinant `1` or `-1`, if it is an integer. -/
theorem det_stack_eq_one_or_neg_one [DecidableEq {γ // γ ∈ Γ.colourings N}] {z : ℤ}
    (hz : ((Matrix.of fun γ (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) => g q.1 γ q.2) *
      Matrix.of fun (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) γ => f q.1 q.2 γ).det = z) :
    ((Matrix.of fun γ (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) => g q.1 γ q.2) *
      Matrix.of fun (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) γ => f q.1 q.2 γ).det = 1 ∨
    ((Matrix.of fun γ (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) => g q.1 γ q.2) *
      Matrix.of fun (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) γ => f q.1 q.2 γ).det = -1 := by
  classical
  refine det_mul_eq_one_or_neg_one _ _ (Fintype.equivOfCardEq hcard.symm) ⟨z, hz⟩
    (fun p _ a b => mem_specialisable_of_mem_matrixPart (injective_modPrimeHom_X N p) (hg _) a _)
    (fun p _ a b => mem_specialisable_of_mem_matrixPart (injective_modPrimeHom_X N p) (hf _) _ b)
    (fun p _ v hv => hgk p v fun l => funext fun γ => congrFun hv ⟨l, γ⟩)
    (fun p _ v hv => hfk p v fun l => funext fun γ => congrFun hv ⟨l, γ⟩)

/-- **From the shifted webs to the web.** -/
theorem of_relation (h : ∀ l, HasIntegralSplitting N (Γs l)) : HasIntegralSplitting N Γ := by
  classical
  choose n d C X hC hX hCX using h
  let U : Matrix {γ // γ ∈ Γ.colourings N} (Σ l, Fin (n l)) (RatFunInt N) :=
    Matrix.of fun γ q => (g q.1 * C q.1) γ q.2
  let V : Matrix (Σ l, Fin (n l)) {γ // γ ∈ Γ.colourings N} (RatFunInt N) :=
    Matrix.of fun q γ => (X q.1 * f q.1) q.2 γ
  let d' : (Σ l, Fin (n l)) → ℤ := fun q => d q.1 q.2 + s q.1
  have hU : ∀ q, (fun γ => U γ q) ∈ columnPart N Γ (-d' q) := fun q => by
    rw [show -d' q = -s q.1 + -d q.1 q.2 by simp only [d']; ring]
    exact mulVec_mem_columnPart (hg q.1) (hC q.1 q.2)
  have hV : ∀ q, V q ∈ rowPart N Γ (d' q) := fun q => vecMul_mem_rowPart (hX q.1 q.2) (hf q.1)
  choose P hP hPe using fun a b => exists_dotProduct_eq_isSymDegree (hV a) (hU b)
  have hVU : V * U = (Matrix.of P).map (algebraMap (SymPoly N ℤ) (RatFunInt N)) := Matrix.ext fun
      a b => (hPe a b).symm
  have hdeg : ∀ a b, IsSymDegree (Matrix.of P a b) (d' a - d' b) := fun a b => by
    rw [sub_eq_add_neg]
    exact hP a b
  have hUV : U * V = (Matrix.of fun γ (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) => g q.1 γ q.2) *
      Matrix.of fun (q : Σ l, {γ // γ ∈ (Γs l).colourings N}) γ => f q.1 q.2 γ := by
    ext γ γ'
    have e : ∀ l, g l * C l * (X l * f l) = g l * f l := fun l => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C l), hCX, Matrix.one_mul]
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun l _ => congrFun (congrFun (e l) γ) γ'
  obtain ⟨z, hz⟩ := exists_int_charpoly_coeff U V (Matrix.of P) d' hdeg hVU 0
  obtain ⟨w, hw⟩ := det_eq_intCast_of_coeff hz
  have hdet := det_stack_eq_one_or_neg_one f g hf hg hcard hfk hgk (hUV ▸ hw)
  rw [← hUV] at hdet
  obtain ⟨Q, hQ, hQe⟩ := exists_middle_inverse U V (Matrix.of P) d' hdeg hVU hdet
  refine of_fintype d' (U * Q.map (algebraMap (SymPoly N ℤ) (RatFunInt N))) V (fun b => ?_) hV hQe
  rw [show (fun γ => (U * Q.map (algebraMap (SymPoly N ℤ) (RatFunInt N))) γ b) = ∑ a,
      (algebraMap (SymPoly N ℤ) (RatFunInt N)) (Q a b) • fun γ => U γ a from funext fun γ => by
    rw [Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [show -d' b = -d' a + (d' a - d' b) by ring]
  exact smul_mem_columnPart (hQ a b) (hU a)

/-- **From the web to a shifted web.** -/
theorem of_relation_summand (h : HasIntegralSplitting N Γ) (l₀ : ι) :
    HasIntegralSplitting N (Γs l₀) := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := h
  let F : Matrix (Σ l, {γ // γ ∈ (Γs l).colourings N}) {γ // γ ∈ Γ.colourings N} (RatFunInt N) :=
    Matrix.of fun q γ => f q.1 q.2 γ
  let G : Matrix {γ // γ ∈ Γ.colourings N} (Σ l, {γ // γ ∈ (Γs l).colourings N}) (RatFunInt N) :=
    Matrix.of fun γ q => g q.1 γ q.2
  have hU : ∀ a l, (fun γ => (F * C) ⟨l, γ⟩ a) ∈ columnPart N (Γs l) (s l + -d a) := fun a l =>
    mulVec_mem_columnPart (hf l) (hC a)
  have hV : ∀ a l, (fun γ => (X * G) a ⟨l, γ⟩) ∈ rowPart N (Γs l) (d a + -s l) := fun a l =>
    vecMul_mem_rowPart (hX a) (hg l)
  choose P hP hPe using fun a b l => exists_dotProduct_eq_isSymDegree (hV a l) (hU b l)
  have hVU : X * G * (F * C) = (Matrix.of fun a b => ∑ l, P a b l).map
      (algebraMap (SymPoly N ℤ) (RatFunInt N)) :=
    Matrix.ext fun a b => by
      rw [Matrix.map_apply, Matrix.of_apply, map_sum, Matrix.mul_apply, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun l _ => (hPe a b l).symm
  have hdeg : ∀ a b, IsSymDegree ((Matrix.of fun a b => ∑ l, P a b l) a b) (d a - d b) :=
    fun a b => IsSymDegree.sum _ _ fun l _ => by
      convert hP a b l using 1
      ring
  have hUV : F * C * (X * G) = F * G := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hCX, Matrix.one_mul]
  obtain ⟨z, hz⟩ := exists_int_charpoly_coeff (F * C) (X * G) _ d hdeg hVU 0
  obtain ⟨w, hw⟩ := det_eq_intCast_of_coeff hz
  have e := det_mul_comm_of_equiv F G (Fintype.equivOfCardEq hcard)
  rw [hUV, e] at hw
  have hdet := det_stack_eq_one_or_neg_one f g hf hg hcard hfk hgk hw
  rw [← e, ← hUV] at hdet
  obtain ⟨Q, hQ, hQe⟩ := exists_middle_inverse (F * C) (X * G) _ d hdeg hVU hdet
  refine of_fintype (fun a => d a + -s l₀)
      (Matrix.of fun γ b => (F * C * Q.map (algebraMap (SymPoly N ℤ) (RatFunInt N))) ⟨l₀, γ⟩ b)
    (Matrix.of fun b γ => (X * G) b ⟨l₀, γ⟩) (fun b => ?_) (fun b => hV b l₀) ?_
  · rw [show (fun γ =>
      (Matrix.of fun γ b => (F * C * Q.map (algebraMap (SymPoly N ℤ) (RatFunInt N))) ⟨l₀, γ⟩ b) γ
      b) =
      ∑ a, (algebraMap (SymPoly N ℤ) (RatFunInt N)) (Q a b) • fun γ => (F * C) ⟨l₀, γ⟩ a from
          funext fun γ => by
        rw [Matrix.of_apply, Matrix.mul_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [show -(d b + -s l₀) = s l₀ + -d a + (d a - d b) by ring]
    exact smul_mem_columnPart (hQ a b) (hU a l₀)
  · ext γ γ'
    refine (congrFun (congrFun hQe ⟨l₀, γ⟩) ⟨l₀, γ'⟩).trans ?_
    simp [Matrix.one_apply]

end HasIntegralSplitting

end GlFoam
