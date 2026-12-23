import Canon.Lemmas.Hecke.PermBraid
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Hecke algebra on three strands: the hook element and the two-dimensional representation

In the Hecke algebra `HeckeAlgebra.SlNParam x N n` (relation
`x σᵢ − x⁻¹ σᵢ⁻¹ = x ^ N − x ^ (-N)`), for two neighbouring generators `σᵢ`, `σⱼ`:

* `hook_eq`: the product of the symmetriser `x ^ (-N) (1 + x ^ (N+1) σᵢ)` and of the
  antisymmetriser `x ^ N (1 − x ^ (1-N) σᵢ)` conjugated by `σⱼ` has the normal form
  `1 + x ^ (N+1) σᵢ − x ^ (2-2N) σⱼ σᵢ − x ^ (3-N) σᵢ σⱼ σᵢ`;
* `hook_mul_self`: it is a quasi-idempotent with the factor `[3]`;
* `hookRep`: the two-dimensional representation of the algebra on at most four strands (the Burau
  representation on three strands; on four strands the third generator acts as the first), in
  which this element has rank one and trace `[3]` (`hookRep_hook`).
-/

namespace HeckeAlgebra

section Abstract

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- In an algebra with two elements `s`, `t` subject to the quadratic relation
`g² = x⁻¹ (y − y⁻¹) g + x⁻²` and to the braid relation, the product of the symmetriser
`y⁻¹ (1 + x y s)` and of the antisymmetriser `y (1 − x y⁻¹ s)` conjugated by `t`, whose inverse
is `x² t − x (y − y⁻¹)`, has the normal form `1 + x y s − x² y⁻² t s − x³ y⁻¹ s t s`. -/
theorem hookElement_eq {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) {s t : A}
    (hs : s * s = (x⁻¹ * (y - y⁻¹)) • s + (x⁻¹ ^ 2) • (1 : A))
    (ht : t * t = (x⁻¹ * (y - y⁻¹)) • t + (x⁻¹ ^ 2) • (1 : A))
    (hst : s * t * s = t * s * t) :
    (y⁻¹ • (1 + (x * y) • s)) *
        (y • (t * (1 + (-(x * y⁻¹)) • s) * (x ^ 2 • t - (x * (y - y⁻¹)) • (1 : A)))) =
      1 + (x * y) • s - (x ^ 2 * y⁻¹ ^ 2) • (t * s) - (x ^ 3 * y⁻¹) • (s * (t * s)) := by
  have hst0 : t * (s * t) = s * (t * s) := by rw [← mul_assoc, ← hst, mul_assoc]
  have hs' : ∀ z : A, s * (s * z) = (x⁻¹ * (y - y⁻¹)) • (s * z) + (x⁻¹ ^ 2) • z := fun z => by
    rw [← mul_assoc, hs, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, smul_add, smul_sub, smul_smul, ht, hst0, hs']
  match_scalars <;> field_simp <;> ring

/-- The element of `hookElement_eq` is a quasi-idempotent with the factor `y² + 1 + y⁻²`. -/
theorem hookElement_mul_self {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) {s t : A}
    (hs : s * s = (x⁻¹ * (y - y⁻¹)) • s + (x⁻¹ ^ 2) • (1 : A))
    (ht : t * t = (x⁻¹ * (y - y⁻¹)) • t + (x⁻¹ ^ 2) • (1 : A))
    (hst : s * t * s = t * s * t) :
    (1 + (x * y) • s - (x ^ 2 * y⁻¹ ^ 2) • (t * s) - (x ^ 3 * y⁻¹) • (s * (t * s))) *
        (1 + (x * y) • s - (x ^ 2 * y⁻¹ ^ 2) • (t * s) - (x ^ 3 * y⁻¹) • (s * (t * s))) =
      (y ^ 2 + 1 + y⁻¹ ^ 2) •
        (1 + (x * y) • s - (x ^ 2 * y⁻¹ ^ 2) • (t * s) - (x ^ 3 * y⁻¹) • (s * (t * s))) := by
  have hst0 : t * (s * t) = s * (t * s) := by rw [← mul_assoc, ← hst, mul_assoc]
  have hs' : ∀ z : A, s * (s * z) = (x⁻¹ * (y - y⁻¹)) • (s * z) + (x⁻¹ ^ 2) • z := fun z => by
    rw [← mul_assoc, hs, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have ht' : ∀ z : A, t * (t * z) = (x⁻¹ * (y - y⁻¹)) • (t * z) + (x⁻¹ ^ 2) • z := fun z => by
    rw [← mul_assoc, ht, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hst' : ∀ z : A, t * (s * (t * z)) = s * (t * (s * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc t s t, hst0]; simp only [mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, smul_add, smul_sub, smul_smul, hs, hs', ht', hst']
  match_scalars <;> field_simp <;> ring

end Abstract

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- `[3] = x ^ (2N) + 1 + x ^ (-2N)`. -/
theorem quantumInt_three :
    quantumInt x N 3 = ((x : k) ^ N) ^ 2 + 1 + ((x : k) ^ N)⁻¹ ^ 2 := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  simp only [quantumInt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Units.val_zpow_eq_zpow_val]
  norm_num
  rw [show (N : ℤ) * 2 = ((2 * N : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul']

/-- The hook element in normal form: for two neighbouring generators `σᵢ`, `σⱼ` the product of
the symmetriser `x ^ (-N) (1 + x ^ (N+1) σᵢ)` and of the antisymmetriser
`x ^ N (1 − x ^ (1-N) σᵢ)` conjugated by `σⱼ` is
`1 + x ^ (N+1) σᵢ − x ^ (2-2N) σⱼ σᵢ − x ^ (3-N) σᵢ σⱼ σᵢ`. -/
theorem hook_eq {n : ℕ} (i j : Fin (n - 1)) (hij : i.1 + 1 = j.1) :
    (((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N n i)) *
        ((x : k) ^ N • (generator x N n j *
          (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) *
            Ring.inverse (generator x N n j))) =
      1 + ((x : k) * (x : k) ^ N) • generator x N n i -
        ((x : k) ^ 2 * ((x : k) ^ N)⁻¹ ^ 2) • (generator x N n j * generator x N n i) -
          ((x : k) ^ 3 * ((x : k) ^ N)⁻¹) •
            (generator x N n i * (generator x N n j * generator x N n i)) := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  have hs := generator_mul_self x N i
  have ht := generator_mul_self x N j
  rw [Units.val_inv_eq_inv_val] at hs ht
  have e1 : ((x ^ (-(N : ℤ)) : kˣ) : k) = ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have e2 : ((x ^ (1 - (N : ℤ)) : kˣ) : k) = (x : k) * ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hx, zpow_one, zpow_natCast, div_eq_mul_inv]
  rw [e1, e2, inverse_generator, pow_succ', ← hookElement_eq hx hy hs ht (generator_braid x N i j hij)]

/-- The hook element is a quasi-idempotent with the factor `[3]`. -/
theorem hook_mul_self {n : ℕ} (i j : Fin (n - 1)) (hij : i.1 + 1 = j.1) :
    ((((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N n i)) *
        ((x : k) ^ N • (generator x N n j *
          (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) *
            Ring.inverse (generator x N n j)))) *
      ((((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N n i)) *
        ((x : k) ^ N • (generator x N n j *
          (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) *
            Ring.inverse (generator x N n j)))) =
      quantumInt x N 3 •
        ((((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N n i)) *
          ((x : k) ^ N • (generator x N n j *
            (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) *
              Ring.inverse (generator x N n j)))) := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  have hs := generator_mul_self x N i
  have ht := generator_mul_self x N j
  rw [Units.val_inv_eq_inv_val] at hs ht
  rw [hook_eq x N i j hij, quantumInt_three]
  exact hookElement_mul_self hx hy hs ht (generator_braid x N i j hij)

/-! ### The two-dimensional representation -/

/-- The matrix of the first generator in the two-dimensional representation: upper triangular
with the eigenvalues `−x ^ (-N-1)` and `x ^ (N-1)`. -/
def hookMatrixFst : Matrix (Fin 2) (Fin 2) k :=
  !![-((x : k)⁻¹ * ((x : k) ^ N)⁻¹), (x : k)⁻¹ * (x : k) ^ N; 0, (x : k)⁻¹ * (x : k) ^ N]

/-- The matrix of the second generator in the two-dimensional representation: lower triangular
with the eigenvalues `x ^ (N-1)` and `−x ^ (-N-1)`. -/
def hookMatrixSnd : Matrix (Fin 2) (Fin 2) k :=
  !![(x : k)⁻¹ * (x : k) ^ N, 0; (x : k)⁻¹ * ((x : k) ^ N)⁻¹, -((x : k)⁻¹ * ((x : k) ^ N)⁻¹)]

/-- The two matrices as units: the inverse of `S` is `x² S − x (x ^ N − x ^ (-N))`. -/
def hookUnit (b : Bool) : (Matrix (Fin 2) (Fin 2) k)ˣ where
  val := if b then hookMatrixSnd x N else hookMatrixFst x N
  inv := (x : k) ^ 2 • (if b then hookMatrixSnd x N else hookMatrixFst x N) -
    ((x : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) k)
  val_inv := by
    have hx : (x : k) ≠ 0 := x.ne_zero
    have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [hookMatrixFst, hookMatrixSnd, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring
  inv_val := by
    have hx : (x : k) ≠ 0 := x.ne_zero
    have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [hookMatrixFst, hookMatrixSnd, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring

/-- The braid relation of the two matrices. -/
theorem hookUnit_braid :
    hookUnit x N false * hookUnit x N true * hookUnit x N false =
      hookUnit x N true * hookUnit x N false * hookUnit x N true := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hookUnit, hookMatrixFst, hookMatrixSnd, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- The two-dimensional representation of the braid group on at most four strands: the first and
the third generator go to `hookMatrixFst` and the second to `hookMatrixSnd`.  On three strands it
is the Burau representation, on four strands the one through the quotient onto three strands. -/
noncomputable def hookBraidRep {n : ℕ} (hn : n ≤ 4) :
    BraidGroup n →* (Matrix (Fin 2) (Fin 2) k)ˣ :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => hookUnit x N (decide (i.1 = 1))) <|
    BraidGroup.lift_braidRelation_eq_one _
      (fun i j hij => by
        have hi : i.1 = 0 := by have := j.2; omega
        have hj : j.1 = 2 := by have := j.2; omega
        simp only [hi, hj, zero_ne_one, OfNat.ofNat_ne_one, decide_false])
      (fun i j hij => by
        rcases (by have := j.2; omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
        · have hj : j.1 = 1 := by omega
          simp only [hi, hj, zero_ne_one, decide_false, decide_true]
          exact hookUnit_braid x N
        · have hj : j.1 = 2 := by omega
          simp only [hi, hj, OfNat.ofNat_ne_one, decide_false, decide_true]
          exact (hookUnit_braid x N).symm)

/-- The representation `hookBraidRep x N hn` sends the generator `σ_i` to the second matrix
`hookUnit x N true` if `i = 1`, and to the first matrix `hookUnit x N false` otherwise. -/
theorem hookBraidRep_sigma {n : ℕ} (hn : n ≤ 4) (i : Fin (n - 1)) :
    hookBraidRep x N hn (BraidGroup.sigma i) = hookUnit x N (decide (i.1 = 1)) :=
  PresentedGroup.toGroup.of _

/-- The two-dimensional representation of the Hecke algebra on at most four strands. -/
noncomputable def hookRep {n : ℕ} (hn : n ≤ 4) :
    SlNParam x N n →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k _ (BraidGroup n)
    ((Units.coeHom _).comp (hookBraidRep x N hn)), by
      rintro _ _ ⟨i⟩
      have hx : (x : k) ≠ 0 := x.ne_zero
      have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, MonoidHom.coe_comp, Function.comp_apply,
        Units.coeHom_apply, map_inv, hookBraidRep_sigma, AlgHom.commutes]
      generalize decide (i.1 = 1) = b
      rw [inv_inv, Units.val_inv_eq_inv_val, ← map_sub, Algebra.algebraMap_eq_smul_one]
      cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hookUnit, hookMatrixFst, hookMatrixSnd] <;> field_simp <;> ring⟩

/-- A generator other than the second acts by `hookMatrixFst`. -/
theorem hookRep_generator_of_ne_one {n : ℕ} (hn : n ≤ 4) (i : Fin (n - 1)) (hi : i.1 ≠ 1) :
    hookRep x N hn (generator x N n i) = hookMatrixFst x N := by
  show hookRep x N hn (RingQuot.mkAlgHom k _ (MonoidAlgebra.single (BraidGroup.sigma i) 1)) =
    hookMatrixFst x N
  refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_
  simp [MonoidAlgebra.lift_single, hookBraidRep_sigma, hookUnit, hi]

/-- The first generator acts by `hookMatrixFst`. -/
theorem hookRep_generator_fst {n : ℕ} (hn : n ≤ 4) (i : Fin (n - 1)) (hi : i.1 = 0) :
    hookRep x N hn (generator x N n i) = hookMatrixFst x N :=
  hookRep_generator_of_ne_one x N hn i (by omega)

/-- The second generator acts by `hookMatrixSnd`. -/
theorem hookRep_generator_snd {n : ℕ} (hn : n ≤ 4) (j : Fin (n - 1)) (hj : j.1 = 1) :
    hookRep x N hn (generator x N n j) = hookMatrixSnd x N := by
  show hookRep x N hn (RingQuot.mkAlgHom k _ (MonoidAlgebra.single (BraidGroup.sigma j) 1)) =
    hookMatrixSnd x N
  refine (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans ?_
  simp [MonoidAlgebra.lift_single, hookBraidRep_sigma, hookUnit, hj]

/-- The hook element acts in the two-dimensional representation by a matrix of rank one and
trace `[3]`, with the rows `(y⁻², y²)` and `(y⁻⁴ + y⁻², 1 + y²)`, `y = x ^ N`. -/
theorem hookRep_hook {n : ℕ} (hn : n ≤ 4) (i j : Fin (n - 1)) (hi : i.1 = 0) (hj : j.1 = 1) :
    hookRep x N hn ((((x ^ (-(N : ℤ)) : kˣ) : k) • (1 + (x : k) ^ (N + 1) • generator x N n i)) *
        ((x : k) ^ N • (generator x N n j *
          (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) *
            Ring.inverse (generator x N n j)))) =
      !![((x : k) ^ N)⁻¹ ^ 2, ((x : k) ^ N) ^ 2;
        ((x : k) ^ N)⁻¹ ^ 4 + ((x : k) ^ N)⁻¹ ^ 2, 1 + ((x : k) ^ N) ^ 2] := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  rw [hook_eq x N i j (by omega)]
  simp only [map_sub, map_add, map_one, map_smul, map_mul, hookRep_generator_fst x N hn i hi,
    hookRep_generator_snd x N hn j hj]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hookMatrixFst, hookMatrixSnd] <;> field_simp <;> ring

end HeckeAlgebra
