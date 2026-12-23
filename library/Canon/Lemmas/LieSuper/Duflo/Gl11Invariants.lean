/-
The invariants `E Nʲ - j Nʲ⁻¹ ψ⁺ ψ⁻` of the symmetric algebra of `gl(1|1)`.
-/
import Canon.Lemmas.LieSuper.SymmetricAlgebra
import Canon.Lemmas.LieSuper.Duflo.Gl11

/-!
# A family of invariants of `S(gl(1|1))`

In the symmetric algebra of `gl(1|1)` write `e`, `n`, `p`, `q` for the images of `E`, `N`, `ψ⁺`,
`ψ⁻`.  The elements `Pⱼ = e nʲ - j nʲ⁻¹ p q` are invariant, and `Pⱼ P₁ = e Pⱼ₊₁`.

* `symE k`, `symN k`, `symP k`, `symQ k`: the generators of the symmetric algebra.
* `gl11Inv k j`: the element `Pⱼ`.
* `gl11Inv_mem`: `Pⱼ` is invariant.
* `gl11Inv_mul_gl11Inv_one`: `Pⱼ P₁ = e Pⱼ₊₁`.
-/

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra

section General

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The adjoint action is homogeneous in the element of `g`. -/
theorem adjointAction_smul (c : R) (x : L) :
    adjointAction g (c • x) = c • adjointAction g x := by
  rw [adjointAction, adjointAction, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    convolve_smul_left]

/-- The adjoint action of `x ∈ g` is zero if `x` is central. -/
theorem adjointAction_eq_zero_of_bracket_apply_eq_zero {x : L} (hx : g.bracket x = 0) :
    adjointAction g x = 0 := by
  rw [adjointAction, hx, LinearMap.zero_comp, LinearMap.comp_zero, convolve_zero_left]

/-- The adjoint action of a homogeneous `x ∈ g` on a power of an even `y ∈ g`:
`x · yʲ⁺¹ = (j + 1) yʲ [x, y]`. -/
theorem adjointAction_ι_pow_succ {p : ZMod 2} {x y : L} (hx : x ∈ g.part p) (hy : y ∈ g.part 0)
    (j : ℕ) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y ^ (j + 1)) =
      (j + 1) • (SuperSymmetricAlgebra.ι g y ^ j * SuperSymmetricAlgebra.ι g (g.bracket x y)) := by
  have hy' : SuperSymmetricAlgebra.ι g y ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) 0 :=
    ι_mem_part (g := LieSuperalgebraB.abelian g.part g.isCompl) hy
  induction j with
  | zero => rw [pow_one, adjointAction_ι, pow_zero, one_mul, zero_add, one_smul]
  | succ j ih =>
    rw [pow_succ' _ (j + 1), adjointAction_mul hx hy', ih, adjointAction_ι, ZMod.val_zero,
      mul_zero, pow_zero, one_smul, mul_smul_comm, ← mul_assoc, ← pow_succ',
      ((SuperSymmetricAlgebra.commute_ι_of_even_left hy _).pow_left (j + 1)).eq.symm,
      succ_nsmul _ (j + 1), add_comm]

end General

namespace Duflo

section Brackets

variable {k : Type*} [Field k]

/-- `E` is central on the right: `[x, E] = 0`. -/
theorem gl11_bracket_gl11E (x : Fin 4 → k) : (gl11 k).bracket x (gl11E k) = 0 := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11E]

/-- `E` is central on the left: `[E, y] = 0`. -/
theorem gl11_bracket_gl11E_left : (gl11 k).bracket (gl11E k) = 0 := by
  refine LinearMap.ext fun y => ?_
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11E]

/-- `[N, N] = 0`. -/
theorem gl11_bracket_gl11N_gl11N : (gl11 k).bracket (gl11N k) (gl11N k) = 0 := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11N]

/-- `[N, ψ⁺] = ψ⁺`. -/
theorem gl11_bracket_gl11N_gl11P : (gl11 k).bracket (gl11N k) (gl11P k) = gl11P k := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11N, gl11P]

/-- `[N, ψ⁻] = -ψ⁻`. -/
theorem gl11_bracket_gl11N_gl11Q : (gl11 k).bracket (gl11N k) (gl11Q k) = -gl11Q k := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11N, gl11Q]

/-- `[ψ⁺, N] = -ψ⁺`. -/
theorem gl11_bracket_gl11P_gl11N : (gl11 k).bracket (gl11P k) (gl11N k) = -gl11P k := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11N, gl11P]

/-- `[ψ⁺, ψ⁺] = 0`. -/
theorem gl11_bracket_gl11P_gl11P : (gl11 k).bracket (gl11P k) (gl11P k) = 0 := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11P]

/-- `[ψ⁺, ψ⁻] = E`. -/
theorem gl11_bracket_gl11P_gl11Q : (gl11 k).bracket (gl11P k) (gl11Q k) = gl11E k := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11P, gl11Q, gl11E]

/-- `[ψ⁻, N] = ψ⁻`. -/
theorem gl11_bracket_gl11Q_gl11N : (gl11 k).bracket (gl11Q k) (gl11N k) = gl11Q k := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11N, gl11Q]

/-- `[ψ⁻, ψ⁺] = E`. -/
theorem gl11_bracket_gl11Q_gl11P : (gl11 k).bracket (gl11Q k) (gl11P k) = gl11E k := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11P, gl11Q, gl11E]

/-- `[ψ⁻, ψ⁻] = 0`. -/
theorem gl11_bracket_gl11Q_gl11Q : (gl11 k).bracket (gl11Q k) (gl11Q k) = 0 := by
  rw [gl11_bracket_apply]
  ext a
  fin_cases a <;> simp [gl11Q]

end Brackets

variable (k : Type*) [Field k] [CharZero k]

/-- The image of `E` in the symmetric algebra of `gl(1|1)`. -/
noncomputable def symE : SuperSymmetricAlgebra (gl11 k) :=
  SuperSymmetricAlgebra.ι (gl11 k) (gl11E k)

/-- The image of `N` in the symmetric algebra of `gl(1|1)`. -/
noncomputable def symN : SuperSymmetricAlgebra (gl11 k) :=
  SuperSymmetricAlgebra.ι (gl11 k) (gl11N k)

/-- The image of `ψ⁺` in the symmetric algebra of `gl(1|1)`. -/
noncomputable def symP : SuperSymmetricAlgebra (gl11 k) :=
  SuperSymmetricAlgebra.ι (gl11 k) (gl11P k)

/-- The image of `ψ⁻` in the symmetric algebra of `gl(1|1)`. -/
noncomputable def symQ : SuperSymmetricAlgebra (gl11 k) :=
  SuperSymmetricAlgebra.ι (gl11 k) (gl11Q k)

/-- The element `Pⱼ = e nʲ - j nʲ⁻¹ p q` of the symmetric algebra of `gl(1|1)`; `P₀ = e`. -/
noncomputable def gl11Inv (j : ℕ) : SuperSymmetricAlgebra (gl11 k) :=
  symE k * symN k ^ j - (j : k) • (symN k ^ (j - 1) * (symP k * symQ k))

variable {k}

/-- `e` commutes with every element of the symmetric algebra. -/
theorem symE_mul (a : SuperSymmetricAlgebra (gl11 k)) : symE k * a = a * symE k :=
  (SuperSymmetricAlgebra.commute_ι_of_even_left (gl11E_mem k) a).eq

/-- `n` commutes with every element of the symmetric algebra. -/
theorem symN_mul (a : SuperSymmetricAlgebra (gl11 k)) : symN k * a = a * symN k :=
  (SuperSymmetricAlgebra.commute_ι_of_even_left (gl11N_mem k) a).eq

/-- The powers of `n` commute with every element of the symmetric algebra. -/
theorem symN_pow_mul (j : ℕ) (a : SuperSymmetricAlgebra (gl11 k)) :
    symN k ^ j * a = a * symN k ^ j :=
  ((SuperSymmetricAlgebra.commute_ι_of_even_left (gl11N_mem k) a).pow_left j).eq

/-- `p p = 0`. -/
theorem symP_mul_symP : symP k * symP k = 0 :=
  SuperSymmetricAlgebra.ι_mul_self_of_odd (gl11P_mem k)

/-- `q q = 0`. -/
theorem symQ_mul_symQ : symQ k * symQ k = 0 :=
  SuperSymmetricAlgebra.ι_mul_self_of_odd (gl11Q_mem k)

/-- `q p = -p q`. -/
theorem symQ_mul_symP : symQ k * symP k = -(symP k * symQ k) :=
  SuperSymmetricAlgebra.ι_mul_ι_of_odd (gl11Q_mem k) (gl11P_mem k)

/-- `(p q) (p q) = 0`. -/
theorem symP_mul_symQ_mul_self : symP k * symQ k * (symP k * symQ k) = 0 := by
  rw [mul_assoc, ← mul_assoc (symQ k), symQ_mul_symP, neg_mul, mul_neg, mul_assoc,
    ← mul_assoc (symP k) (symP k), symP_mul_symP, zero_mul, neg_zero]

/-- `P₀ = e`. -/
theorem gl11Inv_zero : gl11Inv k 0 = symE k := by
  rw [gl11Inv, pow_zero, mul_one, Nat.cast_zero, zero_smul, sub_zero]

/-- `Pⱼ₊₁ = e nʲ⁺¹ - (j + 1) nʲ p q`. -/
theorem gl11Inv_succ (j : ℕ) :
    gl11Inv k (j + 1) =
      symE k * symN k ^ (j + 1) - ((j + 1 : ℕ) : k) • (symN k ^ j * (symP k * symQ k)) := by
  rw [gl11Inv, Nat.add_sub_cancel]

/-- `P₁ = e n - p q`. -/
theorem gl11Inv_one : gl11Inv k 1 = symE k * symN k - symP k * symQ k := by
  rw [gl11Inv, pow_one, Nat.cast_one, one_smul, Nat.sub_self, pow_zero, one_mul]

/-- `e` is even in the symmetric algebra. -/
theorem symE_mem :
    symE k ∈ part (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) 0 :=
  ι_mem_part (g := LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (gl11E_mem k)

/-- The powers of `n` are even in the symmetric algebra. -/
theorem symN_pow_mem (j : ℕ) :
    symN k ^ j ∈ part (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) 0 := by
  have h := SetLike.pow_mem_graded j
    (ι_mem_part (g := LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (gl11N_mem k))
  rwa [smul_zero] at h

/-- `p` is odd in the symmetric algebra. -/
theorem symP_mem :
    symP k ∈ part (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) 1 :=
  ι_mem_part (g := LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (gl11P_mem k)

/-- Every element of `gl(1|1)` acts by zero on `e`. -/
theorem adjointAction_symE (x : Fin 4 → k) : adjointAction (gl11 k) x (symE k) = 0 := by
  rw [symE, adjointAction_ι, gl11_bracket_gl11E, map_zero]

/-- The action of a homogeneous element on `Pⱼ₊₁`, by the graded Leibniz rule. -/
theorem adjointAction_gl11Inv_succ {i : ZMod 2} {z : Fin 4 → k} (hz : z ∈ (gl11 k).part i)
    (m : ℕ) :
    adjointAction (gl11 k) z (gl11Inv k (m + 1)) =
      symE k * adjointAction (gl11 k) z (symN k ^ (m + 1)) -
        ((m + 1 : ℕ) : k) • (adjointAction (gl11 k) z (symN k ^ m) * (symP k * symQ k) +
          symN k ^ m * adjointAction (gl11 k) z (symP k * symQ k)) := by
  rw [gl11Inv_succ, map_sub, map_smul, adjointAction_mul hz symE_mem, adjointAction_symE,
    zero_mul, zero_add, adjointAction_mul hz (symN_pow_mem m), ZMod.val_zero, mul_zero,
    pow_zero, one_smul, one_smul]

/-- `N` acts by zero on the powers of `n`. -/
theorem adjointAction_gl11N_symN_pow (j : ℕ) :
    adjointAction (gl11 k) (gl11N k) (symN k ^ j) = 0 := by
  cases j with
  | zero => rw [pow_zero, adjointAction_one]
  | succ j =>
    rw [symN, adjointAction_ι_pow_succ (gl11N_mem k) (gl11N_mem k), gl11_bracket_gl11N_gl11N,
      map_zero, mul_zero, smul_zero]

/-- `N` acts by zero on `p q`. -/
theorem adjointAction_gl11N_symP_mul_symQ :
    adjointAction (gl11 k) (gl11N k) (symP k * symQ k) = 0 := by
  rw [adjointAction_mul (gl11N_mem k) symP_mem, ZMod.val_zero, zero_mul, pow_zero, one_smul,
    symP, symQ, adjointAction_ι, adjointAction_ι, gl11_bracket_gl11N_gl11P,
    gl11_bracket_gl11N_gl11Q, map_neg, mul_neg, add_neg_cancel]

/-- `ψ⁺` sends `nʲ⁺¹` to `-(j + 1) nʲ p`. -/
theorem adjointAction_gl11P_symN_pow_succ (j : ℕ) :
    adjointAction (gl11 k) (gl11P k) (symN k ^ (j + 1)) = -((j + 1) • (symN k ^ j * symP k)) := by
  rw [symN, adjointAction_ι_pow_succ (gl11P_mem k) (gl11N_mem k), gl11_bracket_gl11P_gl11N,
    map_neg, mul_neg, smul_neg]
  rfl

/-- The image of a power of `n` under `ψ⁺` is annihilated by `p q`. -/
theorem adjointAction_gl11P_symN_pow_mul (j : ℕ) :
    adjointAction (gl11 k) (gl11P k) (symN k ^ j) * (symP k * symQ k) = 0 := by
  cases j with
  | zero => rw [pow_zero, adjointAction_one, zero_mul]
  | succ j =>
    rw [adjointAction_gl11P_symN_pow_succ, neg_mul, smul_mul_assoc, mul_assoc,
      ← mul_assoc (symP k), symP_mul_symP, zero_mul, mul_zero, smul_zero, neg_zero]

/-- `ψ⁺` sends `p q` to `-(p e)`. -/
theorem adjointAction_gl11P_symP_mul_symQ :
    adjointAction (gl11 k) (gl11P k) (symP k * symQ k) = -(symP k * symE k) := by
  have h : ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 := rfl
  rw [adjointAction_mul (gl11P_mem k) symP_mem, h, pow_one, neg_one_smul, symP, symQ,
    adjointAction_ι, adjointAction_ι, gl11_bracket_gl11P_gl11P, gl11_bracket_gl11P_gl11Q,
    map_zero, zero_mul, zero_add]
  rfl

/-- `ψ⁻` sends `nʲ⁺¹` to `(j + 1) nʲ q`. -/
theorem adjointAction_gl11Q_symN_pow_succ (j : ℕ) :
    adjointAction (gl11 k) (gl11Q k) (symN k ^ (j + 1)) = (j + 1) • (symN k ^ j * symQ k) := by
  rw [symN, adjointAction_ι_pow_succ (gl11Q_mem k) (gl11N_mem k), gl11_bracket_gl11Q_gl11N]
  rfl

/-- The image of a power of `n` under `ψ⁻` is annihilated by `p q`. -/
theorem adjointAction_gl11Q_symN_pow_mul (j : ℕ) :
    adjointAction (gl11 k) (gl11Q k) (symN k ^ j) * (symP k * symQ k) = 0 := by
  cases j with
  | zero => rw [pow_zero, adjointAction_one, zero_mul]
  | succ j =>
    rw [adjointAction_gl11Q_symN_pow_succ, smul_mul_assoc, mul_assoc, ← mul_assoc (symQ k),
      symQ_mul_symP, neg_mul, mul_assoc, symQ_mul_symQ, mul_zero, neg_zero, mul_zero, smul_zero]

/-- `ψ⁻` sends `p q` to `e q`. -/
theorem adjointAction_gl11Q_symP_mul_symQ :
    adjointAction (gl11 k) (gl11Q k) (symP k * symQ k) = symE k * symQ k := by
  have h : ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 := rfl
  rw [adjointAction_mul (gl11Q_mem k) symP_mem, h, pow_one, neg_one_smul, symP, symQ,
    adjointAction_ι, adjointAction_ι, gl11_bracket_gl11Q_gl11P, gl11_bracket_gl11Q_gl11Q,
    map_zero, mul_zero, neg_zero, add_zero]
  rfl

/-- The elements `Pⱼ = e nʲ - j nʲ⁻¹ p q` of the symmetric algebra of `gl(1|1)` are
invariant. -/
theorem gl11Inv_mem (j : ℕ) : gl11Inv k j ∈ symmetricInvariants (gl11 k) := by
  have hE : adjointAction (gl11 k) (gl11E k) (gl11Inv k j) = 0 := by
    rw [adjointAction_eq_zero_of_bracket_apply_eq_zero gl11_bracket_gl11E_left,
      LinearMap.zero_apply]
  have hN : adjointAction (gl11 k) (gl11N k) (gl11Inv k j) = 0 := by
    cases j with
    | zero => rw [gl11Inv_zero, adjointAction_symE]
    | succ m =>
      rw [adjointAction_gl11Inv_succ (gl11N_mem k), adjointAction_gl11N_symN_pow,
        adjointAction_gl11N_symN_pow, adjointAction_gl11N_symP_mul_symQ, mul_zero, zero_mul,
        mul_zero, add_zero, smul_zero, sub_zero]
  have hP : adjointAction (gl11 k) (gl11P k) (gl11Inv k j) = 0 := by
    cases j with
    | zero => rw [gl11Inv_zero, adjointAction_symE]
    | succ m =>
      rw [adjointAction_gl11Inv_succ (gl11P_mem k), adjointAction_gl11P_symN_pow_succ,
        adjointAction_gl11P_symN_pow_mul, adjointAction_gl11P_symP_mul_symQ, zero_add, mul_neg,
        mul_neg, smul_neg, sub_neg_eq_add, ← Nat.cast_smul_eq_nsmul k, mul_smul_comm,
        symE_mul (symN k ^ m * symP k), mul_assoc, neg_add_cancel]
  have hQ : adjointAction (gl11 k) (gl11Q k) (gl11Inv k j) = 0 := by
    cases j with
    | zero => rw [gl11Inv_zero, adjointAction_symE]
    | succ m =>
      rw [adjointAction_gl11Inv_succ (gl11Q_mem k), adjointAction_gl11Q_symN_pow_succ,
        adjointAction_gl11Q_symN_pow_mul, adjointAction_gl11Q_symP_mul_symQ, zero_add,
        ← Nat.cast_smul_eq_nsmul k, mul_smul_comm, ← mul_assoc (symE k),
        symE_mul (symN k ^ m), mul_assoc, sub_self]
  refine (mem_symmetricInvariants_iff _).2 fun x => ?_
  rw [gl11_eq_sum x]
  simp only [adjointAction_add, adjointAction_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hE, hN, hP, hQ, smul_zero, add_zero]

/-- `Pⱼ P₁ = e Pⱼ₊₁` in the symmetric algebra of `gl(1|1)`. -/
theorem gl11Inv_mul_gl11Inv_one (j : ℕ) :
    gl11Inv k j * gl11Inv k 1 = symE k * gl11Inv k (j + 1) := by
  cases j with
  | zero => rw [gl11Inv_zero, zero_add]
  | succ m =>
    have h1 : symE k * symN k ^ (m + 1) * (symE k * symN k) =
        symE k * (symE k * symN k ^ (m + 1 + 1)) := by
      rw [mul_assoc (symE k), ← mul_assoc (symN k ^ (m + 1)) (symE k),
        symN_pow_mul (m + 1) (symE k), mul_assoc (symE k) (symN k ^ (m + 1)), ← pow_succ]
    have h2 : symN k ^ m * (symP k * symQ k) * (symE k * symN k) =
        symE k * (symN k ^ (m + 1) * (symP k * symQ k)) := by
      rw [← mul_assoc _ (symE k) (symN k), ← symE_mul (symN k ^ m * (symP k * symQ k)),
        mul_assoc (symE k), ← symN_mul (symN k ^ m * (symP k * symQ k)),
        ← mul_assoc (symN k), ← pow_succ']
    have h3 : symN k ^ m * (symP k * symQ k) * (symP k * symQ k) = 0 := by
      rw [mul_assoc, symP_mul_symQ_mul_self, mul_zero]
    rw [gl11Inv_succ m, gl11Inv_succ (m + 1), gl11Inv_one, mul_sub, sub_mul, sub_mul,
      smul_mul_assoc, smul_mul_assoc, h1, h2, h3, mul_assoc (symE k) (symN k ^ (m + 1)),
      smul_zero, sub_zero, mul_sub, mul_smul_comm, Nat.cast_succ (m + 1), add_smul, one_smul]
    abel

end Duflo

end LieSuper
