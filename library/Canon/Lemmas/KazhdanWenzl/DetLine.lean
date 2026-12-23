/-
The determinant line in the comodule of the words of length `n` of `O_q(SL_n)`.
-/
import Canon.Lemmas.QuantumMatrix.Compression
import Canon.Lemmas.QuantumMatrix.SignSquare
import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.Lemmas.Comodule.Retract

/-!
# The determinant line of `O_q(SL_n)` among the words of length `n`

Let `k` be a field and `q` a unit of `k`. The quantum determinant of a quantum matrix is
alternating in the rows and in the columns; since it is `1` in `O_q(SL_n)`, the sign vector of
the words of length `n` in `n` letters is coinvariant and the sign functional is invariant:

* `QuantumGroup.IsQMatrix.sum_signCoeff_smul_wordMonomial_col`, `..._row`: the alternating
  property of the quantum determinant with the sign coefficients, in the columns and in the rows.
* `QuantumGroup.OqSL.detIn : 𝟙_ ⟶ wordComodule q n n`, the sign vector divided by the value of
  the sign functional on it, and `QuantumGroup.OqSL.detOut : wordComodule q n n ⟶ 𝟙_`, the sign
  functional, are maps of comodules.
* `detIn ≫ detOut = 𝟙` as soon as the sign functional does not vanish on the sign vector
  (`detIn_detOut_of_ne_zero`), and `detOut ≫ detIn` is the action of every non-zero idempotent
  `ε` of the Hecke algebra on `n` strands with `T j * ε = -ε = ε * T j` (`detOut_detIn_of_sign`).
* For an admissible parameter `q ^ 2`: `detIn ≫ detOut = 𝟙` (`detIn_detOut`) and
  `detOut ≫ detIn` is the action of the sign idempotent of the Hecke algebra on `n` strands
  (`detOut_detIn`).
-/

universe u

open CategoryTheory MonoidalCategory

open HeckeAlgebraB.TensorRep (bas)

namespace QuantumGroup

section QMatrix

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}
  {X : Fin n → Fin n → B}

/-- The quantum determinant of a quantum matrix is alternating in the columns, with the sign
coefficients: the sum over the row words `I` of the monomials of `I` against a column word `J`,
weighted by the sign coefficients of `I`, is the sign coefficient of `J` times the quantum
determinant. -/
theorem IsQMatrix.sum_signCoeff_smul_wordMonomial_col (hX : IsQMatrix q X) (J : Fin n → Fin n) :
    ∑ I : Fin n → Fin n, FRT.signCoeff q I • wordMonomial X I J =
      FRT.signCoeff q J • qdet q X := by
  calc ∑ I : Fin n → Fin n, FRT.signCoeff q I • wordMonomial X I J
      = ∑ σ : Equiv.Perm (Fin n),
          FRT.signCoeff q (σ : Fin n → Fin n) • wordMonomial X (σ : Fin n → Fin n) J :=
        (sum_perm_eq_sum_fun (fun I => FRT.signCoeff q I • wordMonomial X I J) fun I hI => by
          rw [FRT.signCoeff_of_not_injective q hI, zero_smul]).symm
    _ = ∑ σ : Equiv.Perm (Fin n),
          (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) (J a)).prod :=
        Finset.sum_congr rfl fun σ _ => by
          rw [FRT.signCoeff_perm]
          rfl
    _ = FRT.signCoeff q J • qdet q X := by
        rw [hX.sum_perm_prod_col J]
        by_cases hJ : Function.Injective J
        · rw [if_pos hJ, FRT.signCoeff_of_injective q hJ]
        · rw [if_neg hJ, FRT.signCoeff_of_not_injective q hJ, zero_smul]

/-- The quantum determinant of a quantum matrix is alternating in the rows, with the sign
coefficients: the sum over the column words `J` of the monomials of a row word `I` against `J`,
weighted by the sign coefficients of `J`, is the sign coefficient of `I` times the quantum
determinant. -/
theorem IsQMatrix.sum_signCoeff_smul_wordMonomial_row (hX : IsQMatrix q X) (I : Fin n → Fin n) :
    ∑ J : Fin n → Fin n, FRT.signCoeff q J • wordMonomial X I J =
      FRT.signCoeff q I • qdet q X := by
  have h := hX.transpose.sum_signCoeff_smul_wordMonomial_col I
  rw [qdet_transpose hX] at h
  exact h

end QMatrix

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- In `O_q(SL_n)` the sum over the row words `I` of the monomials `x_{IJ}`, weighted by the sign
coefficients of `I`, is the sign coefficient of `J`. -/
theorem sum_signCoeff_smul_mono_col (J : Fin n → Fin n) :
    ∑ I : Fin n → Fin n, FRT.signCoeff q I • mono q n I J =
      FRT.signCoeff q J • (1 : (OqSL k q n).1) := by
  have h := (isQMatrix_x (R := k) (q := q) (n := n)).sum_signCoeff_smul_wordMonomial_col J
  rw [qdet_x] at h
  simp only [mono_eq_prod]
  exact h

/-- In `O_q(SL_n)` the sum over the column words `J` of the monomials `x_{IJ}`, weighted by the
sign coefficients of `J`, is the sign coefficient of `I`. -/
theorem sum_signCoeff_smul_mono_row (I : Fin n → Fin n) :
    ∑ J : Fin n → Fin n, FRT.signCoeff q J • mono q n I J =
      FRT.signCoeff q I • (1 : (OqSL k q n).1) := by
  have h := (isQMatrix_x (R := k) (q := q) (n := n)).sum_signCoeff_smul_wordMonomial_row I
  rw [qdet_x] at h
  simp only [mono_eq_prod]
  exact h

/-- The linear map from the words of length `0` to the words of length `n` in `n` letters that
sends the empty word to the sign vector. -/
noncomputable def signIn : ((Fin 0 → Fin n) →₀ k) →ₗ[k] ((Fin n → Fin n) →₀ k) :=
  LinearMap.toSpanSingleton k _ (FRT.signVec q n) ∘ₗ Finsupp.lapply default

theorem signIn_apply (v : (Fin 0 → Fin n) →₀ k) :
    signIn q n v = v default • FRT.signVec q n :=
  rfl

/-- The linear map from the words of length `n` in `n` letters to the words of length `0` that
sends a vector to its value under the sign functional times the empty word. -/
noncomputable def signOut : ((Fin n → Fin n) →₀ k) →ₗ[k] ((Fin 0 → Fin n) →₀ k) :=
  LinearMap.toSpanSingleton k _ (Finsupp.single default 1) ∘ₗ FRT.signFn q n

theorem signOut_apply (x : (Fin n → Fin n) →₀ k) :
    signOut q n x = FRT.signFn q n x • Finsupp.single default 1 :=
  rfl

/-- The sign vector is coinvariant: the map from the empty words to the sign vector is a map of
comodules of `O_q(SL_n)`. -/
theorem signIn_mem_homSubmodule :
    signIn q n ∈ FDComod.homSubmodule (wordComodule q n 0) (wordComodule q n n) := by
  rw [mem_homSubmodule_wordComodule_iff]
  intro K J
  rw [Fintype.sum_unique]
  have hJ : J = default := Subsingleton.elim _ _
  subst hJ
  rw [mono_zero, signIn_apply, Finsupp.single_eq_same, one_smul, FRT.signVec_apply,
    ← sum_signCoeff_smul_mono_row q n K]
  rfl

/-- The sign functional is invariant: the map from the words of length `n` to the empty words
that it gives is a map of comodules of `O_q(SL_n)`. -/
theorem signOut_mem_homSubmodule :
    signOut q n ∈ FDComod.homSubmodule (wordComodule q n n) (wordComodule q n 0) := by
  rw [mem_homSubmodule_wordComodule_iff]
  intro K J
  have hK : K = default := Subsingleton.elim _ _
  subst hK
  have e : ∀ I : Fin n → Fin n,
      signOut q n (Finsupp.single I 1) (default : Fin 0 → Fin n) = FRT.signCoeff q I := by
    intro I
    rw [signOut_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact FRT.signFn_bas q I
  have hR : ∑ L : Fin 0 → Fin n, signOut q n (Finsupp.single J 1) L • mono q n default L =
      FRT.signCoeff q J • (1 : (OqSL k q n).1) := by
    rw [Fintype.sum_unique, mono_zero, e]
  rw [hR]
  simp only [e]
  exact sum_signCoeff_smul_mono_col q n J

/-- The isomorphism of the unit comodule with the comodule of empty words sends a scalar to that
multiple of the empty word. -/
theorem toLinearMap_wordZeroIso_inv (c : k) :
    FDComod.Hom.toLinearMap (wordZeroIso q n).inv c = Finsupp.single default c :=
  rfl

/-- The determinant vector, as a map of comodules from the unit comodule to the comodule of the
words of length `n` in `n` letters: the scalar `1` goes to the sign vector divided by the value
of the sign functional on it. -/
noncomputable def detIn : 𝟙_ (FDComod k (OqSL k q n).1) ⟶ wordComodule q n n :=
  (wordZeroIso q n).inv ≫
    FDComod.ofHom ((FRT.signFn q n (FRT.signVec q n))⁻¹ • signIn q n)
      ((FDComod.mem_homSubmodule _).1 (Submodule.smul_mem _ _ (signIn_mem_homSubmodule q n)))

/-- The determinant functional, as a map of comodules from the comodule of the words of length
`n` in `n` letters to the unit comodule: the sign functional. -/
noncomputable def detOut : wordComodule q n n ⟶ 𝟙_ (FDComod k (OqSL k q n).1) :=
  FDComod.ofHom (signOut q n) ((FDComod.mem_homSubmodule _).1 (signOut_mem_homSubmodule q n)) ≫
    (wordZeroIso q n).hom

theorem toLinearMap_detIn (c : k) :
    FDComod.Hom.toLinearMap (detIn q n) c =
      (c / FRT.signFn q n (FRT.signVec q n)) • FRT.signVec q n := by
  change (FRT.signFn q n (FRT.signVec q n))⁻¹ •
    signIn q n (FDComod.Hom.toLinearMap (wordZeroIso q n).inv c) = _
  rw [toLinearMap_wordZeroIso_inv, signIn_apply, Finsupp.single_eq_same, smul_smul,
    div_eq_inv_mul]

theorem toLinearMap_detOut (x : (Fin n → Fin n) →₀ k) :
    FDComod.Hom.toLinearMap (detOut q n) x = FRT.signFn q n x := by
  change FDComod.Hom.toLinearMap (wordZeroIso q n).hom (signOut q n x) = _
  rw [toLinearMap_wordZeroIso_hom, signOut_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

variable {q n}

/-- When the sign functional does not vanish on the sign vector, the determinant functional is a
retraction of the determinant vector. -/
theorem detIn_detOut_of_ne_zero (h : FRT.signFn q n (FRT.signVec q n) ≠ 0) :
    detIn q n ≫ detOut q n = 𝟙 _ := by
  refine FDComod.hom_ext (LinearMap.ext fun c => ?_)
  rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, toLinearMap_detIn, toLinearMap_detOut,
    map_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  rfl

open HeckeAlgebraB.ContentRep in
/-- For an admissible parameter `q ^ 2`, the determinant functional is a retraction of the
determinant vector. -/
theorem detIn_detOut (ht : Admissible (q ^ 2)) : detIn q n ≫ detOut q n = 𝟙 _ :=
  detIn_detOut_of_ne_zero (FRT.rep_signIdem q ht).1

/-- The determinant functional followed by the determinant vector is the action of every
non-zero idempotent `ε` of the Hecke algebra on `n` strands with `T j * ε = -ε = ε * T j` for all
generators, when `1 + q ^ 2 ≠ 0`: such an idempotent acts with rank one. -/
theorem detOut_detIn_of_sign (hq1 : 1 + (q : k) ^ 2 ≠ 0)
    {ε : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n} (hε : IsIdempotentElem ε)
    (hε0 : ε ≠ 0) (h1 : ∀ j : Fin (n - 1), HeckeAlgebraB.T _ _ j * ε = -ε)
    (h2 : ∀ j : Fin (n - 1), ε * HeckeAlgebraB.T _ _ j = -ε) :
    detOut q n ≫ detIn q n = heckeEnd q n n ε := by
  refine FDComod.hom_ext (LinearMap.ext fun x => ?_)
  rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, toLinearMap_detOut, toLinearMap_detIn,
    toLinearMap_heckeEnd]
  exact ((FRT.rep_eq_signFn_div_smul_signVec hq1 hε hε0 h1 h2).2 x).symm

open HeckeAlgebraB.ContentRep in
/-- For an admissible parameter `q ^ 2`, the determinant functional followed by the determinant
vector is the action of the sign idempotent of the Hecke algebra on `n` strands. -/
theorem detOut_detIn (ht : Admissible (q ^ 2)) :
    detOut q n ≫ detIn q n = heckeEnd q n n (signIdem ht n) :=
  detOut_detIn_of_sign ht.one_add_ne_zero (isIdempotentElem_signIdem ht n) (signIdem_ne_zero ht n)
    (T_mul_signIdem ht) (signIdem_mul_T ht)

end OqSL

end QuantumGroup
