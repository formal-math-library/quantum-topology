import Canon.Lemmas.FreeFermion.SpinBasis
import Canon.Lemmas.FreeFermion.DegreeOne

/-!
# The localizer of a trigonometric loop in the spin eigenbasis

In that basis the operator is a chain of two-level blocks, between neighbouring combinations of the
two end Hamiltonians, and two single blocks: the Hamiltonian at angle zero on the first vector and
the one at angle `π` on the last.
-/

namespace FreeFermion

open Matrix Finset
open scoped Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {e : G.ι → ℤˣ} {n : Type} [Fintype n] [DecidableEq n]

/-- The index set of the spin eigenbasis, doubled. -/
abbrev SpinIdx (n : Type) (j : ℕ) : Type := (n × Fin (2 * j + 1)) ⊕ (n × Fin (2 * j + 1))

/-- A combination of two matrices, varying with the basis vector. -/
noncomputable def blockComb {j : ℕ} (A B : Matrix n n ℂ) (a b : Fin (2 * j + 1) → ℝ) :
    Matrix (n × Fin (2 * j + 1)) (n × Fin (2 * j + 1)) ℂ :=
  A ⊗ₖ diagonal (fun k => (a k : ℂ)) + B ⊗ₖ diagonal (fun k => (b k : ℂ))

/-- The representation in the spin eigenbasis: the new generator has opposite signs on the two
halves, and an old one multiplies the `k`-th vector by the `k`-th power of its reflection sign. -/
noncomputable def spinRepU (R : Rep (G.ext e) n) (j : ℕ) (g : (G.ext e).ι) :
    Matrix (SpinIdx n j) (SpinIdx n j) ℂ :=
  g.elim (fromBlocks (R.gam ⊗ₖ 1) 0 0 (-(R.gam ⊗ₖ 1))) fun i =>
    fromBlocks (R.forget.U i ⊗ₖ diagonal fun k : Fin (2 * j + 1) => sgn (G.refl e i) ^ (k : ℕ)) 0 0
      (R.forget.U i ⊗ₖ diagonal fun k : Fin (2 * j + 1) => sgn (G.refl e i) ^ (k : ℕ))

/-- The change to the spin eigenbasis. -/
noncomputable def spinChange (R : Rep (G.ext e) n) (j : ℕ) :
    Matrix ((n × Site j) ⊕ (n × Site j)) (SpinIdx n j) ℂ :=
  fromBlocks (((Real.sqrt 2)⁻¹ : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ spinBasis j))
    (((Real.sqrt 2)⁻¹ : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ spinBasis j))
    ((((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) • (R.gam ⊗ₖ spinBasis j))
    (-((((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) • (R.gam ⊗ₖ spinBasis j)))

/-- The change to the spin eigenbasis is an isometry. -/
lemma spinChange_isometry (R : Rep (G.ext e) n) (j : ℕ) :
    (spinChange R j)ᴴ * spinChange R j = 1 := by
  have hs : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  simp only [spinChange, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_smul,
    conjTranspose_neg, conjTranspose_kronecker, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg, ← mul_kronecker_mul, Matrix.one_mul,
    R.gam_herm.eq, R.gam_mul_self, spinBasis_isometry, one_kronecker_one, smul_smul,
    Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
  rw [← fromBlocks_one]
  congr 1 <;> match_scalars <;> first
    | linear_combination (1 - Complex.I * Complex.I) * hs - (1 / 2 : ℂ) * Complex.I_mul_I
    | linear_combination (1 + Complex.I * Complex.I) * hs + (1 / 2 : ℂ) * Complex.I_mul_I

/-- The change to the spin eigenbasis is unitary. -/
lemma spinChange_coisometry (R : Rep (G.ext e) n) (j : ℕ) :
    spinChange R j * (spinChange R j)ᴴ = 1 := by
  have q' : Fin (2 * j + 1) ≃ Site j := Fintype.equivOfCardEq (by simp; omega)
  have q : SpinIdx n j ≃ (n × Site j) ⊕ (n × Site j) :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl n) q') (Equiv.prodCongr (Equiv.refl n) q')
  exact (mul_eq_one_comm_of_equiv q).1 (spinChange_isometry R j)

/-- The change of basis intertwines the representations. -/
lemma spinChange_rep (R : Rep (G.ext e) n) (j : ℕ) (g : (G.ext e).ι) :
    spinChange R j * spinRepU R j g =
      ((R.forget.onSites e j).double e).U g * cj ((G.ext e).anti g) (spinChange R j) := by
  cases g with
  | none =>
    simp only [spinRepU, spinChange, Rep.double, Option.elim, Symm.ext_anti, cj_false,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_neg, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, R.gam_mul_self, smul_smul]
    congr 1 <;> match_scalars <;> first
      | linear_combination ((Real.sqrt 2)⁻¹ : ℂ) * Complex.I_mul_I
      | linear_combination -((Real.sqrt 2)⁻¹ : ℂ) * Complex.I_mul_I
      | ring1
  | some i =>
    have hwc : sgn (G.c i * G.refl e i) *
        ((bif G.anti i then (starRingEnd ℂ) Complex.I else Complex.I) * sgn (G.c i * e i)) =
        Complex.I := by
      rcases Int.units_eq_one_or (G.c i) with hc | hc <;>
        rcases Int.units_eq_one_or (e i) with he | he <;>
        cases ha : G.anti i <;> simp [Symm.refl, Symm.phi, ha, hc, he]
    have hs : ∀ b : Bool, (bif b then (starRingEnd ℂ) ((Real.sqrt 2)⁻¹ : ℂ) else
        ((Real.sqrt 2)⁻¹ : ℂ)) = ((Real.sqrt 2)⁻¹ : ℂ) := fun b => by
      cases b <;> simp [Complex.conj_ofReal]
    have hI : ∀ b : Bool, (bif b then (starRingEnd ℂ) (((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) else
        ((Real.sqrt 2)⁻¹ : ℂ) * Complex.I) =
        ((Real.sqrt 2)⁻¹ : ℂ) * (bif b then (starRingEnd ℂ) Complex.I else Complex.I) := fun b => by
      cases b <;> simp [Complex.conj_ofReal]
    simp only [spinRepU, spinChange, Rep.double, Option.elim, Symm.ext_anti, Rep.onSites,
      cj_fromBlocks, cj_neg, cj_smul, hs, hI, cj_kronecker, cj_spinBasis, cj_one,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, R.forget_gam, siteMat_mul_spinBasis, smul_kronecker, smul_smul]
    congr 1 <;> match_scalars <;> first
      | ring1
      | linear_combination ((Real.sqrt 2)⁻¹ : ℂ) * hwc
      | linear_combination -((Real.sqrt 2)⁻¹ : ℂ) * hwc

/-- The operator in the spin eigenbasis, for given combinations along the basis. -/
noncomputable def spinOp (R : Rep (G.ext e) n) {j : ℕ} (A B : Matrix n n ℂ)
    (a₁ b₁ a₂ b₂ : Fin (2 * j + 1) → ℝ) : Matrix (SpinIdx n j) (SpinIdx n j) ℂ :=
  fromBlocks (blockComb A B a₁ b₁) ((-(Complex.I / j)) • (R.gam ⊗ₖ (stepUp j)ᴴ))
    ((Complex.I / j) • (R.gam ⊗ₖ stepUp j)) (blockComb A B a₂ b₂)

/-- A Kronecker product with a negated factor. -/
lemma neg_kronecker' {m l m' l' : Type*} (A : Matrix m m' ℂ) (B : Matrix l l' ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext p q; simp

/-- A Kronecker product with the second factor negated. -/
lemma kronecker_neg' {m l m' l' : Type*} (A : Matrix m m' ℂ) (B : Matrix l l' ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext p q; simp

/-- A step followed by reflection signs. -/
lemma diagonal_mul_stepUp (j : ℕ) (r : ℤˣ) :
    (diagonal fun k : Fin (2 * j + 1) => sgn r ^ (k : ℕ)) * stepUp j =
      sgn r • (stepUp j * diagonal fun k : Fin (2 * j + 1) => sgn r ^ (k : ℕ)) := by
  ext k l
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, stepUp, of_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, pow_succ, ← mul_assoc (sgn r), mul_comm (sgn r) (stepWeight j k : ℂ), mul_assoc,
      show sgn r * (sgn r ^ (k : ℕ) * sgn r) = sgn r ^ (k : ℕ) by
        rw [mul_comm, mul_assoc, sgn_mul_self, mul_one]]
    ring
  · simp

/-- The same for the adjoint step. -/
lemma diagonal_mul_stepDown (j : ℕ) (r : ℤˣ) :
    (diagonal fun k : Fin (2 * j + 1) => sgn r ^ (k : ℕ)) * (stepUp j)ᴴ =
      sgn r • ((stepUp j)ᴴ * diagonal fun k : Fin (2 * j + 1) => sgn r ^ (k : ℕ)) := by
  ext k l
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, conjTranspose_apply, stepUp, of_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h, pow_succ]; ring
  · simp

/-- The adjoint step is real. -/
lemma cj_stepUp (j : ℕ) (b : Bool) : cj b (stepUp j) = stepUp j := by
  cases b
  · rfl
  · ext k l
    simp only [cj, cond_true, Matrix.map_apply, stepUp, of_apply]
    split_ifs <;> simp

/-- The operator in the spin eigenbasis is Hermitian. -/
lemma isHermitian_spinOp {R : Rep (G.ext e) n} {j : ℕ} {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (a₁ b₁ a₂ b₂ : Fin (2 * j + 1) → ℝ) :
    (spinOp R A B a₁ b₁ a₂ b₂).IsHermitian := by
  have hd : ∀ a : Fin (2 * j + 1) → ℝ,
      (diagonal fun k => (a k : ℂ))ᴴ = diagonal fun k => (a k : ℂ) := fun a => by
    rw [diagonal_conjTranspose]; congr 1; funext k; exact Complex.conj_ofReal _
  rw [IsHermitian, spinOp, fromBlocks_conjTranspose]
  simp only [blockComb, conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker, hd, hA.eq,
    hB.eq, R.gam_herm.eq, conjTranspose_conjTranspose, Complex.star_def, map_neg, map_div₀,
    map_natCast, Complex.conj_I, neg_div, neg_neg]

/-- The operator in the spin eigenbasis is symmetric, if invertible. -/
lemma isHam_spinOp {R : Rep (G.ext e) n} {j : ℕ} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B)
    {a₁ b₁ a₂ b₂ : X → Fin (2 * j + 1) → ℝ}
    (hc : Continuous a₁ ∧ Continuous b₁ ∧ Continuous a₂ ∧ Continuous b₂)
    (hinv : ∀ i x, a₁ (τ i x) = a₁ x ∧ b₁ (τ i x) = b₁ x ∧ a₂ (τ i x) = a₂ x ∧ b₂ (τ i x) = b₂ x)
    {S : Rep (G.ext e) (SpinIdx n j)} (hS : ∀ g, S.U g = spinRepU R j g)
    (hu : ∀ x, IsUnit (spinOp R (A x) (B x) (a₁ x) (b₁ x) (a₂ x) (b₂ x))) :
    IsHam S (extAct e τ) fun x => spinOp R (A x) (B x) (a₁ x) (b₁ x) (a₂ x) (b₂ x) where
  continuous := by
    have := hA.continuous; have := hB.continuous
    obtain ⟨h1, h2, h3, h4⟩ := hc
    refine Continuous.matrix_fromBlocks ?_ continuous_const continuous_const ?_ <;>
    · refine continuous_matrix fun p q => ?_
      simp only [blockComb, Matrix.add_apply, kroneckerMap_apply, diagonal_apply]
      by_cases hpq : p.2 = q.2 <;> simp only [hpq, if_true, if_false] <;> fun_prop
  herm x := isHermitian_spinOp (hA.herm x) (hB.herm x) _ _ _ _
  unit := hu
  equiv g x := by
    unfold EquivAt
    rw [hS]
    cases g with
    | none =>
      have hγA := hA.gam_anticomm x
      have hγB := hB.gam_anticomm x
      simp only [spinRepU, spinOp, blockComb, extAct, Option.elim, Symm.ext_anti, Symm.ext_c,
        cj_false, sgn_neg_one, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, ← mul_kronecker_mul, hγA, hγB, R.gam_mul_self, Matrix.one_mul,
        Matrix.mul_one, ContinuousMap.id_apply, fromBlocks_smul, neg_kronecker']
      congr 1 <;> module
    | some i =>
      have ha := hA.equiv (some i) x
      have hb := hB.equiv (some i) x
      simp only [EquivAt, extAct, Option.elim, Symm.ext_anti, Symm.ext_c] at ha hb
      have ha' : R.forget.U i * cj (G.anti i) (A x) = sgn (G.c i) • (A (τ i x) * R.forget.U i) := ha
      have hb' : R.forget.U i * cj (G.anti i) (B x) = sgn (G.c i) • (B (τ i x) * R.forget.U i) := hb
      have hd : ∀ a : Fin (2 * j + 1) → ℝ,
          cj (G.anti i) (diagonal fun k => (a k : ℂ)) = diagonal fun k => (a k : ℂ) := fun a => by
        cases G.anti i
        · rfl
        · ext p q; rcases eq_or_ne p q with rfl | h <;> simp [cj, *]
      have hcomm : ∀ a : Fin (2 * j + 1) → ℝ,
          (diagonal fun k : Fin (2 * j + 1) => sgn (G.refl e i) ^ (k : ℕ)) *
            (diagonal fun k => (a k : ℂ)) = (diagonal fun k => (a k : ℂ)) *
            diagonal fun k : Fin (2 * j + 1) => sgn (G.refl e i) ^ (k : ℕ) := fun a => by
        simp [diagonal_mul_diagonal, mul_comm]
      have hI : sgn (G.c i * e i) * sgn (G.refl e i) *
          (bif G.anti i then (starRingEnd ℂ) (Complex.I / j) else Complex.I / j) =
          sgn (G.c i) * (Complex.I / j) := by
        rcases Int.units_eq_one_or (G.c i) with hc' | hc' <;>
          rcases Int.units_eq_one_or (e i) with he | he <;>
          cases ha : G.anti i <;> simp [Symm.refl, Symm.phi, ha, hc', he, neg_div]
      have hn : (bif G.anti i then (starRingEnd ℂ) (-(Complex.I / j)) else -(Complex.I / j)) =
          -(bif G.anti i then (starRingEnd ℂ) (Complex.I / j) else Complex.I / j) := by
        cases G.anti i <;> simp
      obtain ⟨e1, e2, e3, e4⟩ := hinv i x
      simp only [spinRepU, spinOp, blockComb, extAct, Option.elim, Symm.ext_anti, Symm.ext_c, e1,
        e2, e3, e4, cj_fromBlocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, cj_add, cj_smul, cj_kronecker, hd, cj_conjTranspose, cj_stepUp, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ha', hb',
        R.forget_gam, hcomm, diagonal_mul_stepUp, diagonal_mul_stepDown, smul_kronecker,
        kronecker_smul, smul_smul, fromBlocks_smul, smul_add, hn]
      congr 1 <;> match_scalars <;> first
        | ring1
        | linear_combination hI
        | linear_combination -hI

end FreeFermion
