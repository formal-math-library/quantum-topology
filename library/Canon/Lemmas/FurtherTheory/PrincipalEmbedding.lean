/-
The principal homomorphism is a topological embedding and its image fixes no proper subspace.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The principal embedding of `PGL₂(ℝ)` in `PGL_m(ℝ)`

For `m ≥ 2` the principal homomorphism `PGL₂(ℝ) → PGL_m(ℝ)` is continuous and induces the
topology of `PGL₂(ℝ)`: where its first diagonal entry is non-zero, a matrix in the image
determines its preimage by rational functions of the entries of its upper left `2 × 2` corner.
No proper subspace of `ℝ^m` is invariant under the image.

## Main statements

* `FurtherTheory.principalHom_entry`: the entries, as coefficients of a polynomial in one variable.
* `FurtherTheory.continuous_fuchsianLift_id`, `FurtherTheory.isInducing_fuchsianLift_id`.
* `FurtherTheory.isInducing_pslToPGL`.
* `FurtherTheory.eq_bot_or_eq_top_of_principalHom_stable`.
-/

open scoped MatrixGroups Polynomial Topology
open Matrix FockGoncharov

noncomputable section

namespace FurtherTheory

section Entries

variable {R : Type*} [CommRing R]

/-- The linear form `a + c T` in the dehomogenised variable, for a column `(a, c)`. -/
def columnForm (g : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) : R[X] :=
  Polynomial.C (g 0 j) + Polynomial.C (g 1 j) * Polynomial.X

/-- The `(i, j)` entry of the principal image of `g` is the coefficient of `T^i` in
`(a + c T)^(m - 1 - j) (b + d T)^j`. -/
theorem principalHom_entry (m : ℕ) (g : GL (Fin 2) R) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j =
      (columnForm g.val 0 ^ (m - 1 - (j : ℕ)) * columnForm g.val 1 ^ (j : ℕ)).coeff i := by
  have hm : 0 < m := i.pos
  set ψ : MvPolynomial (Fin 2) R →ₐ[R] R[X] := MvPolynomial.aeval ![1, Polynomial.X] with hψ
  set p := linearSubst g.val (MvPolynomial.monomial (formExponent j) (1 : R)) with hp
  have hhom : p.IsHomogeneous (m - 1) :=
    isHomogeneous_linearSubst _ (MvPolynomial.isHomogeneous_monomial _ (degree_formExponent j))
  have hmon : ∀ (k : Fin m) (c : R), ψ (MvPolynomial.monomial (formExponent k) c) =
      Polynomial.C c * Polynomial.X ^ (k : ℕ) := fun k c => by
    rw [hψ, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_two, formExponent]
  have h1 : ψ p = columnForm g.val 0 ^ (m - 1 - (j : ℕ)) * columnForm g.val 1 ^ (j : ℕ) := by
    rw [hp, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [linearSubst, hψ, columnForm, Fin.sum_univ_two, formExponent]
  rw [← h1, eq_sum_formExponent hm hhom, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single i]
  · rw [hmon, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    rfl
  · intro k _ hk
    rw [hmon, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hk (Fin.ext h.symm)]
  · simp

/-- The constant and linear coefficients of `(a + c T)^n (b + d T)`. -/
theorem coeff_pow_mul (a b c d : R) (n : ℕ) :
    let p := (Polynomial.C a + Polynomial.C c * Polynomial.X) ^ n
    let q := Polynomial.C b + Polynomial.C d * Polynomial.X
    p.coeff 0 = a ^ n ∧ p.coeff 1 = n * a ^ (n - 1) * c ∧
      (p * q).coeff 0 = a ^ n * b ∧
      (p * q).coeff 1 = n * a ^ (n - 1) * c * b + a ^ n * d := by
  intro p q
  have h0 : p.coeff 0 = a ^ n := by
    simp [p, Polynomial.coeff_zero_eq_eval_zero]
  have h1 : p.coeff 1 = n * a ^ (n - 1) * c := by
    have h := Polynomial.coeff_derivative p 0
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    rw [← h, Polynomial.coeff_zero_eq_eval_zero]
    simp [p, Polynomial.derivative_pow]
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, h0]
    simp [q]
  · rw [mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, h0, h1]

end Entries

section Continuity

/-- A family of real polynomials with continuous coefficients. -/
def HasContinuousCoeff {X : Type*} [TopologicalSpace X] (p : X → ℝ[X]) : Prop :=
  ∀ k, Continuous fun x => (p x).coeff k

/-- Products keep the coefficients continuous. -/
theorem HasContinuousCoeff.mul {X : Type*} [TopologicalSpace X] {p q : X → ℝ[X]}
    (hp : HasContinuousCoeff p) (hq : HasContinuousCoeff q) :
    HasContinuousCoeff fun x => p x * q x := fun k => by
  simp only [Polynomial.coeff_mul]
  exact continuous_finsetSum _ fun kl _ => (hp kl.1).mul (hq kl.2)

/-- Powers keep the coefficients continuous. -/
theorem HasContinuousCoeff.pow {X : Type*} [TopologicalSpace X] {p : X → ℝ[X]}
    (hp : HasContinuousCoeff p) : ∀ n : ℕ, HasContinuousCoeff fun x => p x ^ n
  | 0 => fun k => by simpa using continuous_const
  | n + 1 => by simpa [pow_succ] using (hp.pow n).mul hp

/-- The principal homomorphism is continuous on matrices. -/
theorem continuous_principalHom (m : ℕ) :
    Continuous (principalHom m : GL (Fin 2) ℝ → GL (Fin m) ℝ) := by
  have hcol : ∀ j, HasContinuousCoeff fun g : GL (Fin 2) ℝ => columnForm g.val j := fun j k => by
    simp only [columnForm, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X]
    refine Continuous.add ?_
      (Continuous.mul (Units.continuous_val.matrix_elem 1 j) continuous_const)
    split_ifs
    · exact Units.continuous_val.matrix_elem 0 j
    · exact continuous_const
  have hval : Continuous fun g : GL (Fin 2) ℝ =>
      (principalHom m g : Matrix (Fin m) (Fin m) ℝ) := continuous_matrix fun i j => by
    simp only [principalHom_entry]
    exact ((hcol 0).pow _).mul ((hcol 1).pow _) i
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  exact (hval.comp continuous_inv).congr fun g => by
    rw [Function.comp_apply, map_inv]

/-- The principal homomorphism of the projective groups is continuous. -/
theorem continuous_fuchsianLift_id (m : ℕ) :
    Continuous (fuchsianLift m (MonoidHom.id (RealPGL 2))) :=
  (QuotientGroup.isQuotientMap_mk (Subgroup.center (GL (Fin 2) ℝ))).continuous_iff.2
    (QuotientGroup.continuous_mk.comp (continuous_principalHom m))

end Continuity

section Inducing

/-- For invertible real matrices the topology is that of the entries. -/
theorem isEmbedding_gl_val (n : ℕ) :
    Topology.IsEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine Units.isEmbedding_val_mk' (f := fun A => A⁻¹) (fun A hA => ?_) fun u => ?_
  · exact (continuousAt_matrix_inv A (continuousAt_inv₀
      ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => Ring.inverse_eq_inv x))).continuousWithinAt
  · exact (Matrix.coe_units_inv u).symm

variable (n : ℕ)

/-- The `2 × 2` matrix that an element of the image in `GL_{n+2}` determines, where its first
diagonal entry is non-zero. -/
def cornerChart (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, A 0 1 / A 0 0;
    A 1 0 / ((n + 1 : ℕ) * A 0 0),
    A 1 1 / A 0 0 - n * (A 0 1 / A 0 0) * (A 1 0 / ((n + 1 : ℕ) * A 0 0))]

/-- The first diagonal entry of the principal image is a power of the first entry. -/
theorem principalHom_zero_zero (g : GL (Fin 2) ℝ) :
    (principalHom (n + 2) g).val 0 0 = g.val 0 0 ^ (n + 1) := by
  obtain ⟨h, -⟩ := coeff_pow_mul (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) (n + 1)
  rw [principalHom_entry]
  simpa [columnForm] using h

/-- The chart gives back `g` up to the scalar `a`. -/
theorem cornerChart_smul_principalHom (g : GL (Fin 2) ℝ) (ha : g.val 0 0 ≠ 0) {u : ℝ}
    (hu : u ≠ 0) :
    cornerChart n (u • (principalHom (n + 2) g).val) = (g.val 0 0)⁻¹ • g.val := by
  obtain ⟨h0, h1, -, -⟩ := coeff_pow_mul (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) (n + 1)
  obtain ⟨-, -, h2, h3⟩ := coeff_pow_mul (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) n
  have e00 := principalHom_zero_zero n g
  have e10 : (principalHom (n + 2) g).val 1 0 =
      (n + 1 : ℕ) * g.val 0 0 ^ n * g.val 1 0 := by
    rw [principalHom_entry]
    simpa [columnForm] using h1
  have e01 : (principalHom (n + 2) g).val 0 1 = g.val 0 0 ^ n * g.val 0 1 := by
    rw [principalHom_entry]
    simpa [columnForm] using h2
  have e11 : (principalHom (n + 2) g).val 1 1 =
      n * g.val 0 0 ^ (n - 1) * g.val 1 0 * g.val 0 1 + g.val 0 0 ^ n * g.val 1 1 := by
    rw [principalHom_entry]
    simpa [columnForm] using h3
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cornerChart, Matrix.smul_apply, smul_eq_mul, e00, e10, e01, e11, Fin.zero_eta,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
  · field_simp
  · field_simp
    ring
  · push_cast
    field_simp
    ring
  · cases n with
    | zero => push_cast; field_simp; ring
    | succ k =>
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/-- The chart is continuous where it is used. -/
theorem continuousAt_cornerChart :
    ContinuousAt (cornerChart n) 1 := by
  have h : ∀ i j, ContinuousAt
      (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ => A i j) 1 := fun i j =>
    (continuous_id.matrix_elem i j).continuousAt
  have h00 : (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) 0 0 ≠ 0 := by simp
  have hn : ((n + 1 : ℕ) : ℝ) * (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) 0 0 ≠ 0 :=
    mul_ne_zero (by positivity) h00
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [cornerChart, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  · exact continuousAt_const
  · exact (h 0 1).div (h 0 0) h00
  · exact (h 1 0).div (continuousAt_const.mul (h 0 0)) hn
  · exact ((h 1 1).div (h 0 0) h00).sub
      ((continuousAt_const.mul ((h 0 1).div (h 0 0) h00)).mul
        ((h 1 0).div (continuousAt_const.mul (h 0 0)) hn))

/-- For `m ≥ 2` the principal homomorphism induces the topology of `PGL₂(ℝ)`. -/
theorem isInducing_fuchsianLift_id {m : ℕ} (hm : 2 ≤ m) :
    Topology.IsInducing (fuchsianLift m (MonoidHom.id (RealPGL 2))) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  refine IsTopologicalGroup.isInducing_iff_nhds_one.2 (le_antisymm ?_ ?_)
  · exact (((continuous_fuchsianLift_id _).tendsto 1).mono_right
      (by rw [map_one])).le_comap
  · intro V hV
    have hV' : ((↑) : GL (Fin 2) ℝ → RealPGL 2) ⁻¹' V ∈ 𝓝 (1 : GL (Fin 2) ℝ) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hV
    rw [(isEmbedding_gl_val 2).nhds_eq_comap] at hV'
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV'
    set U' : Set (GL (Fin (n + 2)) ℝ) :=
      {A | A.val 0 0 ≠ 0 ∧ cornerChart n A.val ∈ W}
    have hU' : U' ∈ 𝓝 (1 : GL (Fin (n + 2)) ℝ) := by
      refine Filter.inter_mem ?_ ?_
      · exact (isOpen_ne.preimage (Units.continuous_val.matrix_elem 0 0)).mem_nhds
          (by simp)
      · refine ((continuousAt_cornerChart n).comp_of_eq Units.continuous_val.continuousAt
          Units.val_one).preimage_mem_nhds ?_
        have h1 : cornerChart n (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) =
            ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [cornerChart]
        show W ∈ 𝓝 (cornerChart n _)
        rw [Units.val_one, h1]
        exact hW
    refine Filter.mem_comap.2 ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds hU', ?_⟩
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨A, ⟨hA0, hAW⟩, hA⟩ := hx
    have hA' : (A : RealPGL (n + 2)) = (principalHom (n + 2) g : GL (Fin (n + 2)) ℝ) := hA
    rw [QuotientGroup.eq, GeneralLinearGroup.center_eq_range_scalar] at hA'
    obtain ⟨u, hu⟩ := hA'
    have hmul : principalHom (n + 2) g = A * GeneralLinearGroup.scalar (Fin (n + 2)) u := by
      rw [hu, mul_inv_cancel_left]
    have hval : A.val = (u : ℝ)⁻¹ • (principalHom (n + 2) g).val := by
      rw [hmul]
      ext i j
      simp [Matrix.mul_diagonal]
      field_simp
    have ha : g.val 0 0 ≠ 0 := by
      intro h
      refine hA0 ?_
      rw [hval, Matrix.smul_apply, principalHom_zero_zero, h]
      simp
    rw [hval, cornerChart_smul_principalHom n g ha (inv_ne_zero u.ne_zero)] at hAW
    have hg : g * GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (g.val 0 0)⁻¹ (inv_ne_zero ha)) ∈
        ((↑) : GL (Fin 2) ℝ → RealPGL 2) ⁻¹' V := by
      refine hWV ?_
      show _ ∈ W
      convert hAW using 1
      ext i j
      simp [Matrix.mul_diagonal, mul_comm]
    have hc : GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (g.val 0 0)⁻¹ (inv_ne_zero ha)) ∈
        Subgroup.center (GL (Fin 2) ℝ) := by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨_, rfl⟩
    rwa [Set.mem_preimage, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hc,
      mul_one] at hg

/-- The inclusion of `PSL₂(ℝ)` induces its topology: divide by the root of the determinant. -/
theorem isInducing_pslToPGL : Topology.IsInducing pslToPGL := by
  refine IsTopologicalGroup.isInducing_iff_nhds_one.2 (le_antisymm ?_ ?_)
  · have hc : Continuous pslToPGL :=
      (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, ℝ))).continuous_iff.2
        (QuotientGroup.continuous_mk.comp (by fun_prop))
    exact ((hc.tendsto 1).mono_right (by rw [map_one])).le_comap
  · intro V hV
    have hV' : ((↑) : SL(2, ℝ) → PSL(2, ℝ)) ⁻¹' V ∈ 𝓝 (1 : SL(2, ℝ)) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hV
    have hN :=
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.nhds_eq_comap (1 : SL(2, ℝ))
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 (hN.ge hV')
    set N : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun A =>
      (Real.sqrt A.val.det)⁻¹ • A.val
    set U' : Set (GL (Fin 2) ℝ) := {A | 0 < A.val.det ∧ N A ∈ W}
    have hU' : U' ∈ 𝓝 (1 : GL (Fin 2) ℝ) := by
      refine Filter.inter_mem ?_ ?_
      · exact (isOpen_Ioi.preimage Units.continuous_val.matrix_det).mem_nhds (by simp)
      · have hN : ContinuousAt N 1 :=
          ((Real.continuous_sqrt.comp Units.continuous_val.matrix_det).continuousAt.inv₀
            (by simp)).smul Units.continuous_val.continuousAt
        refine hN.preimage_mem_nhds ?_
        rw [show N 1 = ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) by simp [N]]
        exact hW
    refine Filter.mem_comap.2 ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds hU', ?_⟩
    intro x hx
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨A, ⟨hd, hAW⟩, hA⟩ := hx
    have hA' : (A : RealPGL 2) = (Matrix.SpecialLinearGroup.toGL M : GL (Fin 2) ℝ) := hA
    rw [QuotientGroup.eq, GeneralLinearGroup.center_eq_range_scalar] at hA'
    obtain ⟨u, hu⟩ := hA'
    have hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = (u : ℝ) • A.val := by
      have e := congrArg Units.val (eq_inv_mul_iff_mul_eq.1 hu)
      rw [← Matrix.SpecialLinearGroup.coe_GL_coe_matrix M]
      refine e.symm.trans ?_
      ext i j
      simp [Matrix.mul_diagonal, mul_comm]
    have hdet : (u : ℝ) ^ 2 * A.val.det = 1 := by
      rw [← M.2, hM, Matrix.det_smul, Fintype.card_fin]
    have hsq : Real.sqrt A.val.det * |(u : ℝ)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hd.le, mul_comm, hdet, Real.sqrt_one]
    have hinv : (Real.sqrt A.val.det)⁻¹ = |(u : ℝ)| := inv_eq_of_mul_eq_one_right hsq
    simp only [N, hinv] at hAW
    rcases abs_choice (u : ℝ) with he | he
    · exact hWV (show (M : Matrix (Fin 2) (Fin 2) ℝ) ∈ W by rwa [hM, ← he])
    · have hneg : ((-M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈ W := by
        rwa [Matrix.SpecialLinearGroup.coe_neg, hM, ← neg_smul, ← he]
      have hc : (-1 : SL(2, ℝ)) ∈ Subgroup.center SL(2, ℝ) :=
        Subgroup.mem_center_iff.2 fun B => by simp
      have hmem : ((-M : SL(2, ℝ)) : PSL(2, ℝ)) ∈ V :=
        hWV (show (-M : SL(2, ℝ)).1 ∈ W from hneg)
      rwa [show -M = M * -1 by simp, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 hc, mul_one] at hmem

end Inducing

section Irreducible

/-- Upper unipotents fill the upper triangle and lower ones the lower triangle. -/
theorem principalHom_column_ne_zero {m : ℕ} (j i : Fin m) :
    ∃ g : GL (Fin 2) ℝ, (principalHom m g).val i j ≠ 0 := by
  rcases le_or_gt (i : ℕ) j with h | h
  · set g : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two])
    have hg : g.val = !![1, 1; 0, 1] := rfl
    refine ⟨g, ?_⟩
    rw [principalHom_entry, hg]
    simp [columnForm, add_comm (1 : ℝ[X]), Polynomial.coeff_X_add_one_pow, (Nat.choose_pos h).ne']
  · set g : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two])
    have hg : g.val = !![1, 0; 1, 1] := rfl
    refine ⟨g, ?_⟩
    rw [principalHom_entry, hg]
    simp only [columnForm, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      map_one, map_zero, one_mul, zero_add, add_comm (1 : ℝ[X])]
    rw [show (i : ℕ) = (i - j : ℕ) + j by omega, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_X_add_one_pow]
    exact Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'

/-- The image of `diag (2, 1)` has different powers of two on the diagonal. -/
theorem principalHom_two_one (m : ℕ) {g : GL (Fin 2) ℝ} (hg : g.val = !![2, 0; 0, 1])
    (i j : Fin m) :
    (principalHom m g).val i j = if i = j then 2 ^ (m - 1 - (i : ℕ)) else 0 := by
  rw [principalHom_entry, hg]
  simp [columnForm, ← map_pow, Fin.ext_iff]
  split_ifs with h
  · rw [h]
  · rfl

/-- No proper subspace of `ℝ^m` is invariant under all principal images. -/
theorem eq_bot_or_eq_top_of_principalHom_stable {m : ℕ} (W : Submodule ℝ (Fin m → ℝ))
    (h : ∀ g : GL (Fin 2) ℝ, ∀ v ∈ W, (principalHom m g).val *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun hW => ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
  set c : Fin m → ℝ := fun i => 2 ^ (m - 1 - (i : ℕ))
  have hc : ∀ i k : Fin m, i ≠ k → c i ≠ c k := fun i k hik e => hik (Fin.ext (by
    have := (pow_right_strictMono₀ (one_lt_two (α := ℝ))).injective e
    omega))
  have hdiag : ∀ w ∈ W, (fun i => c i * w i) ∈ W := fun w hw => by
    set g : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp [det_fin_two])
    have hg : g.val = !![2, 0; 0, 1] := rfl
    convert h g w hw using 1
    funext i
    simp [Matrix.mulVec, dotProduct, principalHom_two_one m hg, c]
  have hsingle : ∀ w ∈ W, ∀ k, Pi.single k (w k) ∈ W := by
    intro w hw k
    have key : ∀ s : Finset (Fin m), k ∉ s → ∃ u ∈ W, u k = w k ∧ ∀ i ∈ s, u i = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨w, hw, rfl, by simp⟩
      | @insert a s ha ih =>
        intro hk
        obtain ⟨hka, hks⟩ : k ≠ a ∧ k ∉ s := by simpa using hk
        obtain ⟨u, hu, huk, hus⟩ := ih hks
        refine ⟨(c k - c a)⁻¹ • ((fun i => c i * u i) - c a • u),
          W.smul_mem _ (W.sub_mem (hdiag u hu) (W.smul_mem _ hu)), ?_, ?_⟩
        · have := sub_ne_zero.2 (hc k a hka)
          simp [← huk]
          field_simp
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · simp
          · simp [hus i hi]
    obtain ⟨u, hu, huk, hu0⟩ := key (Finset.univ.erase k) (by simp)
    convert hu using 1
    funext i
    by_cases hi : i = k
    · subst hi; simp [huk]
    · simp [hi, hu0 i (by simp [hi])]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hej : Pi.single j (1 : ℝ) ∈ W := by
    have := W.smul_mem (v j)⁻¹ (hsingle v hv j)
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hj] at this
  have hall : ∀ i, Pi.single i (1 : ℝ) ∈ W := fun i => by
    obtain ⟨g, hg⟩ := principalHom_column_ne_zero j i
    have := W.smul_mem ((principalHom m g).val i j)⁻¹ (hsingle _ (h g _ hej) i)
    rwa [← Pi.single_smul, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply,
      inv_mul_cancel₀ hg] at this
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [pi_eq_sum_univ' x]
  exact W.sum_mem fun i _ => W.smul_mem _ (hall i)

end Irreducible

end FurtherTheory
