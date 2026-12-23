/-
The base change of a based complex with two terms.
-/
import Canon.Lemmas.KTheory.BaseChangeIso
import Canon.Lemmas.KTheory.TorsionTwoTerm

/-!
# The torsion of the base change of a complex with two terms

* `BasedChainComplex.matrixEquiv`: the automorphism of `R^p` given by an invertible matrix.
* `BasedChainComplex.exists_simpleStabilization_baseChange_of_two_term`: if a based complex over
  `S` vanishes outside the degrees `n + 1` and `n` and the ring homomorphism `f : S → R` sends
  the matrix of its differential, in its bases, to an invertible matrix `U`, then the base change
  along `f` has a simple stabilization, whose torsion is the class of `U` to the power `(-1)ⁿ`.
* `BasedChainComplex.exists_simpleStabilization_baseChange_scaledSimple_of_eq_zero`: the complex
  `S^r → S^r`, `x ↦ a x`, in the degrees `n + 1` and `n`, after a base change that sends `a` to a
  unit `u`: the torsion is the class of the scalar matrix `u · 1_r` to the power `(-1)ⁿ`, and
  the determinant of that class is `u^r` (`AlgebraicKTheory.ReducedK₁.det_scalarClass`).
* `BasedChainComplex.repr_unitsSMul_const`, `BasedChainComplex.det_scalarUnit`,
  `BasedChainComplex.scalarUnit_mul_apply`: the coordinates in a basis multiplied by a unit, and
  the determinant and the entries of a product with a scalar matrix.
-/

universe u v

open AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

variable {R : Type u} [Ring R]

/-- The transposed matrix with entries in the opposite ring: its action on row vectors over
`Rᵐᵒᵖ` is the action of the matrix on column vectors over `R`. -/
def opMatrix {p : ℕ} (A : Matrix (Fin p) (Fin p) R) : Matrix (Fin p) (Fin p) Rᵐᵒᵖ :=
  Matrix.of fun i j => MulOpposite.op (A j i)

/-- Transposing into the opposite ring reverses products. -/
theorem opMatrix_mul {p : ℕ} (A B : Matrix (Fin p) (Fin p) R) :
    opMatrix B * opMatrix A = opMatrix (A * B) := by
  ext i j
  simp only [opMatrix, Matrix.mul_apply, Matrix.of_apply, ← MulOpposite.op_mul,
    ← Finset.op_sum]

/-- The transpose of the unit matrix into the opposite ring is the unit matrix. -/
theorem opMatrix_one {p : ℕ} : opMatrix (1 : Matrix (Fin p) (Fin p) R) = 1 := by
  ext i j
  simp only [opMatrix, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h2 h3 h3
  · rfl
  · exact absurd h2.symm h3
  · exact absurd h3.symm h2
  · rfl

/-- The automorphism `x ↦ U x` of `R^p` given by an invertible matrix `U`. -/
def matrixEquiv {p : ℕ} (U : GL (Fin p) R) : (Fin p → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin p → Rᵐᵒᵖ) :=
  LinearEquiv.ofLinearMap
    (Matrix.vecMulLinear (opMatrix (U : Matrix (Fin p) (Fin p) R)))
    (Matrix.vecMulLinear (opMatrix ((U⁻¹ : GL (Fin p) R) : Matrix (Fin p) (Fin p) R)))
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
        Matrix.vecMul_vecMul, opMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        opMatrix_one, Matrix.vecMul_one, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
        Matrix.vecMul_vecMul, opMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        opMatrix_one, Matrix.vecMul_one, LinearMap.id_apply])

/-- The coordinates of the image of a vector under the automorphism of an invertible matrix. -/
theorem matrixEquiv_apply {p : ℕ} (U : GL (Fin p) R) (v : Fin p → Rᵐᵒᵖ) (j : Fin p) :
    matrixEquiv U v j = ∑ i, v i * MulOpposite.op ((U : Matrix (Fin p) (Fin p) R) j i) :=
  rfl

/-- The automorphism of an invertible matrix sends the `j`-th standard basis vector to the
`j`-th column. -/
theorem matrixEquiv_single {p : ℕ} (U : GL (Fin p) R) (i j : Fin p) :
    matrixEquiv U (Pi.single j 1) i = MulOpposite.op ((U : Matrix (Fin p) (Fin p) R) i j) := by
  rw [matrixEquiv_apply, Finset.sum_eq_single j (fun l _ hl => by
    rw [Pi.single_eq_of_ne hl, zero_mul]) (fun hj => absurd (Finset.mem_univ j) hj),
    Pi.single_eq_same, one_mul]

/-- The matrix of the automorphism of an invertible matrix, followed by a renumbering of the
coordinates, in the standard bases. -/
theorem toMatrix_matrixEquiv {p q : ℕ} (h : p = q) (U : GL (Fin p) R) :
    toMatrix (Pi.basisFun Rᵐᵒᵖ (Fin p)) ((Pi.basisFun Rᵐᵒᵖ (Fin q)).reindex (finCongr h.symm))
      ((matrixEquiv U).trans
        (LinearEquiv.funCongrLeft Rᵐᵒᵖ Rᵐᵒᵖ (finCongr h.symm))).toLinearMap =
      (U : Matrix (Fin p) (Fin p) R) := by
  subst h
  ext i j
  have h1 : (((Pi.basisFun Rᵐᵒᵖ (Fin p)).reindex (finCongr rfl)).repr
      (((matrixEquiv U).trans (LinearEquiv.funCongrLeft Rᵐᵒᵖ Rᵐᵒᵖ (finCongr rfl)))
        (Pi.basisFun Rᵐᵒᵖ (Fin p) j))) i =
      MulOpposite.op ((U : Matrix (Fin p) (Fin p) R) i j) := by
    rw [Module.Basis.repr_reindex_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    exact matrixEquiv_single U i j
  exact congrArg MulOpposite.unop h1

variable {S : Type v} [Ring S]

/-- **The torsion of the base change of a complex with two terms**: if the based complex `C`
over `S` vanishes outside the degrees `n + 1` and `n` and the ring homomorphism `f : S → R` sends
the matrix of its differential, in the bases of `C`, to an invertible matrix `U`, then `C ⊗_S R`
has a simple stabilization, whose torsion is the class of `U` to the power `(-1)ⁿ`. -/
theorem exists_simpleStabilization_baseChange_of_two_term (f : S →+* R)
    (C : BasedChainComplex S) (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0)
    (hr : C.rank (n + 1) = C.rank n) (U : GL (Fin (C.rank (n + 1))) R)
    (hU : ∀ i j, (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((C.basis n).repr
        ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) (finCongr hr i)))) :
    ∃ s : (C.baseChange f).SimpleStabilization, isoTorsion s.iso s.rank_eq =
      (QuotientGroup.mk (QuotientGroup.mk
        (Matrix.StableGeneralLinearGroup.of R (C.rank (n + 1)) U)) : ReducedK₁ R) ^
          ((n.negOnePow : ℤˣ) : ℤ) := by
  let e : (C.baseChange f).complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] (C.baseChange f).complex.X n :=
    (matrixEquiv U).trans (LinearEquiv.funCongrLeft Rᵐᵒᵖ Rᵐᵒᵖ (finCongr hr.symm))
  have hev : ∀ (x : Fin (C.rank (n + 1)) → Rᵐᵒᵖ) (j : Fin (C.rank n)),
      e x j = matrixEquiv U x (finCongr hr.symm j) := fun x j => rfl
  have he : ∀ x, e x = ((C.baseChange f).complex.d (n + 1) n).hom x := by
    intro x
    funext j
    rw [baseChange_d_apply]
    refine (hev x j).trans ((matrixEquiv_apply U x _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU]
    rfl
  obtain ⟨s, hs⟩ := exists_simpleStabilization_of_two_term (C.baseChange f) n h0 hr e he
  refine ⟨s, hs.trans ?_⟩
  rw [k1Class_eq_mk_of ⟨(C.baseChange f).complex.X (n + 1), (C.baseChange f).rank (n + 1),
    (C.baseChange f).basis (n + 1)⟩ ⟨(C.baseChange f).complex.X n, (C.baseChange f).rank n,
    (C.baseChange f).basis n⟩ e hr U (toMatrix_matrixEquiv hr U).symm]
  rfl

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- If the ranks `k` vanish outside the degree `n + 1` and `f a = u` is a unit, the base change
along `f` of the complex `S^r → S^r`, `x ↦ a x`, in the degrees `n + 1` and `n` has a simple
stabilization, whose torsion is the class of the scalar matrix `u · 1_r` to the power `(-1)ⁿ`. -/
theorem exists_simpleStabilization_baseChange_scaledSimple_of_eq_zero (f : S →+* R) (k : ℤ → ℕ)
    (hk : (Function.support k).Finite) (a : S) (u : Rˣ) (hu : f a = u) (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → k m = 0) :
    ∃ s : ((scaledSimple k hk a).baseChange f).SimpleStabilization,
      isoTorsion s.iso s.rank_eq =
        (QuotientGroup.mk (scalarClass (k (n + 1)) u) : ReducedK₁ R) ^
          ((n.negOnePow : ℤˣ) : ℤ) := by
  refine ⟨(scaledSimpleStab k hk u).transport (baseChangeScaledSimpleIso f k hk a u hu).symm
    (fun _ => rfl), (SimpleStabilization.isoTorsion_transport _ _ _).trans
      ((congrArg (isoTorsion (scaledSimpleStab k hk u).iso (scaledSimpleStab k hk u).rank_eq * ·)
        (isoTorsion_baseChangeIso_symm f _ _ (fun _ => rfl) _ _ _)).trans
          ((mul_one _).trans ?_))⟩
  rw [isoTorsion_scaledSimpleStab, finprod_eq_single _ n fun m hm => ?_]
  rw [h0 (m + 1) fun h => hm (by omega), scalarClass_zero, QuotientGroup.mk_one, one_zpow]

/-- The coordinates in a basis whose vectors are all multiplied by one unit `u`: the coordinates
in the given basis, multiplied by `u⁻¹` on the right. -/
theorem repr_unitsSMul_const {ι A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A M) (u : Aˣ) (x : M) (i : ι) :
    (b.unitsSMul fun _ => u).repr x i = b.repr x i * ((u⁻¹ : Aˣ) : A) := by
  classical
  have h : ((b.unitsSMul fun _ => u).coord i) =
      (LinearMap.toSpanSingleton A A ((u⁻¹ : Aˣ) : A)).comp (b.coord i) := by
    refine b.ext fun j => ?_
    have hj : b j = ((u⁻¹ : Aˣ) : A) • (b.unitsSMul fun _ => u) j := by
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, LinearMap.toSpanSingleton_apply]
    conv_lhs => rw [hj, map_smul, Module.Basis.repr_self]
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs <;> simp
  exact congrArg (fun g : M →ₗ[A] A => g x) h

section Scalar

variable {R : Type u} [CommRing R]

/-- The determinant of the scalar matrix `c · 1_r` is `c ^ r`. -/
theorem det_scalarUnit (r : ℕ) (c : Rˣ) :
    Matrix.GeneralLinearGroup.det (scalarUnit r c) = c ^ r :=
  Units.ext (by
    show (Matrix.scalar (Fin r) (c : R)).det = ((c ^ r : Rˣ) : R)
    simp [Matrix.det_diagonal])

/-- The entries of the product of the scalar matrix `c · 1_r` and a matrix. -/
theorem scalarUnit_mul_apply (r : ℕ) (c : Rˣ) (U : GL (Fin r) R) (i j : Fin r) :
    ((scalarUnit r c * U : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) i j =
      (c : R) * (U : Matrix (Fin r) (Fin r) R) i j := by
  show (Matrix.scalar (Fin r) (c : R) * (U : Matrix (Fin r) (Fin r) R)) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]

end Scalar

end BasedChainComplex

namespace AlgebraicKTheory

/-- The determinant of the class of the scalar matrix `u · 1_r` over a commutative ring is the
class of `u^r`. -/
theorem ReducedK₁.det_scalarClass {S : Type u} [CommRing S] (r : ℕ) (u : Sˣ) :
    ReducedK₁.det S (QuotientGroup.mk (BasedChainComplex.scalarClass r u)) =
      QuotientGroup.mk (u ^ r) := by
  show (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
    (Units.map (Matrix.scalar (Fin r) : S →+* Matrix (Fin r) (Fin r) S).toMonoidHom u)) :
      Sˣ ⧸ Subgroup.zpowers (-1 : Sˣ)) = QuotientGroup.mk (u ^ r)
  refine congrArg _ (Units.ext ?_)
  simp [Matrix.det_diagonal]

end AlgebraicKTheory
