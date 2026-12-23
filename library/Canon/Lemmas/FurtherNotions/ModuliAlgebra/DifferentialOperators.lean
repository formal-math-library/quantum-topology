/-
The quantum differential operators on GL_N and the moduli algebra of the punctured torus.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlBraiding
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Vertex
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Quantum differential operators on `GL_N` and the punctured torus

* `FurtherNotions.ModuliAlgebra.entryMatrix`: the entries of a matrix in a basis.
* `FurtherNotions.ModuliAlgebra.isLoopPair`: the loops of the punctured torus on the vector
  representation of `GL_N` have the relations of quantum differential operators.
* `FurtherNotions.ModuliAlgebra.exists_algHom_differentialOperators`: the homomorphism.
-/

open QuantumGroup ChainFactorization ChainFactorization.ModuliGenerators TensorProduct Matrix
open FurtherTheory.CharacterVariety ShortProofs QuantumGroup.QuiverFrobenius
open scoped Kronecker

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section Entries

variable {ι κ M N A : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Ring A] [Algebra ℂ A]
  (b : Module.Basis ι ℂ M) (c : Module.Basis κ ℂ N)

/-- The entries in a basis of a matrix with values in an algebra. -/
def entryMatrix : Module.End ℂ M ⊗[ℂ] A →ₐ[ℂ] Matrix ι ι A :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId ℂ A).mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toAlgHom)
    (Matrix.scalarAlgHom ι ℂ) fun f a => by
      ext i j
      simp [Algebra.commutes, Algebra.ofId_apply]

/-- The entries of a pure tensor `f ⊗ a` are the entries of `f` times `a`. -/
theorem entryMatrix_tmul (f : Module.End ℂ M) (a : A) :
    entryMatrix b (f ⊗ₜ[ℂ] a) = (LinearMap.toMatrix b b f).map fun c => algebraMap ℂ A c * a := by
  ext i j
  simp [entryMatrix, Algebra.ofId_apply, LinearMap.toMatrixAlgEquiv]

/-- The entries of a matrix on the left factor of a tensor product are those of its Kronecker
product with the identity matrix. -/
theorem entryMatrix_leftFactor (m : Module.End ℂ M ⊗[ℂ] A) :
    entryMatrix (b.tensorProduct c) (leftFactor N m) =
      entryMatrix b m ⊗ₖ (1 : Matrix κ κ A) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f a =>
    have h : leftFactor N (f ⊗ₜ[ℂ] a) = TensorProduct.map f LinearMap.id ⊗ₜ[ℂ] a :=
      Algebra.TensorProduct.map_tmul _ _ _ _
    rw [h, entryMatrix_tmul, TensorProduct.toMatrix_map, entryMatrix_tmul, LinearMap.toMatrix_id]
    ext x y
    by_cases h : x.2 = y.2 <;> simp [Matrix.one_apply, h]
  | add x y hx hy => simp [hx, hy, add_kronecker]

/-- The entries of a matrix on the right factor of a tensor product are those of the Kronecker
product of the identity matrix with it. -/
theorem entryMatrix_rightFactor (m : Module.End ℂ N ⊗[ℂ] A) :
    entryMatrix (b.tensorProduct c) (rightFactor M m) =
      (1 : Matrix ι ι A) ⊗ₖ entryMatrix c m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f a =>
    have h : rightFactor M (f ⊗ₜ[ℂ] a) = TensorProduct.map LinearMap.id f ⊗ₜ[ℂ] a :=
      Algebra.TensorProduct.map_tmul _ _ _ _
    rw [h, entryMatrix_tmul, TensorProduct.toMatrix_map, entryMatrix_tmul, LinearMap.toMatrix_id]
    ext x y
    by_cases h : x.1 = y.1 <;> simp [Matrix.one_apply, h]
  | add x y hx hy => simp [hx, hy, kronecker_add]

end Entries

variable (N : ℕ) (q : ℂˣ)

/-- The basis `e_(N - 1), …, e_0` of the vector representation. -/
def revBasis : Module.Basis (Fin N) ℂ (glVector N q).obj.V :=
  (Pi.basisFun ℂ (Fin N)).reindex Fin.revPerm

/-- The basis in reversed order consists of the basis vectors with reversed numbers. -/
theorem revBasis_apply (a : Fin N) : revBasis N q a = basisVec q a.rev := by
  simp [revBasis]

/-- The basis of the square of the vector representation. -/
abbrev squareBasis : Module.Basis (Fin N × Fin N) ℂ
    ((glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V) :=
  (revBasis N q).tensorProduct (revBasis N q)

/-- In the basis of the square in reversed order the R-matrix of the vector representation is
`glRMatrix` at the inverse parameter with the two factors exchanged. -/
theorem toMatrix_rMatrix : LinearMap.toMatrix (squareBasis N q) (squareBasis N q)
    (rMatrix (glData N q) (glVector N q) (glVector N q)) =
      (glRMatrix q⁻¹ N).submatrix Prod.swap Prod.swap := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, revBasis_apply, revBasis_apply,
    rMatrix_glVector, ← revBasis_apply, ← revBasis_apply, ← Module.Basis.tensorProduct_apply,
    ← Module.Basis.tensorProduct_apply, map_add, map_smul, map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self]
  simp only [glRMatrix_apply_eq, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    glRDiag, glROff, Matrix.submatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq, smul_eq_mul,
    Fin.rev_inj, Fin.rev_lt_rev, inv_inv, Units.val_inv_eq_inv_val, mul_ite, mul_one, mul_zero]
  grind

/-- In the basis of the square in reversed order the R-matrix with exchanged factors is `glRMatrix`
at the inverse parameter. -/
theorem toMatrix_rMatrixOp : LinearMap.toMatrix (squareBasis N q) (squareBasis N q)
    (rMatrixOp (glData N q) (glVector N q) (glVector N q)) = glRMatrix q⁻¹ N := by
  have h := toMatrix_rMatrix N q
  ext ⟨i, j⟩ ⟨k, l⟩
  have h1 := congrFun (congrFun h (j, i)) (l, k)
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply] at h1
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
  refine Eq.trans ?_ h1
  have hc : ∀ t : (glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V,
      (squareBasis N q).repr (TensorProduct.comm ℂ _ _ t) (i, j) =
        (squareBasis N q).repr t (j, i) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  exact hc _

/-- The matrix in the basis `e_(N - 1), …, e_0` of a loop of the punctured torus on the vector
representation. -/
def vectorMatrix (l : SurfaceLoop 1) :
    Matrix (Fin N) (Fin N) (moduliAlgebra (glData N q) 1) :=
  entryMatrix (revBasis N q) (loopMatrix (glData N q) 1 l (glVector N q))

/-- The matrix of the inverse of a loop is a right inverse of the matrix of the loop. -/
theorem vectorMatrix_mul_inv (l : SurfaceLoop 1) :
    vectorMatrix N q l * vectorMatrix N q l.inv = 1 :=
  (map_mul (entryMatrix (revBasis N q)) _ _).symm.trans
    ((congrArg (entryMatrix (revBasis N q)) (loopMatrix_mul_loopMatrix_inv l _)).trans
      (entryMatrix (revBasis N q)).map_one)

/-- The equations of quantum differential operators for elements of a group. -/
theorem group_equations {H : Type*} [Group H] {r s a₁ b₁ a₂ b₂ : H}
    (ha : SemiconjBy a₁ (r * a₂ * r⁻¹) (s⁻¹ * a₂ * s))
    (hb : SemiconjBy b₁ (r * b₂ * r⁻¹) (s⁻¹ * b₂ * s))
    (h : SemiconjBy a₁ (r * b₂ * r⁻¹) (r * b₂ * s)) :
    r⁻¹ * b₁⁻¹ * s⁻¹ * b₂⁻¹ = b₂⁻¹ * r⁻¹ * b₁⁻¹ * s⁻¹ ∧
      r⁻¹ * a₁⁻¹ * s⁻¹ * a₂⁻¹ = a₂⁻¹ * r⁻¹ * a₁⁻¹ * s⁻¹ ∧
      r⁻¹ * a₁⁻¹ * s⁻¹ * b₂⁻¹ = b₂⁻¹ * r⁻¹ * a₁⁻¹ * r := by
  have key : ∀ {x₁ x₂ : H}, SemiconjBy x₁ (r * x₂ * r⁻¹) (s⁻¹ * x₂ * s) →
      r⁻¹ * x₁⁻¹ * s⁻¹ * x₂⁻¹ = x₂⁻¹ * r⁻¹ * x₁⁻¹ * s⁻¹ := fun {x₁ x₂} h => by
    have h1 := congrArg (fun z => (s * z * r)⁻¹) h.eq
    simpa [mul_assoc] using h1.symm
  refine ⟨key hb, key ha, ?_⟩
  have h1 := congrArg (fun z => (r⁻¹ * z * r)⁻¹) h.eq
  simpa [mul_assoc] using h1.symm

/-- The R-matrices with values in the moduli algebra, in the basis `e_(N - 1), …, e_0`. -/
theorem entryMatrix_rUnit :
    entryMatrix (squareBasis N q)
        (rUnit (g := 1) (glData N q) (glVector N q) (glVector N q)).val = rMat21 q⁻¹ N ∧
      entryMatrix (squareBasis N q)
        (rOpUnit (g := 1) (glData N q) (glVector N q) (glVector N q)).val = rMat q⁻¹ N := by
  have h : ∀ f : Module.End ℂ ((glVector N q).obj.V ⊗[ℂ] (glVector N q).obj.V),
      entryMatrix (squareBasis N q) (f ⊗ₜ[ℂ] (1 : moduliAlgebra (glData N q) 1)) =
        (LinearMap.toMatrix (squareBasis N q) (squareBasis N q) f).map (algebraMap ℂ _) :=
    fun f => (entryMatrix_tmul _ f 1).trans (by simp)
  constructor
  · exact (h _).trans (by rw [toMatrix_rMatrix]; rfl)
  · exact (h _).trans (by rw [toMatrix_rMatrixOp])

/-- **The relations of quantum differential operators** for the loops of the punctured torus. -/
theorem isLoopPair : IsLoopPair q (vectorMatrix N q (.bInv 0)) (vectorMatrix N q (.aInv 0)) := by
  let V := glVector N q
  let D := glData N q
  let Φ := entryMatrix (A := moduliAlgebra D 1) (squareBasis N q)
  obtain ⟨hbb, haa, hab⟩ := group_equations (r := rUnit (g := 1) D V V) (s := rOpUnit D V V)
    (a₁ := leftUnit D V V (matrixUnit D (.a 0) V)) (b₁ := leftUnit D V V (matrixUnit D (.b 0) V))
    (a₂ := rightUnit D V V (matrixUnit D (.a 0) V)) (b₂ := rightUnit D V V (matrixUnit D (.b 0) V))
    (SemiconjBy.units_of_val (loopMatrix_reflection_left D V V _ ⟨0, Or.inl rfl⟩))
    (SemiconjBy.units_of_val (loopMatrix_reflection_left D V V _ ⟨0, Or.inr rfl⟩))
    (SemiconjBy.units_of_val (handle_semiconjBy D V V 0).2)
  have hinv : ∀ (u : (Module.End ℂ (V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D 1)ˣ)
      {M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) (moduliAlgebra D 1)}, Φ u.val = M →
      M * M' = 1 → Φ u⁻¹.val = M' := fun u M M' h h' =>
    left_inv_eq_right_inv (h ▸ (map_mul Φ _ _).symm.trans
      ((congrArg Φ u.inv_mul).trans Φ.map_one)) h'
  have hr : Φ (rUnit (g := 1) D V V)⁻¹.val = rMat21 q N :=
    hinv _ (entryMatrix_rUnit N q).1 (by simpa using rMat21_mul_inv (B := moduliAlgebra D 1) q⁻¹ N)
  have hs : Φ (rOpUnit (g := 1) D V V)⁻¹.val = rMat q N :=
    hinv _ (entryMatrix_rUnit N q).2 (by simpa using rMat_mul_inv (B := moduliAlgebra D 1) q⁻¹ N)
  have h1 : ∀ l, Φ (leftUnit D V V (matrixUnit D l V))⁻¹.val = vectorMatrix N q l.inv ⊗ₖ 1 :=
    fun l => entryMatrix_leftFactor _ _ _
  have h2 : ∀ l, Φ (rightUnit D V V (matrixUnit D l V))⁻¹.val = 1 ⊗ₖ vectorMatrix N q l.inv :=
    fun l => entryMatrix_rightFactor _ _ _
  have key : ∀ {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ :
      (Module.End ℂ (V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D 1)ˣ}
      {M₁ M₂ M₃ M₄ N₁ N₂ N₃ N₄ : Matrix (Fin N × Fin N) (Fin N × Fin N) (moduliAlgebra D 1)},
      u₁ * u₂ * u₃ * u₄ = v₁ * v₂ * v₃ * v₄ → Φ u₁.val = M₁ → Φ u₂.val = M₂ → Φ u₃.val = M₃ →
        Φ u₄.val = M₄ → Φ v₁.val = N₁ → Φ v₂.val = N₂ → Φ v₃.val = N₃ → Φ v₄.val = N₄ →
          M₁ * M₂ * M₃ * M₄ = N₁ * N₂ * N₃ * N₄ := by
    rintro u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ M₁ M₂ M₃ M₄ N₁ N₂ N₃ N₄ h rfl rfl rfl rfl rfl rfl rfl rfl
    simpa only [Units.val_mul, map_mul] using congrArg (fun u => Φ u.val) h
  exact ⟨key hbb hr (h1 _) hs (h2 _) (h2 _) hr (h1 _) hs,
    key haa hr (h1 _) hs (h2 _) (h2 _) hr (h1 _) hs,
    key hab hr (h1 _) hs (h2 _) (h2 _) hr (h1 _) (entryMatrix_rUnit N q).1⟩

open SourceTargetQuiver in
/-- **Quantum differential operators act through the loops of the punctured torus.** -/
theorem exists_algHom_differentialOperators :
    ∃ φ : LocalizedQuantumQuiverAlgebra q oneLoop (fun _ => N) →ₐ[ℂ] moduliAlgebra (glData N q) 1,
      (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)).map φ =
          vectorMatrix N q (.bInv 0) ∧
        (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)).map φ =
          vectorMatrix N q (.aInv 0) := by
  let G : oneLoop.MatrixFamily (fun _ => N) (moduliAlgebra (glData N q) 1)
    | .inl _ => vectorMatrix N q (.bInv 0)
    | .inr _ => vectorMatrix N q (.aInv 0)
  have h : IsLocalizedFamily q G (fun _ => vectorMatrix N q (.b 0))
      (fun _ => vectorMatrix N q (.a 0)) :=
    { loop := fun e he => isLoopPair N q
      edge := fun e he => absurd rfl he
      braid := fun x y hxy => by
        rcases x with x | x <;> rcases y with y | y <;> exact absurd (Subsingleton.elim x y) hxy.ne
      source_mul := fun e => by
        rw [sourceFactor, dif_pos rfl]
        exact vectorMatrix_mul_inv N q (.bInv 0)
      mul_source := fun e => by
        rw [sourceFactor, dif_pos rfl]
        exact vectorMatrix_mul_inv N q (.b 0)
      target_mul := fun e => by
        rw [targetFactor, dif_pos rfl]
        exact vectorMatrix_mul_inv N q (.aInv 0)
      mul_target := fun e => by
        rw [targetFactor, dif_pos rfl]
        exact vectorMatrix_mul_inv N q (.a 0) }
  exact ⟨localizedLift _ _ _ h, Matrix.ext fun i j => localizedLift_gen _ h (.inl 0) i j,
    Matrix.ext fun i j => localizedLift_gen _ h (.inr 0) i j⟩

end FurtherNotions.ModuliAlgebra

end
