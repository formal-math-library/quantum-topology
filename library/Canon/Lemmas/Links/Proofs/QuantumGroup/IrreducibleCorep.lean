import Canon.Lemmas.Links.Proofs.FreeOrthogonal.SpinRep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.FusionCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Recognition
import Canon.Published.CompactQuantumGroup.Pushforward
import Canon.Published.FreeOrthogonal.IrreducibleCorep

/-!
# The irreducible corepresentations of the free orthogonal quantum groups in two versions

The irreducible corepresentations of the free orthogonal quantum group `O⁺(F)` are labelled by the
natural numbers. The `k`-th one is the restriction of the `k`-th tensor power of the fundamental
corepresentation to the tensors that are killed by all contractions of neighbouring factors.

* `Published.FreeOrthogonal.irreducibleCorep F k` is defined for the matrix `F`.
* `FreeOrth.spinCorep` is defined for a quantum group whose fundamental matrix has the
  Temperley–Lieb operators of a `FreeOrth.CupData` as intertwiners between its tensor powers.
* `FreeOrth.fusionCorep` is the same family, except that its first two members are the trivial and
  the fundamental corepresentation themselves.

Each version rests on a choice of an orthonormal basis of the space of these tensors, so they agree
up to a unitary isomorphism.

## Main results

* `Published.Links.IrreducibleCorep.exists_spinCorep_iso`,
  `Published.Links.IrreducibleCorep.nonempty_fusionCorep_iso`: the versions agree for `O⁺(F)`.
* `Published.Links.IrreducibleCorep.exists_morphism`: any other quantum group to which the second
  and the third version apply receives a morphism from a free orthogonal quantum group.
* `Published.Links.IrreducibleCorep.exists_spinCorep_iso_mapCorep`,
  `Published.Links.IrreducibleCorep.nonempty_fusionCorep_iso_mapCorep`: its corepresentations are
  the push-forwards of the first version along this morphism.
-/

noncomputable section

namespace Published.Links.IrreducibleCorep

open FreeOrth Published.FreeOrthogonal Matrix CompactMatrixQuantumGroup CategoryTheory

universe u

open scoped TensorProduct

variable {n k : ℕ}

/-- The compressions of a matrix along two isometries onto the same subspace differ by a unitary. -/
theorem mem_intertwiners_spinRep {A : Type*} [Ring A] [Algebra ℂ A] {D : CupData n}
    {F : Matrix (Fin n) (Fin n) ℂ} {U : Matrix (Fin (irreducibleDim F k)) (Fin (spinDim D k)) ℂ}
    (hU : U * Uᴴ = 1) (h : spinIso D k = irreducibleFrame F k * U)
    (w : Matrix (Fin n) (Fin n) A) :
    U ∈ intertwiners (spinRep D w k) (compress (irreducibleFrame F k) (wordPow w k)) := by
  rw [mem_intertwiners, spinRep, compress, compress, h, conjTranspose_mul, scalarMat_mul,
    scalarMat_mul]
  simp only [← Matrix.mul_assoc]
  rw [← scalarMat_mul, hU, scalarMat_one, Matrix.one_mul]

/-- A unitary that models a cup datum `D` satisfies the relation of the free orthogonal quantum
group of the transpose of the matrix of `D`. -/
theorem mul_transpose {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {D : CupData n} {w : Matrix (Fin n) (Fin n) A} (hw : IsTLModel D w) :
    w * scalarMat A D.matᵀ = scalarMat A D.matᵀ * w.map star := by
  refine mul_transpose_of_fixed D hw.unitary fun i j => ?_
  have h : D.cupVec ∈ intertwiners (wordPow w 0) (wordPow w 2) :=
    hw.le_intertwiners 0 2 (D.cupAt_zero ▸ cupAt_mem_TL D 0)
  rw [mem_intertwiners, wordPow_zero, Matrix.mul_one] at h
  have h1 := congrFun (congrFun h ![i, j]) default
  rw [Matrix.mul_apply, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type] at h1
  simp only [wordPow_two_apply, scalarMat_apply, CupData.cupVec, Matrix.of_apply] at h1
  refine Eq.trans ?_ h1.symm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def]
  rfl

/-- The quotient of two matrices that relate `w` to its conjugate commutes with `w`. -/
theorem mul_inv_mem_intertwiners {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {w : Matrix (Fin n) (Fin n) A} {F : GL (Fin n) ℂ} {E : Matrix (Fin n) (Fin n) ℂ}
    (hF : w * scalarMat A F.val = scalarMat A F.val * w.map star)
    (hE : w * scalarMat A E = scalarMat A E * w.map star) : E * F⁻¹.val ∈ intertwiners w w := by
  have h1 : scalarMat A F.val * scalarMat A F⁻¹.val = 1 := by
    rw [← scalarMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, scalarMat_one]
  have h2 : scalarMat A F⁻¹.val * scalarMat A F.val = 1 := by
    rw [← scalarMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, scalarMat_one]
  have h3 : w.map star = scalarMat A F⁻¹.val * w * scalarMat A F.val := by
    rw [Matrix.mul_assoc, hF, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [mem_intertwiners, scalarMat_mul, ← Matrix.mul_assoc, hE, h3]
  simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_one]

/-- A matrix that commutes with a model of a cup datum is a scalar. -/
theorem exists_eq_smul_one {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {D : CupData n} {w : Matrix (Fin n) (Fin n) A} (hw : IsTLModel D w)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T ∈ intertwiners w w) : ∃ z : ℂ, T = z • 1 := by
  let e := Equiv.funUnique (Fin 1) (Fin n)
  have h1 : T.submatrix e e ∈ intertwiners (wordPow w 1) (wordPow w 1) := by
    have h := submatrix_mem_intertwiners e e hT
    rwa [show w.submatrix e e = wordPow w 1 from
      Matrix.ext fun i j => (wordPow_one_apply w i j).symm] at h
  obtain ⟨z, hz⟩ := spinIso_TL_spinIso (hw.intertwiners_le 1 1 h1)
  have h2 := congrArg (fun M => spinIso D 1 * M * (spinIso D 1)ᴴ) hz
  have h3 := spinProj_eq_one D (k := 1) (by omega)
  simp only [← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul] at h2
  rw [Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  refine ⟨z, Matrix.ext fun i j => ?_⟩
  have h4 := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [Matrix.one_apply] using h4

/-- If the fundamental matrix of the free orthogonal quantum group `O⁺(F)` models a cup datum, then
the transpose of the matrix of the datum is a multiple of `F`. -/
theorem exists_transpose_eq_smul {F : GL (Fin n) ℂ} {D : CupData n}
    (hM : IsTLModel D (freeOrthogonal F).fund) : ∃ z : ℂ, z ≠ 0 ∧ D.matᵀ = z • F.val := by
  obtain ⟨z, hz⟩ := exists_eq_smul_one hM
    (mul_inv_mem_intertwiners (freeOrthogonal_fund_mul_scalar F) (mul_transpose hM))
  have h : D.matᵀ = z • F.val := by
    rw [← Matrix.mul_one D.matᵀ, ← Units.val_one, ← inv_mul_cancel F, Units.val_mul,
      ← Matrix.mul_assoc, hz, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨z, fun h0 => ?_, h⟩
  have h1 := D.trace_transpose_mat
  rw [h, h0, zero_smul, Matrix.mul_zero, Matrix.trace_zero] at h1
  exact zero_ne_one h1

/-- The matrix of the irreducible corepresentation is the compression of the tensor power. -/
theorem irreducibleCorep_mat (F : GL (Fin n) ℂ) (k : ℕ) :
    (irreducibleCorep F k).mat =
      compress (irreducibleFrame F.val k) (wordPow (freeOrthogonal F).fund k) :=
  (compress_wordPow _ _).symm

/-- **The irreducible corepresentations of `O⁺(F)`.** The corepresentation `FreeOrth.spinCorep` is
`Published.FreeOrthogonal.irreducibleCorep`, up to a change of the orthonormal basis: there is a
unitary isomorphism between them that respects their embeddings into the tensor power. -/
theorem exists_spinCorep_iso {F : GL (Fin n) ℂ} {D : CupData n}
    (hM : IsTLModel D (freeOrthogonal F).fund) (k : ℕ) :
    ∃ (e : spinCorep hM k ≅ irreducibleCorep F k)
      (U : Matrix (Fin (irreducibleDim F.val k)) (Fin (spinDim D k)) ℂ),
      UnitaryCorep.Hom.matrix e.hom = U ∧ Uᴴ * U = 1 ∧
        spinIso D k = irreducibleFrame F.val k * U := by
  obtain ⟨z, hz, hD⟩ := exists_transpose_eq_smul hM
  obtain ⟨U, h1, h2, h⟩ := SpinRep.exists_spinIso_eq_mul hz
    (by rw [← transpose_smul, ← hD, transpose_transpose]) k
  have hU := mem_intertwiners_spinRep h2 h (freeOrthogonal F).fund
  rw [← irreducibleCorep_mat] at hU
  exact ⟨isoOfUnitary (V := spinCorep hM k) (W := irreducibleCorep F k) U hU h1 h2, U, rfl, h1, h⟩

/-- **The labelled irreducible corepresentations of `O⁺(F)`.** The corepresentation
`FreeOrth.fusionCorep` with the label `k` is isomorphic to
`Published.FreeOrthogonal.irreducibleCorep F k`. -/
theorem nonempty_fusionCorep_iso {F : GL (Fin n) ℂ} {D : CupData n}
    (hM : IsTLModel D (freeOrthogonal F).fund) (k : ℕ) :
    Nonempty (fusionCorep hM k ≅ irreducibleCorep F k) := by
  obtain ⟨e, -⟩ := exists_spinCorep_iso hM k
  exact (FreeOrth.nonempty_fusionCorep_iso hM k).map (· ≪≫ e)

/-! ### Any quantum group with the same intertwiners -/

section General

variable {G : CompactMatrixQuantumGroup.{u} n} {D : CupData n}

/-- A quantum group that models a cup datum receives a morphism from the free orthogonal quantum
group of the transpose of the matrix of the datum. -/
theorem exists_morphism (hM : IsTLModel D G.fund) {F : GL (Fin n) ℂ} (hF : F.val = D.matᵀ) :
    ∃ φ : CompactQuantumGroup.Morphism (freeOrthogonal F) G, ∀ i j,
      φ.toStarAlgHom (fundCoefficient (freeOrthogonal F) i j) = fundCoefficient G i j := by
  set O := freeOrthogonal F
  have hb : ∀ r ∈ FreeOrthogonal.relations F,
      FreeStarAlgebra.eval (fun p : Fin n × Fin n => G.fund p.1 p.2) r = 0 :=
    (FreeOrthogonal.eval_relations_iff F _).2 ⟨hM.unitary, by
      change G.fund * scalarMat G.carrier F.val = scalarMat G.carrier F.val * G.fund.map star
      rw [hF, mul_transpose hM]⟩
  set π : O.carrier →⋆ₐ[ℂ] G.carrier :=
    UniversalCStarAlgebra.lift (FreeOrthogonal.isBoundedRelations F) _ hb
  have hπ : ∀ i j, π (O.fund i j) = G.fund i j := fun i j =>
    UniversalCStarAlgebra.lift_gen _ _ hb (i, j)
  have hmem : ∀ x : O.coefficientAlgebra, π x ∈ G.coefficientAlgebra := fun x =>
    StarAlgebra.adjoin_le (S := G.coefficientAlgebra.comap π) (by
      rintro _ ⟨p, rfl⟩
      change π (O.fund p.1 p.2) ∈ G.coefficientAlgebra
      rw [hπ]
      exact (fundCoefficient G p.1 p.2).2) x.2
  let φ : O.coefficientAlgebra →⋆ₐ[ℂ] G.coefficientAlgebra :=
    (π.comp O.coefficientAlgebra.subtype).codRestrict G.coefficientAlgebra hmem
  have hφ : ∀ i j, φ (fundCoefficient O i j) = fundCoefficient G i j := fun i j =>
    Subtype.ext (hπ i j)
  refine ⟨⟨φ, fun a m b c h => ?_⟩, hφ⟩
  obtain ⟨x, hx, hx'⟩ := exists_coefficientTensor_eq φ (fun i j => by
    simp only [hφ]
    exact G.comul_fund i j) a
  have : x = ∑ i, b i ⊗ₜ c i := coefficientTensor_injective (by
    simp only [hx, map_sum, coefficientTensor_tmul, h])
  rw [this] at hx'
  simp only [map_sum, Algebra.TensorProduct.map_tmul, coefficientTensor_tmul] at hx'
  exact hx'.symm

/-- A product of coefficients of the fundamental corepresentation, as an element of the algebra. -/
theorem coe_prod_fundCoefficient (G : CompactMatrixQuantumGroup.{u} n) (a b : Fin k → Fin n) :
    ((List.ofFn fun l => fundCoefficient G (a l) (b l)).prod : G.carrier) =
      (List.ofFn fun l => G.fund (a l) (b l)).prod := by
  rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
  rfl

/-- The push-forward of the irreducible corepresentation along this morphism. -/
theorem mapCorep_irreducibleCorep_mat {F : GL (Fin n) ℂ}
    {φ : CompactQuantumGroup.Morphism (freeOrthogonal F) G}
    (hφ : ∀ i j, φ.toStarAlgHom (fundCoefficient (freeOrthogonal F) i j) = fundCoefficient G i j)
    (k : ℕ) : (φ.mapCorep (irreducibleCorep F k)).mat =
      compress (irreducibleFrame F.val k) (wordPow G.fund k) := by
  rw [compress_wordPow]
  refine Matrix.ext fun p q => ?_
  have h : CompactQuantumGroup.coefficientMatrix (irreducibleCorep F k) p q =
      ∑ a, ∑ b, (star (irreducibleFrame F.val k a p) * irreducibleFrame F.val k b q) •
        (List.ofFn fun l => fundCoefficient (freeOrthogonal F) (a l) (b l)).prod := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coe_prod_fundCoefficient]
    rfl
  refine (congrArg (fun x => (φ.toStarAlgHom x : G.carrier)) h).trans ?_
  simp only [map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def, hφ,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coe_prod_fundCoefficient]
  rfl

variable (hM : IsTLModel D G.fund) {F : GL (Fin n) ℂ} (hF : F.val = D.matᵀ)
  {φ : CompactQuantumGroup.Morphism (freeOrthogonal F) G}
  (hφ : ∀ i j, φ.toStarAlgHom (fundCoefficient (freeOrthogonal F) i j) = fundCoefficient G i j)

include hF hφ in
/-- **The irreducible corepresentations of a model.** For any quantum group with the intertwiners of
`O⁺(F)` the corepresentation `FreeOrth.spinCorep` is the push-forward of
`Published.FreeOrthogonal.irreducibleCorep F k`, up to a change of the orthonormal basis. -/
theorem exists_spinCorep_iso_mapCorep (k : ℕ) :
    ∃ (e : spinCorep hM k ≅ φ.mapCorep (irreducibleCorep F k))
      (U : Matrix (Fin (irreducibleDim F.val k)) (Fin (spinDim D k)) ℂ),
      UnitaryCorep.Hom.matrix e.hom = U ∧ Uᴴ * U = 1 ∧
        spinIso D k = irreducibleFrame F.val k * U := by
  obtain ⟨U, h1, h2, h⟩ := SpinRep.exists_spinIso_eq_mul (D := D) (F := F.val) one_ne_zero
    (by rw [hF, transpose_transpose, one_smul]) k
  have hU := mem_intertwiners_spinRep h2 h G.fund
  rw [← mapCorep_irreducibleCorep_mat hφ] at hU
  exact ⟨isoOfUnitary (V := spinCorep hM k) (W := φ.mapCorep (irreducibleCorep F k)) U hU h1 h2, U,
    rfl, h1, h⟩

include hF hφ in
/-- **The labelled irreducible corepresentations of a model.** For any quantum group with the
intertwiners of `O⁺(F)` the corepresentation `FreeOrth.fusionCorep` with the label `k` is isomorphic
to the push-forward of `Published.FreeOrthogonal.irreducibleCorep F k`. -/
theorem nonempty_fusionCorep_iso_mapCorep (k : ℕ) :
    Nonempty (fusionCorep hM k ≅ φ.mapCorep (irreducibleCorep F k)) := by
  obtain ⟨e, -⟩ := exists_spinCorep_iso_mapCorep hM hF hφ k
  exact (FreeOrth.nonempty_fusionCorep_iso hM k).map (· ≪≫ e)

end General

end Published.Links.IrreducibleCorep
