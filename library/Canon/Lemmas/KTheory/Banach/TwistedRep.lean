/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Induction
import Canon.Lemmas.KTheory.Banach.Tensor
import Canon.Lemmas.KTheory.Banach.TwistProjection
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Equivariant `K_0` of a matrix algebra with a projective action

Let `q : E → H` be a surjection of compact groups and `W` a matrix representation of `E` in
which the kernel acts by scalars `χ`, so that `H` acts on the matrix algebra by conjugation.  An
idempotent matrix over the matrix algebra with a representation of `H` gives one over `ℂ` with
the tensor product representation of `E`.  This is an isomorphism from the equivariant `K_0` of
the matrix algebra onto the twisted classes in the representation ring of `E`: each twisted
representation occurs in the tensor product of `W` with a representation of `H`.

## Main results

* `KTheory.collapseHom`: the homomorphism.
* `KTheory.collapseHom_injective` and `KTheory.range_collapseHom`: the isomorphism.
-/

open Matrix
open scoped Kronecker

namespace KTheory

variable {E H : Type*} [Group E] [Group H] {δ : Type} [Fintype δ] [DecidableEq δ]
  {q : E →* H} {χ : E → ℂ} {W : E →* Matrix δ δ ℂ}
  {σ : H →* (Matrix δ δ ℂ →ₐ[ℂ] Matrix δ δ ℂ)}
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

section Entries

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq δ] [Fintype ι] [Fintype μ] in
/-- Flattening block matrices is multiplicative. -/
theorem comp_mul (u : Matrix ι κ (Matrix δ δ ℂ)) (v : Matrix κ μ (Matrix δ δ ℂ)) :
    comp ι μ δ δ ℂ (u * v) = comp ι κ δ δ ℂ u * comp κ μ δ δ ℂ v := by
  ext x y
  simp [comp_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [Fintype ι] [Fintype δ] in
/-- Flattening the identity gives the identity. -/
theorem comp_one : comp ι ι δ δ ℂ (1 : Matrix ι ι (Matrix δ δ ℂ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [comp_apply, Matrix.one_apply]
  · simp [comp_apply, hij]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
/-- Flattening a complex matrix gives its tensor product with the identity. -/
theorem comp_map_algebraMap (M : Matrix ι κ ℂ) :
    comp ι κ δ δ ℂ (M.map (algebraMap ℂ (Matrix δ δ ℂ))) = M ⊗ₖ (1 : Matrix δ δ ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [comp_apply, Algebra.algebraMap_eq_smul_one]

omit [DecidableEq κ] in
/-- Flattening a matrix transformed by the conjugation by `W`. -/
theorem comp_map_conj (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (e : E)
    (u : Matrix ι κ (Matrix δ δ ℂ)) [DecidableEq κ] :
    comp ι κ δ δ ℂ (u.map (σ (q e))) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ W e) * comp ι κ δ δ ℂ u * ((1 : Matrix κ κ ℂ) ⊗ₖ W e⁻¹) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [comp_apply, hσ, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
    mul_ite]

end Entries

/-- The tensor product of a representation with a twisted one is twisted. -/
theorem IsTwisted.tensorRep (hW : IsTwisted q χ W) (ρ : H →* Matrix ι ι ℂ) :
    IsTwisted q χ (KTheory.tensorRep (ρ.comp q) W) := fun k hk => by
  rw [tensorRep_apply, MonoidHom.comp_apply, hk, _root_.map_one, hW k hk, Matrix.kronecker_smul,
    Matrix.one_kronecker_one]

section Intertwiners

variable (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hsurj : Function.Surjective q)

include hσ hsurj in
/-- The intertwiners over the matrix algebra are the intertwiners of the tensor products. -/
theorem intertwines_comp_iff (π : H →* Matrix κ κ ℂ) (ρ : H →* Matrix ι ι ℂ)
    (u : Matrix κ ι (Matrix δ δ ℂ)) :
    Intertwines σ π ρ u ↔
      ∀ e, tensorRep (π.comp q) W e * comp κ ι δ δ ℂ u =
        comp κ ι δ δ ℂ u * tensorRep (ρ.comp q) W e := by
  have hW : ∀ e, ((1 : Matrix ι ι ℂ) ⊗ₖ W e⁻¹) * ((1 : Matrix ι ι ℂ) ⊗ₖ W e) = 1 := fun e => by
    rw [← Matrix.mul_kronecker_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hW' : ∀ e, ((1 : Matrix ι ι ℂ) ⊗ₖ W e) * ((1 : Matrix ι ι ℂ) ⊗ₖ W e⁻¹) = 1 := fun e => by
    rw [← Matrix.mul_kronecker_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hπ : ∀ e, tensorRep (π.comp q) W e =
      (π (q e) ⊗ₖ (1 : Matrix δ δ ℂ)) * ((1 : Matrix κ κ ℂ) ⊗ₖ W e) := fun e => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, tensorRep_apply,
      MonoidHom.comp_apply]
  have hρ : ∀ e, tensorRep (ρ.comp q) W e =
      (ρ (q e) ⊗ₖ (1 : Matrix δ δ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ W e) := fun e => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, tensorRep_apply,
      MonoidHom.comp_apply]
  have key : ∀ e, ((π (q e)).map (algebraMap ℂ (Matrix δ δ ℂ)) * u.map (σ (q e)) =
      u * (ρ (q e)).map (algebraMap ℂ (Matrix δ δ ℂ))) ↔
      tensorRep (π.comp q) W e * comp κ ι δ δ ℂ u =
        comp κ ι δ δ ℂ u * tensorRep (ρ.comp q) W e := by
    intro e
    rw [← (comp κ ι δ δ ℂ).injective.eq_iff, comp_mul, comp_mul, comp_map_conj hσ,
      comp_map_algebraMap, comp_map_algebraMap, hπ, hρ]
    constructor
    · intro h
      rw [← Matrix.mul_assoc _ (ρ (q e) ⊗ₖ 1), ← h]
      simp only [Matrix.mul_assoc]
      rw [hW, Matrix.mul_one]
    · intro h
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc, hW',
        Matrix.mul_one]
  exact ⟨fun h e => (key e).1 (h (q e)), fun h g => by
    obtain ⟨e, rfl⟩ := hsurj g
    exact (key e).2 (h e)⟩

omit [DecidableEq ι] [DecidableEq δ] in
/-- The flattening of an idempotent is idempotent. -/
theorem isIdempotentElem_comp {e : Matrix ι ι (Matrix δ δ ℂ)} (he : IsIdempotentElem e) :
    IsIdempotentElem (comp ι ι δ δ ℂ e) := by
  rw [IsIdempotentElem, ← comp_mul, he.eq]

include hσ hsurj in
/-- The flattening of a fixed matrix is fixed by the tensor product representation. -/
theorem intertwines_comp {π : H →* Matrix κ κ ℂ} {ρ : H →* Matrix ι ι ℂ}
    {u : Matrix κ ι (Matrix δ δ ℂ)} (hu : Intertwines σ π ρ u) :
    Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (π.comp q) W) (tensorRep (ρ.comp q) W)
      (comp κ ι δ δ ℂ u) :=
  intertwines_trivial_iff.2 ((intertwines_comp_iff hσ hsurj π ρ u).1 hu)

include hσ hsurj in
/-- Equivalence over the matrix algebra is equivalence of the flattened idempotents. -/
theorem idemEquiv_comp_iff (π : H →* Matrix κ κ ℂ) (ρ : H →* Matrix ι ι ℂ)
    (e : Matrix ι ι (Matrix δ δ ℂ)) (f : Matrix κ κ (Matrix δ δ ℂ)) :
    IdemEquiv σ ρ e π f ↔
      IdemEquiv (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (ρ.comp q) W) (comp ι ι δ δ ℂ e)
        (tensorRep (π.comp q) W)
        (comp κ κ δ δ ℂ f) := by
  constructor
  · rintro ⟨u, v, h₁, h₂, h₃, h₄⟩
    exact ⟨_, _, by rw [← comp_mul, h₁], by rw [← comp_mul, h₂], intertwines_comp hσ hsurj h₃,
      intertwines_comp hσ hsurj h₄⟩
  · rintro ⟨u, v, h₁, h₂, h₃, h₄⟩
    refine ⟨(comp κ ι δ δ ℂ).symm u, (comp ι κ δ δ ℂ).symm v, ?_, ?_, ?_, ?_⟩
    · apply (comp ι ι δ δ ℂ).injective
      rw [comp_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₁]
    · apply (comp κ κ δ δ ℂ).injective
      rw [comp_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₂]
    · refine (intertwines_comp_iff hσ hsurj _ _ _).2 fun g => ?_
      rw [Equiv.apply_symm_apply]
      exact intertwines_trivial_iff.1 h₃ g
    · refine (intertwines_comp_iff hσ hsurj _ _ _).2 fun g => ?_
      rw [Equiv.apply_symm_apply]
      exact intertwines_trivial_iff.1 h₄ g

omit [DecidableEq ι] [DecidableEq κ] [Fintype δ] [DecidableEq δ] [Fintype ι] [Fintype κ] in
/-- Flattening a block diagonal idempotent gives, up to renaming, the block diagonal matrix of
the flattened ones. -/
theorem comp_fromBlocks (e : Matrix ι ι (Matrix δ δ ℂ)) (f : Matrix κ κ (Matrix δ δ ℂ)) :
    (comp (ι ⊕ κ) (ι ⊕ κ) δ δ ℂ (fromBlocks e 0 0 f)).submatrix
      (Equiv.sumProdDistrib ι κ δ).symm (Equiv.sumProdDistrib ι κ δ).symm =
    fromBlocks (comp ι ι δ δ ℂ e) 0 0 (comp κ κ δ δ ℂ f) := by
  ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp [comp_apply]

include hσ hsurj in
/-- The flattened block sum is equivalent to the block sum of the flattened idempotents. -/
theorem idemEquiv_comp_fromBlocks {ρ : H →* Matrix ι ι ℂ} {π : H →* Matrix κ κ ℂ}
    {e : Matrix ι ι (Matrix δ δ ℂ)} {f : Matrix κ κ (Matrix δ δ ℂ)} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (heq : Intertwines σ ρ ρ e) (hfq : Intertwines σ π π f) :
    IdemEquiv (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep ((blockRep ρ π).comp q) W)
      (comp (ι ⊕ κ) (ι ⊕ κ) δ δ ℂ (fromBlocks e 0 0 f))
      (blockRep (tensorRep (ρ.comp q) W) (tensorRep (π.comp q) W))
      (fromBlocks (comp ι ι δ δ ℂ e) 0 0 (comp κ κ δ δ ℂ f)) := by
  have hrep : ∀ g, blockRep (tensorRep (ρ.comp q) W) (tensorRep (π.comp q) W) g =
      (tensorRep ((blockRep ρ π).comp q) W g).submatrix (Equiv.sumProdDistrib ι κ δ).symm
        (Equiv.sumProdDistrib ι κ δ).symm := fun g => by
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp
  rw [← comp_fromBlocks e f, funext hrep]
  exact idemEquiv_submatrix _ (isIdempotentElem_comp (isIdempotentElem_fromBlocks he hf))
    (intertwines_comp hσ hsurj (heq.fromBlocks intertwines_zero intertwines_zero hfq))

end Intertwiners

section Hom

variable [TopologicalSpace E] [TopologicalSpace H]
  (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hsurj : Function.Surjective q)
  (hX : IsTwistedExtension χ W q)

omit [DecidableEq ι] in
/-- The tensor product representation is continuous. -/
theorem IsTwistedExtension.continuous_tensorRep [DecidableEq ι] (hX : IsTwistedExtension χ W q)
    {ρ : H →* Matrix ι ι ℂ} (hρ : Continuous ρ) : Continuous (tensorRep (ρ.comp q) W) :=
  KTheory.continuous_tensorRep (hρ.comp hX.continuous_proj) hX.continuous_rep

/-- The homomorphism from the equivariant `K_0` of the matrix algebra to the representation
ring of `E` that flattens idempotent matrices. -/
noncomputable def collapseHom :
    equivariantK0 σ →+ equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.lift
    (fun P => idemClass (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (P.rep.comp q) W)
      (hX.continuous_tensorRep P.continuous_rep) (comp _ _ δ δ ℂ P.matrix)
      (isIdempotentElem_comp P.isIdempotentElem) (intertwines_comp hσ hsurj P.equivariant))
    (fun P Q h => idemClass_congr _ _ _ _ _ _ ((idemEquiv_comp_iff hσ hsurj _ _ _ _).1 h))
    (fun P Q => by
      rw [← idemClass_fromBlocks]
      refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.trans
        (isIdempotentElem_comp (P.sum Q).isIdempotentElem)
        (isIdempotentElem_fromBlocks (isIdempotentElem_comp P.isIdempotentElem)
          (isIdempotentElem_comp Q.isIdempotentElem))
        ((idemEquiv_comp_iff hσ hsurj _ _ _ _).1 ?_)
        (idemEquiv_comp_fromBlocks hσ hsurj P.isIdempotentElem Q.isIdempotentElem P.equivariant
          Q.equivariant))
      exact (idemEquiv_submatrix finSumFinEquiv.symm
        (isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem)
        (Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero
          Q.equivariant)).symm)

/-- The value of the homomorphism on the class of an equivariant idempotent. -/
theorem collapseHom_of (P : EquivariantIdempotent σ) :
    collapseHom hσ hsurj hX (equivariantK0.of P) =
      idemClass (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (P.rep.comp q) W)
        (hX.continuous_tensorRep P.continuous_rep) (comp _ _ δ δ ℂ P.matrix)
        (isIdempotentElem_comp P.isIdempotentElem) (intertwines_comp hσ hsurj P.equivariant) :=
  equivariantK0.lift_of _ _ _ P

/-- The value of the homomorphism on the class of an idempotent matrix. -/
theorem collapseHom_idemClass {ρ : H →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι (Matrix δ δ ℂ)} (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) :
    collapseHom hσ hsurj hX (idemClass σ ρ hρ e he heq) =
      idemClass (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (tensorRep (ρ.comp q) W) (hX.continuous_tensorRep hρ)
        (comp ι ι δ δ ℂ e) (isIdempotentElem_comp he) (intertwines_comp hσ hsurj heq) :=
  (equivariantK0.lift_of _ _ _ _).trans (idemClass_congr _ _ _ _ _ _
    ((idemEquiv_comp_iff hσ hsurj _ _ _ _).1 (idemEquiv_numbered σ hρ he heq).symm))

variable (q χ) in
/-- The subgroup of the representation ring of `E` generated by the twisted representations. -/
noncomputable def twistedClasses : AddSubgroup (equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) :=
  AddSubgroup.closure {x | ∃ (r : ℕ) (θ : E →* Matrix (Fin r) (Fin r) ℂ) (hθ : Continuous θ),
    IsTwisted q χ θ ∧ x = idemClass (1 : E →* (ℂ →ₐ[ℂ] ℂ)) θ hθ 1 IsIdempotentElem.one
      intertwines_one}

omit [TopologicalSpace H] in
/-- A fixed idempotent of a twisted representation has a twisted class. -/
theorem idemClass_mem_twistedClasses {θ : E →* Matrix μ μ ℂ} (hθ : Continuous θ)
    (htw : IsTwisted q χ θ) {s : Matrix μ μ ℂ} (hs : IsIdempotentElem s)
    (hsq : Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) θ θ s) :
    idemClass (1 : E →* (ℂ →ₐ[ℂ] ℂ)) θ hθ s hs hsq ∈ twistedClasses q χ := by
  obtain ⟨r, θ', hθ', heqv, htw'⟩ := exists_idemEquiv_free (q := q) (χ := χ) hθ hs
    (intertwines_trivial_iff.1 hsq)
  refine AddSubgroup.subset_closure ⟨r, θ', hθ',
    htw' fun k hk => by rw [htw k hk, Matrix.smul_mul, Matrix.one_mul], ?_⟩
  exact idemClass_congr _ _ _ IsIdempotentElem.one _ intertwines_one heqv

section Surjective

variable [IsTopologicalGroup E] [CompactSpace E] [T2Space H] [Nonempty δ]

omit [Nonempty δ] [DecidableEq δ] [Fintype δ] [IsTopologicalGroup E] in
include hsurj in
/-- A continuous representation that is trivial on the kernel comes from the quotient. -/
theorem exists_rep_comp_eq (hqc : Continuous q) {μ : Type*} [Fintype μ] [DecidableEq μ]
    (F : E →* Matrix μ μ ℂ) (hFc : Continuous F) (hF : ∀ k, q k = 1 → F k = 1) :
    ∃ ρ : H →* Matrix μ μ ℂ, Continuous ρ ∧ ∀ e, ρ (q e) = F e := by
  have hwd : ∀ a b, q a = q b → F a = F b := fun a b h => by
    rw [show b = a * (a⁻¹ * b) by group, map_mul F, hF (a⁻¹ * b) (by simp [h]), Matrix.mul_one]
  let ρ : H →* Matrix μ μ ℂ :=
    { toFun := fun h => F (Function.surjInv hsurj h)
      map_one' := by
        rw [hwd _ 1 (by rw [Function.surjInv_eq hsurj, map_one]), map_one]
      map_mul' := fun a b => by
        rw [← map_mul F]
        exact hwd _ _ (by rw [map_mul, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj,
          Function.surjInv_eq hsurj]) }
  have hcomp : ∀ e, ρ (q e) = F e := fun e => hwd _ _ (Function.surjInv_eq hsurj _)
  refine ⟨ρ, ?_, hcomp⟩
  refine (hqc.isClosedMap.isQuotientMap hqc hsurj).continuous_iff.2 ?_
  exact hFc.congr fun e => (hcomp e).symm

include hsurj hX in
/-- The tensor product of a twisted representation with the dual of `W` comes from `H`. -/
theorem exists_rep_tensor_dual {r : ℕ} {θ : E →* Matrix (Fin r) (Fin r) ℂ}
    (hθ : Continuous θ) (htw : IsTwisted q χ θ) :
    ∃ ρ : H →* Matrix (Fin r × δ) (Fin r × δ) ℂ,
      Continuous ρ ∧ ∀ e, ρ (q e) = θ e ⊗ₖ (W e⁻¹)ᵀ :=
  exists_rep_comp_eq hsurj hX.continuous_proj
    { toFun := fun e => θ e ⊗ₖ (W e⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun a b => by simp [Matrix.mul_kronecker_mul] }
    (continuous_matrix fun x y => (hθ.matrix_elem x.1 y.1).mul
      ((hX.continuous_rep.comp continuous_inv).matrix_elem y.2 x.2))
    fun k hk => by
      have hk' : q k⁻¹ = 1 := by rw [map_inv, hk, inv_one]
      show θ k ⊗ₖ (W k⁻¹)ᵀ = 1
      rw [htw k hk, hX.twisted_rep k⁻¹ hk', Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
        ← hX.twisted_rep.map_mul hk hk', mul_inv_cancel, hX.twisted_rep.map_one, one_smul,
        Matrix.one_kronecker_one]

end Surjective

end Hom

section Coevaluation

variable {r : ℕ}

variable (r δ) in
/-- The map `v ↦ ∑ v ⊗ b ⊗ b` over the standard basis vectors `b`. -/
def coevaluation : Matrix ((Fin r × δ) × δ) (Fin r) ℂ :=
  Matrix.of fun x a => if x.1.1 = a ∧ x.1.2 = x.2 then 1 else 0

/-- The transpose of the map is a left inverse up to the size of the basis. -/
theorem transpose_coevaluation_mul :
    (coevaluation δ r)ᵀ * coevaluation δ r = (Fintype.card δ : ℂ) • 1 := by
  ext a b
  simp only [coevaluation, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [hab]

/-- The map intertwines a representation with its tensor product with `W` and the dual of
`W`. -/
theorem kronecker_mul_coevaluation (A : Matrix (Fin r) (Fin r) ℂ) {B B' : Matrix δ δ ℂ}
    (h : B * B' = 1) : (A ⊗ₖ B'ᵀ ⊗ₖ B) * coevaluation δ r = coevaluation δ r * A := by
  ext ⟨⟨a, b⟩, c⟩ a'
  have hs : ∑ x, B c x * B' x b = (1 : Matrix δ δ ℂ) c b := by rw [← Matrix.mul_apply, h]
  have hl : ((A ⊗ₖ B'ᵀ ⊗ₖ B) * coevaluation δ r) ((a, b), c) a' =
      A a a' * (1 : Matrix δ δ ℂ) c b := by
    rw [← hs, Finset.mul_sum]
    simp [coevaluation, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, mul_comm,
      mul_left_comm]
  rw [hl]
  simp [coevaluation, Matrix.mul_apply, ite_and, Matrix.one_apply, eq_comm]

/-- The transpose of the map intertwines in the other direction. -/
theorem transpose_coevaluation_mul_kronecker (A : Matrix (Fin r) (Fin r) ℂ)
    {B B' : Matrix δ δ ℂ} (h : B' * B = 1) :
    (coevaluation δ r)ᵀ * (A ⊗ₖ B'ᵀ ⊗ₖ B) = A * (coevaluation δ r)ᵀ := by
  ext a' ⟨⟨a, b⟩, c⟩
  have hs : ∑ x, B' b x * B x c = (1 : Matrix δ δ ℂ) b c := by rw [← Matrix.mul_apply, h]
  have hl : ((coevaluation δ r)ᵀ * (A ⊗ₖ B'ᵀ ⊗ₖ B)) a' ((a, b), c) =
      A a' a * (1 : Matrix δ δ ℂ) b c := by
    rw [← hs, Finset.mul_sum]
    simp [coevaluation, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, mul_comm,
      mul_left_comm]
  rw [hl]
  simp [coevaluation, Matrix.mul_apply, ite_and, Matrix.one_apply]

end Coevaluation

section Iso

variable [TopologicalSpace E] [TopologicalSpace H] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space H] [Nonempty δ]
  (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hsurj : Function.Surjective q)
  (hX : IsTwistedExtension χ W q)

include hσ hsurj hX in
/-- Every twisted representation is a direct summand of a tensor product with `W`. -/
theorem exists_collapse_idemEquiv {r : ℕ} {θ : E →* Matrix (Fin r) (Fin r) ℂ}
    (hθ : Continuous θ) (htw : IsTwisted q χ θ) :
    ∃ (ρ : H →* Matrix (Fin r × δ) (Fin r × δ) ℂ) (_ : Continuous ρ)
      (e : Matrix (Fin r × δ) (Fin r × δ) (Matrix δ δ ℂ)), IsIdempotentElem e ∧
      Intertwines σ ρ ρ e ∧ IdemEquiv (1 : E →* (ℂ →ₐ[ℂ] ℂ)) θ 1 (tensorRep (ρ.comp q) W)
        (comp _ _ δ δ ℂ e) := by
  obtain ⟨ρ, hρ, hρF⟩ := exists_rep_tensor_dual hsurj hX hθ htw
  set i := coevaluation δ r with hi₀
  set p : Matrix (Fin r) ((Fin r × δ) × δ) ℂ := (Fintype.card δ : ℂ)⁻¹ • iᵀ with hp₀
  have hd : (Fintype.card δ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpi : p * i = 1 := by
    rw [hp₀, Matrix.smul_mul, hi₀, transpose_coevaluation_mul, smul_smul, inv_mul_cancel₀ hd,
      one_smul]
  have hi : ∀ e, tensorRep (ρ.comp q) W e * i = i * θ e := fun e => by
    rw [tensorRep_apply, MonoidHom.comp_apply, hρF]
    exact kronecker_mul_coevaluation _ (by rw [← map_mul, mul_inv_cancel, map_one])
  have hp : ∀ e, p * tensorRep (ρ.comp q) W e = θ e * p := fun e => by
    rw [tensorRep_apply, MonoidHom.comp_apply, hρF, hp₀, Matrix.smul_mul, Matrix.mul_smul,
      transpose_coevaluation_mul_kronecker _ (by rw [← map_mul, inv_mul_cancel, map_one])]
  refine ⟨ρ, hρ, (comp _ _ δ δ ℂ).symm (i * p), ?_, ?_, i, p, hpi,
    by rw [Equiv.apply_symm_apply], intertwines_trivial_iff.2 hi,
    intertwines_trivial_iff.2 fun g => (hp g).symm⟩
  · refine (comp _ _ δ δ ℂ).injective ?_
    rw [comp_mul, Equiv.apply_symm_apply, Matrix.mul_assoc i, ← Matrix.mul_assoc p, hpi,
      Matrix.one_mul]
  · refine (intertwines_comp_iff hσ hsurj _ _ _).2 fun g => ?_
    rw [Equiv.apply_symm_apply, ← Matrix.mul_assoc, hi, Matrix.mul_assoc, Matrix.mul_assoc, hp]

/-- The homomorphism has the twisted classes as its image. -/
theorem range_collapseHom : (collapseHom hσ hsurj hX).range = twistedClasses q χ := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
    rw [map_sub]
    refine AddSubgroup.sub_mem _ ?_ ?_
    all_goals
      rw [collapseHom_of]
      exact idemClass_mem_twistedClasses _ (hX.twisted_rep.tensorRep _) _ _
  · rintro _ ⟨r, θ, hθ, htw, rfl⟩
    obtain ⟨ρ, hρ, e, he, heq, heqv⟩ := exists_collapse_idemEquiv hσ hsurj hX hθ htw
    exact ⟨idemClass σ ρ hρ e he heq, (collapseHom_idemClass hσ hsurj hX hρ he heq).trans
      (idemClass_congr _ _ _ _ _ _ heqv).symm⟩

/-- The homomorphism is injective. -/
theorem collapseHom_injective : Function.Injective (collapseHom hσ hsurj hX) := by
  have : CompactSpace q.ker := compactSpace_ker hX.continuous_proj
  borelize E (↥q.ker)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
  rw [map_sub, sub_eq_zero, collapseHom_of, collapseHom_of] at hx
  obtain ⟨S, hS⟩ := exists_sum_equivalent_of_eq hx
  have hcP := isIdempotentElem_comp (δ := δ) P.isIdempotentElem
  have hcQ := isIdempotentElem_comp (δ := δ) Q.isIdempotentElem
  have hPq := intertwines_comp hσ hsurj P.equivariant
  have hQq := intertwines_comp hσ hsurj Q.equivariant
  have hPc := hX.continuous_tensorRep P.continuous_rep
  have hQc := hX.continuous_tensorRep Q.continuous_rep
  have hst : IdemEquiv (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (blockRep (tensorRep (P.rep.comp q) W) S.rep)
      (fromBlocks (comp _ _ δ δ ℂ P.matrix) 0 0 S.matrix)
      (blockRep (tensorRep (Q.rep.comp q) W) S.rep)
      (fromBlocks (comp _ _ δ δ ℂ Q.matrix) 0 0 S.matrix) :=
    (((idemEquiv_numbered _ hPc hcP hPq).fromBlocks
      (IdemEquiv.refl S.isIdempotentElem S.equivariant)).trans
      (isIdempotentElem_fromBlocks hcP S.isIdempotentElem)
      (isIdempotentElem_fromBlocks (numbered _ _ hQc _ hcQ hQq).isIdempotentElem
        S.isIdempotentElem) hS).trans (isIdempotentElem_fromBlocks hcP S.isIdempotentElem)
      (isIdempotentElem_fromBlocks hcQ S.isIdempotentElem)
      ((idemEquiv_numbered _ hQc hcQ hQq).fromBlocks
        (IdemEquiv.refl S.isIdempotentElem S.equivariant)).symm
  -- cut the stable equivalence to the twisted parts
  set Pt := twistProjection q χ S.rep with hPt
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := hst
  have hu' : ∀ g, blockRep (tensorRep (Q.rep.comp q) W) S.rep g * u =
      u * blockRep (tensorRep (P.rep.comp q) W) S.rep g :=
    intertwines_trivial_iff.1 hu
  have hv' : ∀ g, blockRep (tensorRep (P.rep.comp q) W) S.rep g * v =
      v * blockRep (tensorRep (Q.rep.comp q) W) S.rep g :=
    intertwines_trivial_iff.1 hv
  set DP := twistProjection q χ (blockRep (tensorRep (P.rep.comp q) W) S.rep) with hDP
  set DQ := twistProjection q χ (blockRep (tensorRep (Q.rep.comp q) W) S.rep) with hDQ
  have hPS := continuous_blockRep hPc S.continuous_rep
  have hQS := continuous_blockRep hQc S.continuous_rep
  have nat₁ : u * DP = DQ * u := twistProjection_natural hX hPS hQS hu'
  have nat₂ : v * DQ = DP * v := twistProjection_natural hX hQS hPS hv'
  have hDP' : DP = fromBlocks 1 0 0 Pt := by
    rw [hDP, twistProjection_blockRep hX hPc S.continuous_rep,
      twistProjection_eq_one hX hPc (hX.twisted_rep.tensorRep _)]
  have hDQ' : DQ = fromBlocks 1 0 0 Pt := by
    rw [hDQ, twistProjection_blockRep hX hQc S.continuous_rep,
      twistProjection_eq_one hX hQc (hX.twisted_rep.tensorRep _)]
  have hDPi : DP * DP = DP := isIdempotentElem_twistProjection hX hPS
  have hDQi : DQ * DQ = DQ := isIdempotentElem_twistProjection hX hQS
  have hsPt : S.matrix * Pt = Pt * S.matrix :=
    twistProjection_natural hX S.continuous_rep S.continuous_rep
      (intertwines_trivial_iff.1 S.equivariant)
  have hS₁ : IsIdempotentElem (S.matrix * Pt) :=
    S.isIdempotentElem.mul_of_commute hsPt (isIdempotentElem_twistProjection hX S.continuous_rep)
  have hPtc : ∀ g, S.rep g * Pt = Pt * S.rep g :=
    twistProjection_commute S.continuous_rep
  have hS₁q : Intertwines (1 : E →* (ℂ →ₐ[ℂ] ℂ)) S.rep S.rep (S.matrix * Pt) :=
    Intertwines.mul S.equivariant (intertwines_trivial_iff.2 hPtc)
  have h₁ : IdemEquiv (1 : E →* (ℂ →ₐ[ℂ] ℂ)) (blockRep (tensorRep (P.rep.comp q) W) S.rep)
      (fromBlocks (comp _ _ δ δ ℂ P.matrix) 0 0 (S.matrix * Pt))
      (blockRep (tensorRep (Q.rep.comp q) W) S.rep)
      (fromBlocks (comp _ _ δ δ ℂ Q.matrix) 0 0 (S.matrix * Pt)) := by
    refine ⟨u * DP, v * DQ, ?_, ?_, ?_, ?_⟩
    · rw [nat₁, ← Matrix.mul_assoc, Matrix.mul_assoc v DQ DQ, hDQi, nat₂, Matrix.mul_assoc, hvu,
        hDP', fromBlocks_multiply]
      simp [hsPt]
    · rw [nat₂, ← Matrix.mul_assoc, Matrix.mul_assoc u DP DP, hDPi, nat₁, Matrix.mul_assoc, huv,
        hDQ', fromBlocks_multiply]
      simp [hsPt]
    · refine intertwines_trivial_iff.2 fun g => ?_
      rw [← Matrix.mul_assoc, hu', Matrix.mul_assoc,
        twistProjection_commute (θ := blockRep (tensorRep (P.rep.comp q) W) S.rep) hPS g, ← hDP,
        ← Matrix.mul_assoc]
    · refine intertwines_trivial_iff.2 fun g => ?_
      rw [← Matrix.mul_assoc, hv', Matrix.mul_assoc,
        twistProjection_commute (θ := blockRep (tensorRep (Q.rep.comp q) W) S.rep) hQS g, ← hDQ,
        ← Matrix.mul_assoc]
  -- replace the common summand by a flattened one
  obtain ⟨r, θ, hθ, heqv, htw⟩ := exists_idemEquiv_free (q := q) (χ := χ) S.continuous_rep hS₁
    (intertwines_trivial_iff.1 hS₁q)
  have htw' : IsTwisted q χ θ := htw fun k hk => by
    rw [hsPt, ← Matrix.mul_assoc, mul_twistProjection hX S.continuous_rep hk, Matrix.smul_mul]
  obtain ⟨ρ, hρ, e, he, heq, heqv'⟩ := exists_collapse_idemEquiv hσ hsurj hX hθ htw'
  have hce := isIdempotentElem_comp (δ := δ) he
  have hRS := heqv.trans hS₁ hce heqv'
  have hA := isIdempotentElem_fromBlocks hcP hce
  have hB := isIdempotentElem_fromBlocks hcQ hce
  have h₂ : IdemEquiv (1 : E →* (ℂ →ₐ[ℂ] ℂ))
      (blockRep (tensorRep (P.rep.comp q) W) (tensorRep (ρ.comp q) W))
      (fromBlocks (comp _ _ δ δ ℂ P.matrix) 0 0 (comp _ _ δ δ ℂ e))
      (blockRep (tensorRep (Q.rep.comp q) W) (tensorRep (ρ.comp q) W))
      (fromBlocks (comp _ _ δ δ ℂ Q.matrix) 0 0 (comp _ _ δ δ ℂ e)) :=
    ((((IdemEquiv.refl hcP hPq).fromBlocks hRS).symm).trans hA
      (isIdempotentElem_fromBlocks hcQ hS₁) h₁).trans hA hB
      ((IdemEquiv.refl hcQ hQq).fromBlocks hRS)
  have hPe := isIdempotentElem_fromBlocks P.isIdempotentElem he
  have hQe := isIdempotentElem_fromBlocks Q.isIdempotentElem he
  have h₃ := (idemEquiv_comp_iff hσ hsurj (blockRep Q.rep ρ) (blockRep P.rep ρ)
    (fromBlocks P.matrix 0 0 e) (fromBlocks Q.matrix 0 0 e)).2
    (((idemEquiv_comp_fromBlocks hσ hsurj P.isIdempotentElem he P.equivariant heq).trans
      (isIdempotentElem_comp hPe) hB h₂).trans (isIdempotentElem_comp hPe)
      (isIdempotentElem_comp hQe)
      (idemEquiv_comp_fromBlocks hσ hsurj Q.isIdempotentElem he Q.equivariant heq).symm)
  have h₄ := idemClass_congr (continuous_blockRep P.continuous_rep hρ)
    (continuous_blockRep Q.continuous_rep hρ) hPe hQe
    (Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero heq)
    (Intertwines.fromBlocks Q.equivariant intertwines_zero intertwines_zero heq) h₃
  rw [idemClass_fromBlocks P.continuous_rep hρ P.isIdempotentElem he P.equivariant heq,
    idemClass_fromBlocks Q.continuous_rep hρ Q.isIdempotentElem he Q.equivariant heq,
    idemClass_matrix, idemClass_matrix] at h₄
  rw [sub_eq_zero]
  exact add_right_cancel h₄

end Iso

end KTheory
