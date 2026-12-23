/-
Tensor products and duals of modules of the restricted quantum group of finite type over any
commutative ring, and their base changes.
-/
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.RestrictedDualBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedHexagon
import Canon.Lemmas.Hopf.Representation

/-!
# Tensor products and duals over any commutative ring

For a Cartan datum of finite type the restricted quantum group at a unit of any commutative ring is
a Hopf algebra, `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`, the base change of Lusztig's
integral form over `ℤ[X, X⁻¹]`.  This file treats the tensor products and the duals that it gives.

* `FurtherTheory.TiltingRibbon.tensorRep`, `FurtherTheory.TiltingRibbon.dualRep`: the tensor
  product and the dual of modules for this Hopf algebra structure.
* `tensorRep_ofLusztigForm`, `toMatrixAlgEquiv_dualRep_ofLusztigForm`: an element `u` of the
  integral form acts through the coproduct and the antipode of the integral form.
* `toMatrixAlgEquiv_tensorRep_of_baseChange`, `toMatrixAlgEquiv_dualRep_of_baseChange`: the tensor
  product and the dual commute with base change along any homomorphism of commutative rings.
* `tensorRep_eq`, `dualRep_eq`: over an algebra over the rational numbers they are the tensor
  product and the dual for the structure `QuantumGroup.RestrictedUq.hopfAlgebra`.
-/

namespace LinearMap

open Module

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M₀ N₀ M N : Type*} [AddCommGroup M₀] [Module B₀ M₀] [AddCommGroup N₀] [Module B₀ N₀]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  {b₀ : Basis ι B₀ M₀} {c₀ : Basis κ B₀ N₀} {b : Basis ι B M} {c : Basis κ B N}

/-- Finite sums of base changes of linear maps are base changes of the sums. -/
theorem IsBaseChangeAlong.sum [DecidableEq κ] {α : Type*} (S : Finset α) {f₀ : α → M₀ →ₗ[B₀] N₀}
    {f : α → M →ₗ[B] N} (h : ∀ a ∈ S, IsBaseChangeAlong φ b₀ c₀ b c (f₀ a) (f a)) :
    IsBaseChangeAlong φ b₀ c₀ b c (∑ a ∈ S, f₀ a) (∑ a ∈ S, f a) := by
  unfold IsBaseChangeAlong at *
  rw [map_sum, map_sum, Finset.sum_congr rfl h]
  ext i j
  simp [Matrix.sum_apply]

end LinearMap

namespace FurtherTheory.TiltingRibbon

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct Module

open scoped Matrix

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} (hC : C.IsFiniteType)

section Reps

variable {B : Type*} [CommRing B] {ζ : Bˣ}
  {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

/-- The tensor product of two modules of the restricted quantum group of finite type at a unit of
any commutative ring. -/
noncomputable abbrev tensorRep (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq R B ζ →ₐ[B] Module.End B W) :
    RestrictedUq R B ζ →ₐ[B] Module.End B (V ⊗[B] W) :=
  letI := hopfAlgebraOfIsFiniteType R B ζ hC
  Hopf.tensorRep ρ σ

/-- The dual of a module of the restricted quantum group of finite type at a unit of any
commutative ring. -/
noncomputable abbrev dualRep (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) :
    RestrictedUq R B ζ →ₐ[B] Module.End B (Module.Dual B V) :=
  letI := hopfAlgebraOfIsFiniteType R B ζ hC
  Hopf.dualRep ρ

include hC in
/-- The coproduct of the generic quantum group sends every element of Lusztig's integral form to
a finite sum of tensors of elements of the integral form. -/
theorem exists_comul_eq_sum (u : Uq.lusztigForm ℤ ℚ R) :
    ∃ (S : Finset (Uq.lusztigForm ℤ ℚ R × Uq.lusztigForm ℤ ℚ R)),
      Coalgebra.comul (R := RatFunc ℚ) (u : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
        ∑ x ∈ S, (x.1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
          (x.2 : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  let _ := Uq.lusztigFormHopfAlgebraOfIsFiniteType R hC
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := laurentSubalgebra ℤ ℚ)
    (Coalgebra.comul (R := laurentSubalgebra ℤ ℚ) u)
  refine ⟨S, ?_⟩
  rw [← Uq.tensorVal_comul_lusztigFormOfIsFiniteType R hC u, hS, map_sum]
  rfl

/-- The coproduct of `1 ⊗ u` in the restricted quantum group of finite type, for `u` in Lusztig's
integral form, computed from the coproduct of `u`. -/
theorem comul_ofLusztigForm_ofIsFiniteType (B : Type*) [CommRing B] (ζ : Bˣ)
    {u : Uq.lusztigForm ℤ ℚ R} {S : Finset (Uq.lusztigForm ℤ ℚ R × Uq.lusztigForm ℤ ℚ R)}
    (h : Coalgebra.comul (R := RatFunc ℚ) (u : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ x ∈ S, (x.1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (x.2 : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (ofLusztigForm R B ζ u) =
      ∑ x ∈ S, ofLusztigForm R B ζ x.1 ⊗ₜ[B] ofLusztigForm R B ζ x.2 :=
  comul_tmul_ofIsFiniteType R hC B ζ S Prod.fst Prod.snd 1 u h

/-- The action of `1 ⊗ u`, for `u` in Lusztig's integral form, on a tensor product, computed from
the coproduct of `u`. -/
theorem tensorRep_ofLusztigForm (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq R B ζ →ₐ[B] Module.End B W) {u : Uq.lusztigForm ℤ ℚ R}
    {S : Finset (Uq.lusztigForm ℤ ℚ R × Uq.lusztigForm ℤ ℚ R)}
    (h : Coalgebra.comul (R := RatFunc ℚ) (u : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ x ∈ S, (x.1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (x.2 : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    tensorRep hC ρ σ (ofLusztigForm R B ζ u) =
      ∑ x ∈ S, TensorProduct.map (ρ (ofLusztigForm R B ζ x.1)) (σ (ofLusztigForm R B ζ x.2)) := by
  let _ := hopfAlgebraOfIsFiniteType R B ζ hC
  refine (Hopf.tensorRep_apply ρ σ _).trans ?_
  rw [comul_ofLusztigForm_ofIsFiniteType hC B ζ h, map_sum, map_sum]
  rfl

/-- The antipode of the restricted quantum group of finite type sends `1 ⊗ u`, for `u` in
Lusztig's integral form, to `1 ⊗ S u`. -/
theorem antipode_ofLusztigForm_ofIsFiniteType (B : Type*) [CommRing B] (ζ : Bˣ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    HopfAlgebra.antipode B (ofLusztigForm R B ζ u) =
      ofLusztigForm R B ζ (Uq.antipodeLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
        (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
        (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) u).unop :=
  antipode_tmul_ofIsFiniteType R hC B ζ 1 u _ rfl

/-- In the dual basis, `1 ⊗ u` acts on the dual of a module by the transpose of the matrix of
`1 ⊗ S u`. -/
theorem toMatrixAlgEquiv_dualRep_ofLusztigForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) (b : Basis ι B V) (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv b.dualBasis (dualRep hC ρ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm R B ζ
        (Uq.antipodeLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
          (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
          (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) u).unop)))ᵀ := by
  rw [← antipode_ofLusztigForm_ofIsFiniteType hC B ζ u]
  exact LinearMap.toMatrix_transpose (B₁ := b) (B₂ := b) _

end Reps

section BaseChange

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {ζ₀ : B₀ˣ} {ζ : Bˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ V W₀ W : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V}
  {σ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ W₀}
  {σ : RestrictedUq R B ζ →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Basis ι' B₀ W₀} {c : Basis ι' B W}

/-- **The tensor product of base changes is a base change of the tensor product**, for the
restricted quantum groups of finite type over any commutative rings. -/
theorem toMatrixAlgEquiv_tensorRep_of_baseChange
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ R,
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm R B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ R,
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm R B ζ u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv (b.tensorProduct c)
        (tensorRep hC ρ σ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv (b₀.tensorProduct c₀)
        (tensorRep hC ρ₀ σ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ := by
  obtain ⟨S, hS⟩ := exists_comul_eq_sum hC u
  rw [tensorRep_ofLusztigForm hC ρ σ hS, tensorRep_ofLusztigForm hC ρ₀ σ₀ hS]
  exact LinearMap.IsBaseChangeAlong.sum S fun x _ =>
    LinearMap.IsBaseChangeAlong.tensorMap (hρ x.1) (hσ x.2)

/-- **The dual of a base change is a base change of the dual**, for the restricted quantum groups
of finite type over any commutative rings. -/
theorem toMatrixAlgEquiv_dualRep_of_baseChange
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ R,
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm R B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv b.dualBasis (dualRep hC ρ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv b₀.dualBasis
        (dualRep hC ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ := by
  rw [toMatrixAlgEquiv_dualRep_ofLusztigForm, toMatrixAlgEquiv_dualRep_ofLusztigForm, hρ,
    Matrix.transpose_map]

end BaseChange

section Rational

variable {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
  {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

/-- Over an algebra over the rational numbers the tensor product of modules is the one of the
Hopf algebra structure `RestrictedUq.hopfAlgebra`. -/
theorem tensorRep_eq (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq R B ζ →ₐ[B] Module.End B W) :
    tensorRep hC ρ σ = Hopf.tensorRep ρ σ :=
  AlgHom.ext fun a => congrArg (fun x => Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
    (Algebra.TensorProduct.map ρ σ x)) (comul_ofIsFiniteType_eq R hC B ζ a)

/-- Over an algebra over the rational numbers the dual of a module is the one of the Hopf algebra
structure `RestrictedUq.hopfAlgebra`. -/
theorem dualRep_eq (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) :
    dualRep hC ρ = Hopf.dualRep ρ :=
  AlgHom.ext fun a => congrArg (fun x => Module.Dual.transpose (R := B) (ρ x))
    (antipode_ofIsFiniteType_eq R hC B ζ a)

end Rational

end FurtherTheory.TiltingRibbon
