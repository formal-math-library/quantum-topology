/-
Homomorphisms out of a tensor product of algebras and tensor products of matrix representations.
-/
import Canon.Hopf.GaugeData

/-!
# Tools for local data of lattice gauge theories

* `Hopf.LatticeAlgebra.liftCommuting_single`: the values on the factor of one vertex.
* `Hopf.LatticeAlgebra.eq_top_of_single_mem`: the factors generate.
* `Hopf.LatticeAlgebra.tensorMatrix_tmul`, `kronLeft_apply`, `kronRight_apply`,
  `contragredient_apply`: values of the representations.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

variable {S : Type*} [Fintype S] [DecidableEq S] {G : S → Type*} [∀ x, Ring (G x)]

section Commuting

variable [∀ x, Algebra ℂ (G x)] {A : Type*} [Semiring A] [Algebra ℂ A]

/-- On the factor of the vertex `x` the homomorphism `liftCommuting f` is `f x`. -/
theorem liftCommuting_single (f : ∀ x, G x →ₐ[ℂ] A)
    (hf : Pairwise fun x y => ∀ a b, Commute (f x a) (f y b)) (x : S) (a : G x) :
    liftCommuting f hf (PiTensorProduct.singleAlgHom x a) = f x a := by
  rw [liftCommuting]
  simp only [PiTensorProduct.liftAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  exact MonoidHom.noncommPiCoprod_mulSingle (hcomm := hf) (fun x => (f x).toMonoidHom) x a

/-- A subalgebra of the gauge algebra that contains the factor of every vertex is the whole
algebra. -/
theorem eq_top_of_single_mem (P : Subalgebra ℂ (⨂[ℂ] x, G x))
    (h : ∀ x a, PiTensorProduct.singleAlgHom x a ∈ P) : P = ⊤ := by
  suffices ∀ ξ, ξ ∈ P from eq_top_iff.mpr fun ξ _ => this ξ
  intro ξ
  induction ξ using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    refine P.smul_mem ?_ c
    rw [← Finset.noncommProd_mulSingle m]
    erw [PiTensorProduct.tprod_noncommProd]
    exact Submonoid.noncommProd_mem P.toSubmonoid _ _ _ fun x _ => h x (m x)
  | add a b ha hb => exact P.add_mem ha hb

end Commuting

section Matrices

variable {m p H K : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Ring H]
  [Ring K] [Algebra ℂ K]

/-- On a pure tensor `σ ⊗ ρ` is the Kronecker product. -/
theorem tensorMatrix_tmul [Algebra ℂ H] (σ : H →ₐ[ℂ] Matrix m m ℂ) (ρ : K →ₐ[ℂ] Matrix p p ℂ)
    (a : H) (b : K) : tensorMatrix σ ρ (a ⊗ₜ[ℂ] b) = σ a ⊗ₖ ρ b := by
  simp [tensorMatrix]

/-- `kronLeft M` is `M ⊗ 1`. -/
theorem kronLeft_apply (M : Matrix m m ℂ) : kronLeft (p := p) M = M ⊗ₖ (1 : Matrix p p ℂ) := by
  simp [kronLeft]

/-- `kronRight M` is `1 ⊗ M`. -/
theorem kronRight_apply (M : Matrix p p ℂ) :
    kronRight (m := m) M = (1 : Matrix m m ℂ) ⊗ₖ M := by
  simp [kronRight]

/-- The contragredient representation is `ξ ↦ ᵗσ(S ξ)`. -/
theorem contragredient_apply [HopfAlgebra ℂ H] (σ : H →ₐ[ℂ] Matrix m m ℂ) (ξ : H) :
    contragredient σ ξ = (σ (HopfAlgebra.antipode ℂ ξ)).transpose := by
  simp [contragredient]

end Matrices

section Twist

variable {H : Type*} [Ring H] [Bialgebra ℂ H]

/-- The identity and `1` are a twist of a bialgebra with itself. -/
theorem isTwist_refl (R : H ⊗[ℂ] H) : IsTwist (AlgEquiv.refl : H ≃ₐ[ℂ] H) 1 R R := by
  have hid : Algebra.TensorProduct.map (AlgEquiv.refl : H ≃ₐ[ℂ] H).toAlgHom
      (AlgEquiv.refl : H ≃ₐ[ℂ] H).toAlgHom = AlgHom.id ℂ (H ⊗[ℂ] H) := by
    ext <;> simp
  refine ⟨fun ξ => ?_, ?_, ?_⟩
  · simp
  · have h1 : TensorProduct.comm ℂ H H (1 : H ⊗[ℂ] H) = 1 := by
      rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]
    simp [h1]
  · simp [Algebra.TensorProduct.one_def]

end Twist

end Hopf.LatticeAlgebra
