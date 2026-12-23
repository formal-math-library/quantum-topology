import Canon.Frobenius.OpenClosed.BoundaryTheory
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Theories with one boundary condition

A knowledgeable Frobenius algebra is an open-closed theory with a single boundary condition.

## Main definition

* `Published3.OpenClosed.singleBoundary K`: the theory of the algebra `K`.
-/

open CategoryTheory OpenClosed

universe u v

noncomputable section

namespace Published3.OpenClosed

variable {k : Type u} [Field k]

instance (K : KnowledgeableAlgebra.{u, v} k) : Linear k (SingleObj K.openAlgebra) where
  homModule _ _ := inferInstanceAs (Module k K.openAlgebra)
  smul_comp _ _ _ r (f : K.openAlgebra) (g : K.openAlgebra) := mul_smul_comm r g f
  comp_smul _ _ _ (f : K.openAlgebra) r (g : K.openAlgebra) := smul_mul_assoc r g f

/-- The theory of the knowledgeable Frobenius algebra `K`, with one boundary condition whose open
states are the open algebra of `K`. -/
def singleBoundary (K : KnowledgeableAlgebra.{u, v} k) :
    BoundaryTheory K.closedAlgebra (SingleObj K.openAlgebra) where
  finite _ _ := K.openFinite
  boundaryTrace _ := K.openCounit
  boundaryTrace_comm _ _ (ψ : K.openAlgebra) (φ : K.openAlgebra) :=
    sub_eq_zero.1 ((map_sub K.openCounit _ _).symm.trans
      (K.isNondegenerateTrace.map_commutator φ ψ))
  nondegenerate _ _ (ψ : K.openAlgebra) h := K.isNondegenerateTrace.bijective.injective <|
    LinearMap.ext fun φ : K.openAlgebra => by
      have h₁ : K.openCounit (φ * ψ) = 0 := h φ
      have h₂ := K.isNondegenerateTrace.map_commutator ψ φ
      rw [map_sub, h₁, sub_zero] at h₂
      exact h₂.trans ((map_zero K.openCounit).symm.trans (congrArg _ (zero_mul φ).symm))
  toEnd _ := AlgHom.ofLinearMap K.toOpen.toLinearMap (map_one K.toOpen) (map_mul K.toOpen)
  central _ _ c ψ := (K.central c ψ).symm
  adjoint _ := K.toClosed
  adjoint_spec _ ψ c := (K.adjoint_spec ψ c).trans (congrArg K.openCounit (K.central c ψ).symm)
  cardy _ _ n e e' h (ψ : K.openAlgebra) :=
    (Finset.sum_congr rfl fun _ _ => rfl).trans (K.cardy n e e' (fun i j => h i j) ψ).symm

end Published3.OpenClosed
