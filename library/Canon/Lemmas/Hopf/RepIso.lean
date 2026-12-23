/-
Isomorphisms between direct sums, tensor products and duals of finite-dimensional representations.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Hopf.FDRepBlocks
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Isomorphisms of finite-dimensional representations

The isomorphisms of representations of an algebra, a bialgebra or a Hopf algebra `A` over a field
which show that the isomorphism classes of finite-dimensional representations form a semiring
under direct sum and tensor product, with the duality as an antiautomorphism:

* `Hopf.FDRep.prodIso`, `Hopf.FDRep.prodAssocIso`, `Hopf.FDRep.prodCommIso`,
  `Hopf.FDRep.zeroProdIso`, `Hopf.FDRep.prodZeroIso`: the direct sum is compatible with
  isomorphisms, associative and commutative, with the zero representation as unit;
* `Hopf.FDRep.tensorProdIso`, `Hopf.FDRep.prodTensorIso`, `Hopf.FDRep.tensorZeroIso`,
  `Hopf.FDRep.zeroTensorIso`: the tensor product distributes over the direct sum;
* `Hopf.FDRep.dualIso`, `Hopf.FDRep.dualProdIso`, `Hopf.FDRep.dualTensorIso`,
  `Hopf.FDRep.dualTrivialIso`, `Hopf.FDRep.dualZeroIso`: the dual is compatible with
  isomorphisms and direct sums, and reverses tensor products.
-/

namespace Hopf.FDRep

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Algebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A representation on a space with one element is a zero object. -/
theorem isZero_of_subsingleton (M : FDRep k A) [Subsingleton M.V] : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)

/-- Direct sums of isomorphic representations are isomorphic. -/
def prodIso {M M' N N' : FDRep k A} (e : M ≅ M') (e' : N ≅ N') : prod M N ≅ prod M' N' :=
  isoOfLinearEquiv (M := prod M N) (N := prod M' N')
    ((linearEquivOfIso e).prodCongr (linearEquivOfIso e')) fun a =>
      LinearMap.ext fun x => Prod.ext ((isRepHom_linearEquivOfIso e).apply a x.1)
        ((isRepHom_linearEquivOfIso e').apply a x.2)

/-- The direct sum of representations is associative. -/
def prodAssocIso (M N P : FDRep k A) : prod (prod M N) P ≅ prod M (prod N P) :=
  isoOfLinearEquiv (M := prod (prod M N) P) (N := prod M (prod N P))
    (LinearEquiv.prodAssoc k M.V N.V P.V) fun _ => LinearMap.ext fun _ => rfl

/-- The direct sum of representations is commutative. -/
def prodCommIso (M N : FDRep k A) : prod M N ≅ prod N M :=
  isoOfLinearEquiv (M := prod M N) (N := prod N M) (LinearEquiv.prodComm k M.V N.V) fun _ =>
    LinearMap.ext fun _ => rfl

/-- The zero representation is a left unit for the direct sum. -/
def zeroProdIso (M : FDRep k A) : prod (zeroRep k A) M ≅ M :=
  isoOfLinearEquiv (M := prod (zeroRep k A) M) (N := M)
    (LinearEquiv.uniqueProd (R := k) (M := M.V) (M₂ := PUnit)) fun _ => LinearMap.ext fun _ => rfl

/-- The zero representation is a right unit for the direct sum. -/
def prodZeroIso (M : FDRep k A) : prod M (zeroRep k A) ≅ M :=
  prodCommIso M (zeroRep k A) ≪≫ zeroProdIso M

end Algebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The tensor product with a fixed representation on the left distributes over the direct
sum. -/
noncomputable def tensorProdIso (M N P : FDRep k A) :
    M ⊗ prod N P ≅ prod (M ⊗ N) (M ⊗ P) :=
  haveI : PreservesBinaryBiproducts (tensorLeft M) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  (isBinaryBilimitOfPreserves (tensorLeft M)
    (prodBiconeIsBilimit N P)).isLimit.conePointUniqueUpToIso
      (prodBiconeIsBilimit (M ⊗ N) (M ⊗ P)).isLimit

/-- The tensor product with a fixed representation on the right distributes over the direct
sum. -/
noncomputable def prodTensorIso (M N P : FDRep k A) :
    prod M N ⊗ P ≅ prod (M ⊗ P) (N ⊗ P) :=
  haveI : PreservesBinaryBiproducts (tensorRight P) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  (isBinaryBilimitOfPreserves (tensorRight P)
    (prodBiconeIsBilimit M N)).isLimit.conePointUniqueUpToIso
      (prodBiconeIsBilimit (M ⊗ P) (N ⊗ P)).isLimit

/-- The tensor product of a representation with the zero representation is zero. -/
noncomputable def tensorZeroIso (M : FDRep k A) : M ⊗ zeroRep k A ≅ zeroRep k A :=
  ((tensorLeft M).map_isZero isZero_zeroRep).iso isZero_zeroRep

/-- The tensor product of the zero representation with a representation is zero. -/
noncomputable def zeroTensorIso (M : FDRep k A) : zeroRep k A ⊗ M ≅ zeroRep k A :=
  ((tensorRight M).map_isZero isZero_zeroRep).iso isZero_zeroRep

end Bialgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The identification of a pair of linear forms with a linear form on the product intertwines
the direct sum of the dual representations with the dual of the direct sum. -/
theorem isRepHom_dualProdDualEquivDual {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    IsRepHom (prodRep (dualRep ρ) (dualRep σ)) (dualRep (prodRep ρ σ))
      (Module.dualProdDualEquivDual k V W).toLinearMap := fun a =>
  LinearMap.ext fun φ => LinearMap.ext fun x => by
    simp [Module.dualProdDualEquivDual]

/-- The duals of isomorphic representations are isomorphic. -/
noncomputable def dualIso {M N : FDRep k A} (e : M ≅ N) : (Mᘁ : FDRep k A) ≅ Nᘁ :=
  rightDualIso HasRightDual.exact (exactPairingCongrLeft e)

/-- The dual of a tensor product is the tensor product of the duals in the reverse order. -/
noncomputable def dualTensorIso (M N : FDRep k A) : ((M ⊗ N)ᘁ : FDRep k A) ≅ Nᘁ ⊗ Mᘁ :=
  rightDualTensorIso M N

variable (k A) in
/-- The dual of the trivial representation is the trivial representation. -/
noncomputable def dualTrivialIso : dual (trivial k A) ≅ trivial k A :=
  rightDualIso (HasRightDual.exact (X := trivial k A)) (exactPairingUnit (C := FDRep k A))

variable (k A) in
/-- The dual of the zero representation is zero. -/
noncomputable def dualZeroIso : dual (zeroRep k A) ≅ zeroRep k A :=
  haveI : Subsingleton ((zeroRep k A)ᘁ : FDRep k A).V :=
    inferInstanceAs (Subsingleton (Module.Dual k PUnit))
  (isZero_of_subsingleton _).iso isZero_zeroRep

/-- The dual of a direct sum is the direct sum of the duals. -/
noncomputable def dualProdIso (M N : FDRep k A) :
    ((prod M N)ᘁ : FDRep k A) ≅ prod (Mᘁ) (Nᘁ) :=
  (isoOfLinearEquiv (M := prod (Mᘁ) (Nᘁ)) (N := ((prod M N)ᘁ : FDRep k A))
    (Module.dualProdDualEquivDual k M.V N.V) (isRepHom_dualProdDualEquivDual M.ρ N.ρ)).symm

end Hopf

end Hopf.FDRep
