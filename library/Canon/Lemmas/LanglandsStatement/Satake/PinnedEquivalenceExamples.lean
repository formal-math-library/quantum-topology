import Canon.ClassicalLanglands.Representation.Weight
import Canon.Comodule.Forgetful
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The action of a tangent vector on all representations

An element of the Lie algebra acts naturally on the spaces of all representations; for the
multiplicative group the standard tangent vector acts on the standard character by `1`.

## Main definitions

* `FDComod.differentialMap`: the action as an endomorphism of the forgetful functor.
* `FDComod.negForget`: minus the identity of the forgetful functor.
* `FDComod.trivialTorus`: the homomorphism from the trivial torus.
* `FDComod.standardLine`, `HopfAlgebra.unitTangent`: the standard character and tangent vector of
  the multiplicative group.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- The action of an element of the Lie algebra on all representations. -/
def differentialMap (e : HopfAlgebra.PointDerivation k A) :
    forgetModule (k := k) (A := A) ⟶ forgetModule where
  app M := ModuleCat.ofHom (HopfAlgebra.PointDerivation.differential M e)
  naturality _ _ f := ModuleCat.hom_ext (AffineGroup.infinitesimalAction_comm f _).symm

/-- The forgetful functor respects the symmetries. -/
instance braided_forgetModule : (forgetModule (k := k) (A := A)).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Minus the identity of the forgetful functor. -/
def negForget : forgetModule (k := k) (A := A) ≅ forgetModule :=
  NatIso.ofComponents (fun M => (LinearEquiv.neg k (M := M)).toModuleIso) fun f =>
    ModuleCat.hom_ext (LinearMap.ext fun x => (map_neg (Hom.toLinearMap f) x).symm)

variable (k A) in
/-- The homomorphism to `Spec A` from the trivial torus. -/
def trivialTorus : A →ₐc[k] AddMonoidAlgebra k PUnit.{1} :=
  (Bialgebra.unitBialgHom k (AddMonoidAlgebra k PUnit.{1})).comp (Bialgebra.counitBialgHom k A)

/-- For the trivial torus the one weight space is everything. -/
theorem weightSpace_trivialTorus (M : FDComod k A) (l : PUnit.{1}) :
    weightSpace (trivialTorus k A) M l = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have h : iSup (weightSpace (trivialTorus k A) M) = weightSpace (trivialTorus k A) M l :=
    (iSup_unique (f := weightSpace (trivialTorus k A) M)).trans (congrArg _ (Subsingleton.elim _ _))
  exact h ▸ (iSup_weightSpace (trivialTorus k A) M).ge (Submodule.mem_top (x := v))

variable (k) in
/-- The standard character of the multiplicative group. -/
def standardLine : FDComod k (AddMonoidAlgebra k ℤ) where
  carrier := k
  coact := (TensorProduct.mk k k (AddMonoidAlgebra k ℤ)).flip (AddMonoidAlgebra.single 1 1)
  coassoc := LinearMap.ext_ring (by simp)
  counit := LinearMap.ext_ring (by simp)

end FDComod

namespace HopfAlgebra

variable (k : Type u) [Field k]

/-- The tangent vector of the multiplicative group taking the value `n` at the character `n`. -/
def unitTangent : PointDerivation k (AddMonoidAlgebra k ℤ) :=
  torusLie (BialgHom.id k (AddMonoidAlgebra k ℤ)) (Int.castAddHom k)

/-- The standard tangent vector acts on the standard character by `1`. -/
theorem differential_standardLine_unitTangent :
    ∀ v : k, PointDerivation.differential (FDComod.standardLine k) (unitTangent k) v = v := by
  intro v
  refine (PointDerivation.differential_apply (FDComod.standardLine k) (unitTangent k) v).trans ?_
  change TensorProduct.rid k k ((PointDerivation.toForm k _ (unitTangent k)).lTensor k
    (v ⊗ₜ[k] AddMonoidAlgebra.single (1 : ℤ) (1 : k))) = v
  refine (congrArg (TensorProduct.rid k k) (LinearMap.lTensor_tmul _ _ _ _)).trans ?_
  refine (TensorProduct.rid_tmul _ _).trans ?_
  rw [unitTangent, toForm_torusLie]
  change characterForm (Int.castAddHom k) (AddMonoidAlgebra.single (1 : ℤ) (1 : k)) • v = v
  rw [characterForm_single]; simp only [Int.coe_castAddHom, Int.cast_one, one_mul, one_smul]

end HopfAlgebra

end
