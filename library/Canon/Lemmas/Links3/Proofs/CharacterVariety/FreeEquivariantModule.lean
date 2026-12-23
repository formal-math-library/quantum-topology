/-
Agreement of the free equivariant modules.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.EquivariantModule
import Canon.Published3.CharacterStack.FreeEquivariantModule

/-!
# Free equivariant modules over the functions on homomorphisms

Let `G = Spec H` be an affine group scheme over a field and `Γ` a group.  The proofs have, for every
representation `V` of `G`, a free equivariant module over the functions on the homomorphisms of `Γ`
into `G`.  It is the official one.

## Main results

* `Published3.Links.FreeEquivariantModule.freeObjIso`: the free equivariant modules agree.
* `Published3.Links.FreeEquivariantModule.freeIso`: so do the functors.
-/

noncomputable section

namespace Published3.Links.FreeEquivariantModule

open CategoryTheory TensorProduct FactorizationHomology.Bridge EquivariantModules

universe u

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (Γ : Type u) [Group Γ]

/-- The coaction of conjugation is a map of algebras. -/
theorem isAlgebraCoaction_conjugation : (conjugation k H Γ).IsAlgebraCoaction where
  coact_one := by
    rw [conjugation_coact, map_one]
    rfl
  coact_mul a b := by
    rw [conjugation_coact, conjugation_coact, conjugation_coact, map_mul]
    exact map_mul (Algebra.TensorProduct.comm k H _) _ _

variable {k H}

/-- The representation on the free equivariant module `A ⊗ V` is the product of those on `A` and
`V`. -/
def repIso (V : Comod.{u, u, u} k H) :
    (comodToRep k H).obj ((conjugation k H Γ).asComod.tensorObj V) ≅
      Canon.AlgebraicRep.tensor (Canon.HomAlgebra.conjRep k H Γ) ((comodToRep k H).obj V) :=
  comodTensorIso k H (conjugation k H Γ).asComod V ≪≫
    ((Canon.AlgebraicRep.tensorFunctor _).mapIso ((comodRepEquivalence k H).counitIso.app
      (Canon.HomAlgebra.conjRep k H Γ))).app ((comodToRep k H).obj V)

/-- The isomorphism of representations is the identity map. -/
theorem repIso_apply (V : Comod.{u, u, u} k H) (x : Canon.HomAlgebra k H Γ ⊗[k] V.carrier) :
    (repIso Γ V).hom.hom x = x :=
  LinearMap.congr_fun (f := (repIso Γ V).hom.hom) (g := LinearMap.id)
    (TensorProduct.ext' fun _ _ => rfl) x

/-- **Free equivariant modules.**  The free equivariant module of the proofs on a representation is
the official one. -/
def freeObjIso (V : Comod.{u, u, u} k H) : (equivalence k H Γ).inverse.obj
      (EquivariantModule.freeObj (isAlgebraCoaction_conjugation k H Γ) V) ≅
    Canon.EquivariantModule.freeObj Γ ((comodRepEquivalence k H).functor.obj V) :=
  Canon.EquivariantModule.isoMk (repIso Γ V) fun a x =>
    (repIso_apply Γ V _).trans
      (congrArg (fun y : Canon.HomAlgebra k H Γ ⊗[k] V.carrier => a • y) (repIso_apply Γ V x).symm)

/-- The isomorphism of the free equivariant modules is the identity map. -/
theorem freeObjIso_tmul (V : Comod.{u, u, u} k H) (a : Canon.HomAlgebra k H Γ) (v : V.carrier) :
    (freeObjIso Γ V).hom.hom.hom (a ⊗ₜ v) = a ⊗ₜ v :=
  rfl

variable (k H)

/-- **Free equivariant modules as a functor.**  The functor of the proofs is the official one. -/
def freeIso : EquivariantModule.free (isAlgebraCoaction_conjugation k H Γ) ⋙
      (equivalence k H Γ).inverse ≅
    (comodRepEquivalence k H).functor ⋙ Canon.EquivariantModule.free k H Γ :=
  NatIso.ofComponents (freeObjIso Γ) fun {V W} f =>
    Canon.EquivariantModule.hom_ext (TensorProduct.ext' fun a v =>
      (freeObjIso_tmul Γ W a (Comod.Hom.toLinearMap f v)).trans
        (congrArg (((comodRepEquivalence k H).functor ⋙
          Canon.EquivariantModule.free k H Γ).map f).hom.hom (freeObjIso_tmul Γ V a v)).symm)

end Published3.Links.FreeEquivariantModule
