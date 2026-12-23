import Canon.Lemmas.BraidedDualizability.ProductExtension.CentralProduct
import Canon.Published3.TensorCat.CentrePairing

/-!
# Pairs of central objects in a Deligne–Kelly product

A central object `z` of a tensor category `C` and a central object `w` of a tensor category `D` give
the central object `z ⊠ w` of a Deligne–Kelly product of `C` and `D`. The proofs use the functor
`BraidedDualizability.ProductExtension.centerPairingOf` with its monoidal structure. It is the
official functor: the two have the same underlying objects, half-braidings and comparison morphisms.

## Main definitions

* `Published2.Links.CenterProduct.pairingIso`: the isomorphism of the two functors.

## Main results

* `Published2.Links.CenterProduct.pairingIso_hom_app`: it is the identity of every object `z ⊠ w`.
* `Published2.Links.CenterProduct.isMonoidal_pairingIso`: it respects the monoidal structures.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability BraidedDualizability.ProductExtension
open Published3 (centrePairing boxFunctor_μ boxHalfBraiding_app)

noncomputable section

namespace Published2.Links.CenterProduct

attribute [local instance] Published3.pairBraiding

variable {k : Type u} [Field k] {C D E : TensCat k} (B : TensCat.Product C D E)

/-- The two half-braidings of `z ⊠ w` agree. -/
theorem id_comm (p : Center C.carrier × Center D.carrier) (e : E.carrier) :
    𝟙 (B.functor.obj (p.1.1, p.2.1)) ▷ e ≫ (((centrePairing B).toFunctor.obj p).2.β e).hom =
      (((centerPairingOf B).obj p).2.β e).hom ≫ e ◁ 𝟙 (B.functor.obj (p.1.1, p.2.1)) :=
  halfBraiding_comm_of_dense (TensDual.isCocontDense_tensProduct B) _ _ _ (fun x =>
    id_comm_of_eq _ _ ((congrArg Iso.hom (boxHalfBraiding_app B p x)).trans
      (centerImageBraiding_β (TensDual.isCocontDense_tensProduct B)
        ((pairCenter C.carrier D.carrier).obj p) x).symm)) e

/-- The two functors that pair central objects are isomorphic. -/
def pairingIso : centerPairingOf B ≅ (centrePairing B).toFunctor :=
  NatIso.ofComponents
    (fun p => @Center.isoMk _ _ _ ((centerPairingOf B).obj p) ((centrePairing B).toFunctor.obj p)
      ⟨𝟙 (B.functor.obj (p.1.1, p.2.1)), id_comm B p⟩
        (inferInstance : IsIso (𝟙 (B.functor.obj (p.1.1, p.2.1)))))
    fun _ => Center.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The functors agree** for all tensor categories `C` and `D` with a Deligne–Kelly product: the
isomorphism is the identity of the object `z ⊠ w` for all central objects `z` and `w`. -/
theorem pairingIso_hom_app (p : Center C.carrier × Center D.carrier) :
    ((pairingIso B).hom.app p).f = 𝟙 (B.functor.obj (p.1.1, p.2.1)) :=
  rfl

/-- **The monoidal structures agree** for all tensor categories `C` and `D` with a Deligne–Kelly
product: the isomorphism that is the identity of every object `z ⊠ w` is monoidal. -/
theorem isMonoidal_pairingIso :
    letI := centerPairingOfMonoidal B
    NatTrans.IsMonoidal (pairingIso B).hom := by
  let _ := centerPairingOfMonoidal B
  constructor
  · refine Center.ext _ _ ((Category.comp_id _).trans ((centerPairingOf_ε B).trans ?_))
    exact ((congrArg (ε B.functor ≫ ·) (B.functor.map_id _)).trans (Category.comp_id _)).symm
  · intro p q
    refine Center.ext _ _ ((Category.comp_id _).trans ((centerPairingOf_μ B p q).trans ?_))
    exact ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      ((Category.id_comp _).trans (boxFunctor_μ B p q))).symm

end Published2.Links.CenterProduct
