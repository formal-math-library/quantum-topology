import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardPlanes
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDotLifts
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardValues

/-!
# Isotopies of discs and the category of comodules

A proof about factorization homology uses isotopies of discs and a linear category of comodules of
its own.  This file compares them with the official ones.

## Main results

* `Published3.Links.DiscIsotopies.dotAssocPath_eq`: two discs attached in turn at a marked point.
* `Published3.Links.DiscIsotopies.planesFullTurnPath_eq`: the full turn of a disc.
* `Published3.Links.DiscIsotopies.comodPr_eq`: the linear category of comodules.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology FactorizationHomology.Bridge
open scoped unitInterval TensorProduct

universe w u

namespace Published3.Links.DiscIsotopies

/-- **Two discs attached in turn.** When the mark of the plane is forgotten, the isotopy of the
proof from two discs attached in turn at the marked point to their product attached is the official
associativity isotopy of the attachment to the plane, run backwards. -/
theorem dotAssocPath_eq (t : I) :
    Mfld2Op.attachAssocPath (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id t =
      eqToHom forgetFam_obj_triple.symm ≫
        forgetFam.map (dotAssocPath.{w} (unitInterval.symm t)).1 ≫ eqToHom forgetFam_obj_one :=
  (conj_eqToHom_iff_heq _ _ forgetFam_obj_triple.symm forgetFam_obj_one.symm).2
    (forgetFam_dotAssocPath_symm t).symm

/-- **The full turn of a disc.** At every time the full turn of the proof is the official full turn
of the plane around its origin. -/
theorem planesFullTurnPath_eq (t : I) : planesFullTurnPath.{u} t = Mfld2Op.centreTurn.{u} t :=
  Fam.Hom.ofCopies_congr (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (funext fun _ => rfl) (fun _ => Surface.injective_forget_map_planeHom _ _ _ _)
    (Disk2Op.rotationIsotopy t).disjoint_range
    (fun _ => Surface.injective_forget_map_planeHom _ _ _ _)
    fun i i' h => absurd (Subsingleton.elim i i') h

/-- **Comodules.** The linear category `comodPr k H` has the official comodules over the Hopf
algebra `H` as objects, and a linear map is a morphism of it exactly when it commutes with the
coactions. -/
theorem comodPr_eq (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H] :
    (comodPr k H : Type (w + 1)) = Comod.{w, w, w} k H ∧
      ∀ (M N : Comod.{w, w, w} k H) (f : M →ₗ[k] N),
        (∃ g : (M : comodPr k H) ⟶ (N : comodPr k H), Comod.Hom.toLinearMap g = f) ↔
          N.coact ∘ₗ f = f.rTensor H ∘ₗ M.coact :=
  ⟨rfl, fun _ _ f => ⟨fun ⟨g, h⟩ => h ▸ Comod.Hom.comm g, fun h => ⟨Comod.ofHom f h, rfl⟩⟩⟩

end Published3.Links.DiscIsotopies
