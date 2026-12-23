/-
Restriction of representations along a morphism of involutory Hopf algebras is a pivotal
functor.
-/
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.TensorCat.PivotalFunctor
import Canon.TensorCat.TwistPivotal

/-!
# Restriction along a morphism of Hopf algebras and pivotal structures

Restriction along a morphism of bialgebras `φ : A → B` is monoidal with identity coherence maps
(`Hopf.FDRep.restrictMonoidal`). As `φ` commutes with the antipodes, it sends dual to dual.

* `HandleCalculus.isPivotalFunctor_restrict`: it is pivotal for the pivotal structure of `φ g`
  on `B` and any pivotal structure on `A` given by `g`.
* `HandleCalculus.isPivotalFunctor_restrict_twistPivotal`: the case of the pivotal structure
  `u ∘ θ` of the Drinfeld element of a quasitriangular `A` and of `1` on `B`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace HandleCalculus

universe u

variable {k A B : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]

/-- The identity of the dual space is a morphism from the restriction of the dual to the dual of
the restriction. -/
theorem isRepHom_id_dual_restrict (φ : A →ₐc[k] B) (X : Hopf.FDRep k B) :
    Hopf.IsRepHom ((Hopf.dualRep X.ρ).comp (φ : A →ₐ[k] B))
      (Hopf.dualRep (X.ρ.comp (φ : A →ₐ[k] B)))
      (LinearMap.id : Module.Dual k X.V →ₗ[k] Module.Dual k X.V) := fun a => by
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  simp [Hopf.dualRep_apply, Hopf.bialgHom_antipode]

/-- Restriction along a morphism of Hopf algebras is pivotal for a pivotal structure on `A`
whose maps are the actions of the element `g` and the structure of the pivotal element `φ g`
on `B`. -/
theorem isPivotalFunctor_restrict (φ : A →ₐc[k] B) [PivotalCategoryB (Hopf.FDRep k A)] (g : A)
    (hA : ∀ M : Hopf.FDRep k A,
      (PivotalCategoryB.pivotalIso M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g)
    {g' : B} (hg' : Hopf.IsPivotalElem k g') (hgg' : φ g = g') :
    letI : PivotalCategoryB (Hopf.FDRep k B) := Hopf.FDRep.pivotalCategory hg'
    TensorCat.IsPivotalFunctor (Hopf.FDRep.restrict (φ : A →ₐ[k] B)) := by
  let := Hopf.FDRep.pivotalCategory hg'
  intro X
  refine ⟨⟨(LinearMap.id : Module.Dual k X.V →ₗ[k] Module.Dual k X.V),
    isRepHom_id_dual_restrict φ X⟩, ?_, ?_⟩
  · exact Hopf.FDRep.hom_ext (TensorProduct.ext' fun f x => rfl)
  · refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun x (f : Module.Dual k X.V) => ?_)
    change (show Module.Dual k (Module.Dual k X.V) from
          (PivotalCategoryB.pivotalIso
            ((Hopf.FDRep.restrict (φ : A →ₐ[k] B)).obj X)).hom.1 x) f =
      (show Module.Dual k (Module.Dual k X.V) from (Hopf.FDRep.pivotalIso hg' X).hom.1 x) f
    rw [hA, Hopf.FDRep.pivotalIso_hom_val, ← hgg']
    rfl

/-- The pivotal structure `u ∘ θ` of the twist of the Drinfeld element is the canonical map to
the double dual. -/
theorem twistPivotal_drinfeldElement_hom_val {R : A ⊗[k] A}
    (hu : Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R)) (M : Hopf.FDRep k A) :
    letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hu).1.1
    ((TensorCat.twistPivotal (Hopf.FDRep.ribbonCategory hu).1.2
      (Hopf.FDRep.ribbonCategory hu).2.1).pivotalIso M).hom.1 =
      Module.Dual.eval k M.V ∘ₗ M.ρ 1 := by
  let : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hu).1.1
  change (TensorCat.drinfeldMorphism M).1 ∘ₗ
    M.ρ (Ring.inverse (Hopf.drinfeldElement k R)) = _
  rw [Hopf.FDRep.drinfeldMorphism_val_of_braiding R M rfl, LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp, ← map_mul, Ring.mul_inverse_cancel _ hu.isUnit_ribbon]

/-- Restriction along a morphism from a Hopf algebra whose Drinfeld element is a ribbon element
is pivotal from the structure of `1` to that of the twist. -/
theorem isPivotalFunctor_restrict_twistPivotal (φ : A →ₐc[k] B) {R : A ⊗[k] A}
    (hu : Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R))
    (hg : Hopf.IsPivotalElem k (1 : B)) :
    letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hu).1.1
    letI : PivotalCategoryB (Hopf.FDRep k A) :=
      TensorCat.twistPivotal (Hopf.FDRep.ribbonCategory hu).1.2
        (Hopf.FDRep.ribbonCategory hu).2.1
    letI : PivotalCategoryB (Hopf.FDRep k B) := Hopf.FDRep.pivotalCategory hg
    TensorCat.IsPivotalFunctor (Hopf.FDRep.restrict (φ : A →ₐ[k] B)) :=
  letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hu).1.1
  letI : PivotalCategoryB (Hopf.FDRep k A) :=
    TensorCat.twistPivotal (Hopf.FDRep.ribbonCategory hu).1.2
      (Hopf.FDRep.ribbonCategory hu).2.1
  isPivotalFunctor_restrict φ 1 (twistPivotal_drinfeldElement_hom_val hu) hg (map_one φ)

end HandleCalculus
