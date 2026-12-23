import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems

/-!
# Closed subschemes as closed substacks

A closed subscheme of an affine scheme is an affine scheme, and a closed substack given by
equations. So there are two direct images of Weil sheaves. They agree.

## Main definitions

* `RefinedNotions.closedSubscheme I`: the map from the closed substack to the affine scheme.
* `RefinedNotions.closedChartImageIso`: the direct images agree.
-/

open CategoryTheory FurtherNotions.WebsterWilliamson WebsterWilliamson QuotientStack

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k B] (I : Ideal B)

/-- The points of a closed subscheme are its points as a closed substack. -/
theorem isIsomorphism_ofPoint_idealPoint : IsIsomorphism (ofPoint (idealPoint (k := k) I)) := by
  intro A _ _
  refine ⟨⟨fun _ _ _ ↦ rfl, fun g ↦ ⟨1, rfl⟩⟩, fun f g h ↦ ?_, fun y ↦ ?_⟩
  · exact Ideal.Quotient.algHom_ext _ (congrArg Subtype.val h)
  · let y' : B →ₐ[k] A := y.1
    have hy (b : B) (hb : b ∈ I) : y' b = 0 :=
      (Submodule.mem_bot A).1 (y.2.le (Ideal.mem_map_of_mem y' hb))
    exact ⟨Ideal.Quotient.liftₐ I y' hy, Subtype.ext (Ideal.Quotient.liftₐ_comp I y' hy)⟩

/-- The map from a closed subscheme, as a closed substack, to the affine scheme. -/
abbrev closedSubscheme : Map (idealEquations (k := k) I).closedStack (affineStack k (B ⧸ I)) :=
  inverseMap (isIsomorphism_ofPoint_idealPoint I)

theorem isSmooth_closedSubscheme : (closedSubscheme (k := k) I).IsSmooth :=
  (isIsomorphism_inverseMap (isIsomorphism_ofPoint_idealPoint I)).isEquivalence.isSmooth

theorem onPoints_closedSubscheme :
    (closedSubscheme I).onPoints (idealPoint (k := k) I) = identityPoint k (B ⧸ I) :=
  (Equiv.symm_apply_eq (.ofBijective _ (isIsomorphism_ofPoint_idealPoint I _).2)).2 rfl

variable (F : Type) [Field F] [Algebra k F] (R : Type) [CommRing R]

section

variable [Algebra.IsSeparable k F]

/-- The inverse image for the identity of an affine scheme. -/
def sheafInverseImageIdIso (h : (affineMap (AlgHom.id k B)).IsSmooth) :
    Weil.sheafInverseImage F h R ≅ 𝟭 _ :=
  NatIso.ofComponents fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun p ↦ Iso.refl _)

/-- The inverse image for the identity of an affine scheme. -/
def inverseImageIdIso [Fintype k] [Algebra.IsAlgebraic k F]
    (h : (affineMap (AlgHom.id k B)).IsSmooth) : Weil.inverseImage F h R ≅ 𝟭 _ :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (Functor.isoWhiskerLeft V.obj.a (sheafInverseImageIdIso F R h)) (NatTrans.ext (funext fun _ ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext
        (LinearMap.ext fun _ ↦ rfl))))))) fun f ↦ ObjectProperty.hom_ext _
          (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦
            (sheafInverseImageIdIso F R h).hom.naturality (f.hom.f.app n))))

end

/-- The two direct images of sheaves from a closed subscheme agree. -/
def closedChartImageIso [Fintype k] [Algebra.IsAlgebraic k F] :
    Weil.chartImage F (I := I) (x := identityPoint k (B ⧸ I)) isSmooth_identityPoint R ≅
      Weil.inverseImage F (isSmooth_closedSubscheme I) R ⋙
        Weil.chartImage F (isSmooth_idealPoint I) R :=
  have hu : (AlgHom.id k B).toRingHom.FormallySmooth := .of_bijective Function.bijective_id
  Functor.isoWhiskerLeft (Weil.chartImage F isSmooth_identityPoint R)
      (inverseImageIdIso F R (isSmooth_affineMap hu)).symm ≪≫
    chartImageBaseChange F hu (Ideal.map_id I) (isSmooth_closedSubscheme I)
      (x := identityPoint k (B ⧸ I)) (isSmooth_identityPoint) (isSmooth_idealPoint I) (g := 1)
        ((one_smul _ _).trans ((onPoints_closedSubscheme I).trans
          (Ideal.Quotient.algHom_ext _ rfl))) R

end RefinedNotions
