import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Charts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RegularSystem

/-!
# The global sections of a direct image under a smooth map

The inverse image of a constant Weil sheaf under a smooth map of quotient stacks is constant. The
regular Weil sheaf represents the global sections. So the global sections of the direct image of a
Weil sheaf are its global sections, with the same action of the Weil group.

## Main definitions

* `FurtherNotions.WebsterWilliamson.inverseImageConstantIso F hφ θ`: the inverse image of a constant
  Weil sheaf.
* `FurtherNotions.WebsterWilliamson.pullbackHom F hφ R`: the inverse image of global sections.
* `FurtherNotions.WebsterWilliamson.directSectionsHom F hφ R`: the global sections of the direct image.
-/

open CategoryTheory Functor WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)

/-- The inverse image of a constant Weil sheaf is the constant Weil sheaf with the same action of
the Frobenius automorphism. -/
def inverseImageConstantIso {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) :
    (Weil.inverseImage F hφ R).obj (Weil.constantSystem T F θ) ≅ Weil.constantSystem S F θ :=
  let e : Weil.constantSheaf T F R ⋙ Weil.sheafInverseImage F hφ R ≅ Weil.constantSheaf S F R :=
    NatIso.ofComponents fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents fun p ↦
        Iso.refl (ModuleCat.of R (LocallyConstant (PrimeSpectrum p.unop.ring) M)))
  ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (isoWhiskerLeft M e)
    (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      ModuleCat.hom_ext (LinearMap.ext fun
        (_ : LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m)) ↦
          LocallyConstant.ext fun _ ↦ rfl))))))

variable (R : Type) [CommRing R]

variable {R} in
/-- The inverse image of the global sections of a Weil sheaf under a smooth map. -/
def pullbackSections (V : WeilSystem T F R) : Weil.globalSections V.obj.a →ₗ[R]
    Weil.globalSections ((Weil.inverseImage F hφ R).obj V).obj.a where
  toFun s := ⟨fun m p ↦ s.1 m ((lisseMap F hφ).op.obj p),
    fun m _ _ f ↦ s.2.1 m ((lisseMap F hφ).op.map f), fun _ _ f _ ↦ s.2.2 f _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Weil.globalSections in
/-- The inverse image of global sections under a smooth map commutes with the Weil group. -/
def pullbackHom : Weil.pushforward T F R ⟶ Weil.inverseImage F hφ R ⋙ Weil.pushforward S F R where
  app V := Rep.ofHom ⟨pullbackSections F hφ V, fun g ↦ LinearMap.ext fun s ↦
    Representation.map_apply_of_generator (f := pullbackSections F hφ V) (fun s ↦ by
      rw [representation_generator, representation_generator]
      rfl) g s⟩
  naturality _ _ _ := rfl

/-- The global sections of the direct image of a Weil sheaf as global sections of the sheaf. -/
def directSectionsHom :
    (Weil.inverseImage F hφ R).rightAdjoint ⋙ Weil.pushforward T F R ⟶ Weil.pushforward S F R :=
  whiskerLeft (Weil.inverseImage F hφ R).rightAdjoint (pullbackHom F hφ R) ≫
    whiskerRight (Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)).counit
      (Weil.pushforward S F R)

instance : IsIso (directSectionsHom F hφ R) := by
  let adj := Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)
  let e := inverseImageConstantIso F hφ (Weil.translationAut R)
  have key (V : WeilSystem S F R) : IsIso ((directSectionsHom F hφ R).app V) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ((Function.Bijective.of_comp_iff _
      (Weil.bijective_map_regularSection ((Weil.inverseImage F hφ R).rightAdjoint.obj V))).1 ?_)
    refine Eq.mp (congrArg Function.Bijective (funext fun g ↦ ?_))
      ((Weil.bijective_map_regularSection V).comp
        ((adj.homEquiv _ _).symm.trans e.homFromEquiv).bijective)
    change (Weil.pushforward S F R).map (e.inv ≫ (adj.homEquiv _ _).symm g) _ = _
    rw [adj.homEquiv_counit]
    rfl
  exact NatIso.isIso_of_isIso_app _

end FurtherNotions.WebsterWilliamson
