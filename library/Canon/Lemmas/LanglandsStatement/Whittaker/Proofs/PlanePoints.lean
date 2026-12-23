import Canon.DerivedGeometry.AffineLinePrestack
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# The affine plane and the spectrum of polynomials in two variables

The map of an element of a functor on the points of its spectrum, and the functions on the affine
plane as the pullbacks of polynomials.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.planeToSpec`: the plane as the points of the spectrum.
* `DerivedGeometry.ClassicalPrestack.comp_pointFunctor`: functions on the points of a spectrum.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace DerivedGeometry.ClassicalPrestack

/-- **Maps into prestacks in sets are determined by their values on points.** -/
theorem basedFunctor_ext_obj {k : Type u} [CommRing k] {Y : ClassicalPrestack k}
    {F : CommAlgCat.{u} k ⥤ Type u} {χ χ' : Y.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory}
    (h : ∀ y : Y.obj, χ.obj y = χ'.obj y) : χ = χ' := by
  obtain ⟨G, hG⟩ := χ
  obtain ⟨G', hG'⟩ := χ'
  obtain rfl : G = G' := CategoryTheory.Functor.ext h fun y y' m =>
    CategoryOfElements.ext _ _ _ ((Functor.congr_hom hG m).trans (Eq.symm (by
      change (ofFunctor F).p.map (eqToHom (h y) ≫ G'.map m ≫ eqToHom (h y').symm) = _
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
        show (ofFunctor F).p.map (G'.map m) = _ from Functor.congr_hom hG' m]
      simp)))
  rfl

/-- The map of an element of a functor, on a point of its spectrum, is the image of the element. -/
theorem pointFunctor_obj {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type u}
    (a : (ofFunctor F).obj) {S : CommAlgCat.{u} k} (φ : (ofFunctor F).p.obj a ⟶ S) :
    (pointFunctor (ofFunctor F) (𝟙 (pointSpec a))).obj ⟨S, (algSpec (CommRingCat.of k)).map φ.op⟩ =
      (⟨S, F.map φ a.2⟩ : F.Elements) := by
  have key : ∀ w : ((ofFunctor F).mapsFrom a).Elements,
      (sliceToScheme (ofFunctor F) (𝟙 (pointSpec a))).obj w =
        ⟨S, (algSpec (CommRingCat.of k)).map φ.op⟩ → w.1 = (⟨S, F.map φ a.2⟩ : F.Elements) := by
    rintro ⟨⟨S', y⟩, ⟨m⟩⟩ h
    obtain rfl : S' = S := congrArg Sigma.fst h
    have h' : (algSpec (CommRingCat.of k)).map ((ofFunctor F).p.map m).op ≫ 𝟙 _ =
        (algSpec (CommRingCat.of k)).map φ.op := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : (ofFunctor F).p.map m = φ := congrArg Quiver.Hom.unop
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
        ((Category.comp_id _).symm.trans h'))
    exact congrArg (Sigma.mk S') m.2.symm
  exact key _ (Functor.congr_obj (sliceSection_comp (ofFunctor F) (𝟙 (pointSpec a))) _)

/-- The map of an element of a functor, on points that are maps to its spectrum. -/
theorem comp_pointFunctor {k : Type u} [Field k] {F F' : CommAlgCat.{u} k ⥤ Type u}
    (a : (ofFunctor F).obj)
    (γ : F' ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj (pointSpec a)) (χ : F' ⟶ F)
    (h : ∀ (S : CommAlgCat.{u} k) (x : F'.obj S), ∃ φ : (ofFunctor F).p.obj a ⟶ S,
      γ.app S x = (algSpec (CommRingCat.of k)).map φ.op ∧ χ.app S x = F.map φ a.2) :
    BasedFunctor.comp (ofFunctorMap γ) (pointFunctor (ofFunctor F) (𝟙 (pointSpec a))) =
      ofFunctorMap χ :=
  basedFunctor_ext_obj fun ⟨S, x⟩ => by
    obtain ⟨φ, h₁, h₂⟩ := h S x
    refine Eq.trans ?_ ((pointFunctor_obj a φ).trans (congrArg (Sigma.mk S) h₂.symm))
    exact congrArg (pointFunctor (ofFunctor F) (𝟙 (pointSpec a))).obj (congrArg (Sigma.mk S) h₁)

/-- The affine plane as the points of the spectrum of polynomials in two variables. -/
def planeToSpec (k : Type u) [Field k] :
    FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) ⟶
      (Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 2) k)))) where
  app S := ↾fun x : S × S => (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (MvPolynomial.aeval ![x.1, x.2])).op
  naturality S T f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (Functor.map_comp (algSpec (CommRingCat.of k)) f.op
      (CommAlgCat.ofHom (MvPolynomial.aeval ![x.1, x.2])).op)
    refine congrArg (fun φ => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op φ))
      (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_))
    refine (MvPolynomial.aeval_X _ i).trans
      (Eq.trans ?_ (congrArg f.hom (MvPolynomial.aeval_X ![x.1, x.2] i)).symm)
    fin_cases i <;> rfl

end DerivedGeometry.ClassicalPrestack

end
