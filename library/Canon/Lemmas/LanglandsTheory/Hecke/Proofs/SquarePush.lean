import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor

/-!
# Universal left adjointability along squares of operations

When a square of operations is a pullback of objects over reduced algebras, the transport along
one side is the base change of that along the opposite side, so its map of de Rham prestacks is
universally left adjointable with that one.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_transport_of_isObjectPullback`
-/

universe u v

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (fiberProductSnd)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {x y u' v' : B} {e : x ⟶ y} {f : x ⟶ u'} {e' : u' ⟶ v'} {f' : y ⟶ v'}

/-- **Transport along a pulled back side is universally left adjointable** with that along the
side it is pulled back from. -/
theorem isUniversallyLeftAdjointable_transport_of_isObjectPullback (hsq : f ≫ e' = e ≫ f')
    (H : IsObjectPullback p e f e' f')
    (hU : IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac e'))) :
    IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac e)) := by
  let Φ := squareFunctor hlift hfac hsq
  let S := fiberProductSnd (operationTransport p hlift hfac e')
    ((operationTransport p hlift hfac f').comp (BasedFunctor.id _))
  have hΦ : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap Φ) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R hR => isEquivalence_fiber_squareFunctor hlift hfac hsq H R hR
  have hS : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap S) :=
    isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hU _
  have he : ClassicalPrestack.deRhamMap (operationTransport p hlift hfac e) =
      ClassicalPrestack.deRhamMap Φ ≫ ClassicalPrestack.deRhamMap S :=
    LanglandsSpectral.deRhamMap_comp' Φ S
  rw [he, isUniversallyLeftAdjointable_iff_forall]
  exact fun A t => (hasKeptUniversalArrows_comp_iff hΦ (ClassicalPrestack.deRhamMap S) t).2
    (isUniversallyLeftAdjointable_iff_forall.1 hS A t)

end LanglandsTheory.Hecke

end
