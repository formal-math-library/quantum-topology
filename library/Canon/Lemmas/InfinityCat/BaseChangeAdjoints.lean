import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Adjoints of transports in a base change

In a base change of a coCartesian fibration the transport along an edge has a right adjoint when
the transport along its image has one, compatibly with the isomorphisms of the fibres, and a
fully faithful one when that is.

## Main results

* `InfinityCat.exists_adjunction_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
  [InnerFibration p] [InnerFibration p']

/-- **Transports of a base change have the right adjoints of the transports.** -/
theorem exists_adjunction_of_isPullback (sq : IsPullback t p' p g) {a b : S' _⦋0⦌}
    (f : SSet.Edge a b)
    {T : (⟨(fibre p (g.app _ a) : SSet.{u}), quasicategory_fibre p _⟩ : SSet.QCat.{u}) ⟶
      ⟨(fibre p (g.app _ b) : SSet.{u}), quasicategory_fibre p _⟩}
    {R : (⟨(fibre p (g.app _ b) : SSet.{u}), quasicategory_fibre p _⟩ : SSet.QCat.{u}) ⟶
      ⟨(fibre p (g.app _ a) : SSet.{u}), quasicategory_fibre p _⟩}
    (adj : InfinityCat.Adjunction T R) (hT : IsAssociatedFunctor p (f.map g) T.hom) :
    ∃ (T' : (⟨(fibre p' a : SSet.{u}), quasicategory_fibre p' _⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p' b : SSet.{u}), quasicategory_fibre p' _⟩)
      (R' : (⟨(fibre p' b : SSet.{u}), quasicategory_fibre p' _⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p' a : SSet.{u}), quasicategory_fibre p' _⟩)
      (adj' : InfinityCat.Adjunction T' R'), IsAssociatedFunctor p' f T'.hom ∧
        AreNaturallyEquivalent (R'.hom ≫ (fibreIsoOfIsPullback sq a).hom)
          ((fibreIsoOfIsPullback sq b).hom ≫ R.hom) ∧
        (IsIso adj.homotopyCategoryAdjunction.counit →
          IsIso adj'.homotopyCategoryAdjunction.counit) := by
  let C : SSet.QCat.{u} := ⟨(fibre p' a : SSet.{u}), quasicategory_fibre p' _⟩
  let D : SSet.QCat.{u} := ⟨(fibre p' b : SSet.{u}), quasicategory_fibre p' _⟩
  let ea := fibreIsoOfIsPullback sq a
  let eb := fibreIsoOfIsPullback sq b
  have := C.property
  have := D.property
  have := quasicategory_fibre p (g.app _ a)
  have := quasicategory_fibre p (g.app _ b)
  let T' : C ⟶ D := ObjectProperty.homMk (ea.hom ≫ T.hom ≫ eb.inv)
  let Φa : C ⟶ ⟨(fibre p (g.app _ a) : SSet.{u}), quasicategory_fibre p _⟩ :=
    ObjectProperty.homMk ea.hom
  let Φb : D ⟶ ⟨(fibre p (g.app _ b) : SSet.{u}), quasicategory_fibre p _⟩ :=
    ObjectProperty.homMk eb.hom
  have hΦa : IsEquivalence Φa.hom := isEquivalence_of_isIso ea.hom
  have hΦb : IsEquivalence Φb.hom := isEquivalence_of_isIso eb.hom
  obtain ⟨R', ⟨adj'⟩, hR⟩ := exists_rightAdjoint_square T' adj hΦa hΦb (by
    change AreNaturallyEquivalent ((ea.hom ≫ T.hom ≫ eb.inv) ≫ eb.hom) (ea.hom ≫ T.hom)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact areNaturallyEquivalent_refl _)
  refine ⟨T', R', adj', hT.of_isPullback sq f, hR, fun h => ?_⟩
  have ea' := isEquivalence_hoFunctor_map hΦa
  have eb' := isEquivalence_hoFunctor_map hΦb
  have : (hoFunctor.map R.hom).toFunctor.Full :=
    adj.homotopyCategoryAdjunction.fullyFaithfulROfIsIsoCounit.full
  have : (hoFunctor.map R.hom).toFunctor.Faithful :=
    adj.homotopyCategoryAdjunction.fullyFaithfulROfIsIsoCounit.faithful
  let i : (hoFunctor.map R'.hom).toFunctor ⋙ (hoFunctor.map Φa.hom).toFunctor ≅
      (hoFunctor.map Φb.hom).toFunctor ⋙ (hoFunctor.map R.hom).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R'.hom Φa.hom)).symm ≪≫
      hR.nonempty_iso_hoFunctor.some ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp Φb.hom R.hom))
  have h₁ : (hoFunctor.map R'.hom).toFunctor.Full := Functor.Full.of_comp_faithful_iso i
  have h₂ : (hoFunctor.map R'.hom).toFunctor.Faithful := Functor.Faithful.of_comp_iso i
  have : (HoCat.functor R').Full := h₁
  have : (HoCat.functor R').Faithful := h₂
  infer_instance

end InfinityCat
