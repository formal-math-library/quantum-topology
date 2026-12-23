import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Proofs.AdjunctionUnit

/-!
# Universal arrows along a square of equivalences

A functor `J` that corresponds under equivalences `T` of the sources and `E` of the targets to a
functor `G` with a left adjoint has a universal arrow out of every object.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_isUniversalArrow_of_equivalences`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FurtherTheorems.PerfectTransforms

attribute [local instance] TwoCells.homCategoryQCat

/-- **Universal arrows exist along a square of equivalences.** -/
theorem exists_isUniversalArrow_of_equivalences {K L M N : QCat.{u}} {F : N ⟶ K} {G : K ⟶ N}
    (adj : InfinityCat.Adjunction F G) {T : K ⟶ L} {J : L ⟶ M} {E : N ⟶ M}
    (hT : IsEquivalence T.hom) (hE : IsEquivalence E.hom)
    (h : AreNaturallyEquivalent (T.hom ≫ J.hom) (G.hom ≫ E.hom)) (x : M.obj _⦋0⦌) :
    ∃ (d : L.obj _⦋0⦌) (e : Edge x (J.hom.app _ d)), IsUniversalArrow J.hom e := by
  obtain ⟨T', ⟨aT⟩, -, -, ⟨εT⟩⟩ := exists_adjoints_of_isEquivalence hT
  obtain ⟨E', -, ⟨aE⟩, -, -⟩ := exists_adjoints_of_isEquivalence hE
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory F G).1 ⟨adj⟩
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent (f := T ≫ J) (g := G ≫ E) h
  obtain ⟨b⟩ := ((aE.comp a).comp aT).nonempty_of_isoRight (Bicategory.whiskerLeftIso T' j.symm ≪≫
    (Bicategory.associator T' T J).symm ≪≫ Bicategory.whiskerRightIso εT J ≪≫
      Bicategory.leftUnitor J)
  obtain ⟨adj'⟩ := (Adjunction.nonempty_iff_bicategory _ J).2 ⟨b⟩
  obtain ⟨e, -, he⟩ := adj'.isUnitTransformation_unit.2.2 x
  exact ⟨_, e, he⟩

end FurtherTheorems.PerfectTransforms
