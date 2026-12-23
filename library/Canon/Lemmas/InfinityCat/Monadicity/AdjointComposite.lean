/-
A functor equivalent over its target to a forgetful functor with a free functor.
-/
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The composite of a monadic functor with its left adjoint

Let `U : M ⟶ C` have a left adjoint `free` and let `e : D ⟶ M` be an equivalence with `e ≫ U`
naturally equivalent to `G : D ⟶ C`.  By uniqueness of adjoints a left adjoint `F` of `G` has
`F ≫ G` naturally equivalent to `free ≫ U`.

## Main results

* `InfinityCat.areNaturallyEquivalent_comp_of_adjunctions`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {C D M : SSet.QCat.{u}}

/-- Left adjoints of maps that correspond under an equivalence of their sources have naturally
equivalent composites with them. -/
theorem areNaturallyEquivalent_comp_of_adjunctions {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G)
    {e : D ⟶ M} (he : IsEquivalence e.hom) {free : C ⟶ M} {U : M ⟶ C}
    (adjU : Adjunction free U) (h : AreNaturallyEquivalent (e.hom ≫ U.hom) G.hom) :
    AreNaturallyEquivalent (free.hom ≫ U.hom) (F.hom ≫ G.hom) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory M.obj := M.property
  obtain ⟨g, ⟨age⟩, -, hge⟩ := exists_leftAdjoint_inverse he
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjU⟩
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := e ≫ U) (g := G) h
  obtain ⟨c⟩ := (b.comp age).nonempty_of_isoRight i
  let j := (Bicategory.conjugateIsoEquiv a c).symm (Iso.refl G)
  have hj : AreNaturallyEquivalent (free.hom ≫ g.hom) F.hom :=
    @areNaturallyEquivalent_of_isIso _ _ _ _ j.hom ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩
  refine AreNaturallyEquivalent.trans ?_ (hj.comp_right G.hom)
  refine AreNaturallyEquivalent.trans ?_
    (by simpa only [Category.assoc] using (h.comp_left g.hom).comp_left free.hom)
  simpa only [Category.assoc, Category.id_comp] using
    ((hge.comp_right U.hom).comp_left free.hom).symm

end InfinityCat
