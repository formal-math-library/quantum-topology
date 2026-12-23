import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.DerivedGeometry.Descent
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex

/-!
# Restriction of mapping spaces along left anodyne maps

Restriction of the spaces of maps over the base into a left fibration along a left anodyne map is
a trivial fibration.  For the inclusion of the corepresenting point this is the Yoneda lemma for
left fibrations.

## Main results

* `FurtherTheory.PrestackYoneda.trivialFibrations_mapOver_precomp`.
* `FurtherTheory.PrestackYoneda.trivialFibrations_overSHomPrecomp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat SSet

namespace FurtherTheory.PrestackYoneda

/-- Restriction of maps over the base into a left fibration along a left anodyne map is a trivial
fibration. -/
theorem trivialFibrations_mapOver_precomp {X T A B : SSet.{u}} {q : X ⟶ T} (hq : leftFibrations q)
    (i : A ⟶ B) (hc : leftAnodyne i) {g : A ⟶ T} {h : B ⟶ T} (hi : i ≫ h = g) :
    trivialFibrations (mapOver.precomp i hi q) := by
  intro Z W j hj
  have : Mono j := hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι' _ hc) (fst B W ≫ h)
    ((A ◁ bot) ≫ mapOver.ev g q) ((B ◁ top) ≫ mapOver.ev h q)
    (by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hi])
    (by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc])
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc])
  refine ⟨⟨⟨mapOver.curry h q L hL, ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hLv]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hLu]

/-- Restriction of the mapping spaces over `C` into a left fibration along a left anodyne map is
a trivial fibration. -/
theorem trivialFibrations_overSHomPrecomp {C : SSet.{u}} {T T' W : Over C}
    (hW : leftFibrations W.hom) (g : T ⟶ T') (hg : leftAnodyne g.left) :
    trivialFibrations (overSHomPrecomp g W) := by
  refine ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff ?_).2
    (trivialFibrations_mapOver_precomp hW g.left hg (Over.w g))
  refine Arrow.isoMk (overSHomIsoMapOver T' W) (overSHomIsoMapOver T W) ?_
  ext n a
  apply Subtype.ext
  ext m z
  rfl

end FurtherTheory.PrestackYoneda
