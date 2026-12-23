/-
Strict fibre products of categories along isofibrations.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Strict fibre products and categorical pullbacks

The strict fibre product of two functors is the full subcategory of Mathlib's categorical pullback
(pairs of objects with an isomorphism of their images) on the isomorphisms that are identities. When
the second functor is an isofibration, the inclusion is an equivalence of categories.

## Main definitions

* `FurtherNotions.StrictPullback.toCategorical`: the inclusion.

## Main results

* `FurtherNotions.StrictPullback.fullyFaithfulToCategorical`: the inclusion is fully faithful.
* `FurtherNotions.StrictPullback.isEquivalence_toCategorical`: along an isofibration it is an
  equivalence.
-/

noncomputable section

namespace FurtherNotions.StrictPullback

open CategoryTheory Limits FieldTheoryResults

variable {A B C : Type*} [Category A] [Category B] [Category C] (F : A ⥤ B) (G : C ⥤ B)

/-- The functor from the strict fibre product to the categorical pullback: equal images are
isomorphic by the identity. -/
@[simps]
def toCategorical : StrictPullback F G ⥤ CategoricalPullback F G where
  obj x := ⟨x.fst, x.snd, eqToIso x.eq⟩
  map f := { fst := f.fst, snd := f.snd, w := f.w }

/-- The functor is fully faithful. -/
def fullyFaithfulToCategorical : (toCategorical F G).FullyFaithful where
  preimage f := { fst := f.fst, snd := f.snd, w := f.w }

/-- Along an isofibration a pair of objects with isomorphic images is isomorphic to a pair of
objects with equal images: the isomorphism lifts. -/
instance essSurj_toCategorical [IsIsofibration G] : (toCategorical F G).EssSurj where
  mem_essImage x := by
    obtain ⟨c, e, h, w⟩ := IsIsofibration.exists_lift (F := G) x.snd x.iso.symm
    refine ⟨⟨x.fst, c, h.symm⟩, ⟨(CategoricalPullback.mkIso (x := x)
      (y := (toCategorical F G).obj ⟨x.fst, c, h.symm⟩) (Iso.refl _) e ?_).symm⟩⟩
    have w' : x.iso.hom ≫ G.map e.hom ≫ eqToHom h = 𝟙 _ := by rw [w]; exact x.iso.hom_inv_id
    change F.map (𝟙 _) ≫ eqToHom h.symm = x.iso.hom ≫ G.map e.hom
    rw [F.map_id, Category.id_comp, ← cancel_mono (eqToHom h), Category.assoc, w',
      eqToHom_trans, eqToHom_refl]

/-- Along an isofibration the strict fibre product is equivalent to the categorical pullback. -/
theorem isEquivalence_toCategorical [IsIsofibration G] : (toCategorical F G).IsEquivalence where
  faithful := (fullyFaithfulToCategorical F G).faithful
  full := (fullyFaithfulToCategorical F G).full

end FurtherNotions.StrictPullback

end
