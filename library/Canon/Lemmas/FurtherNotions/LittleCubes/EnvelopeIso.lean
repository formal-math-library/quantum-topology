/-
The envelopes of isomorphic ∞-operads.
-/
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# The envelopes of isomorphic ∞-operads

The symmetric monoidal envelope of an ∞-operad consists of its objects with an active map of pointed
finite sets.  An isomorphism of ∞-operads keeps the map, so the envelopes are isomorphic too.

## Main result

* `FurtherNotions.exists_iso_envelope`: the isomorphism, over pointed finite sets.
-/

universe u

open CategoryTheory Limits SSet

namespace FurtherNotions

/-- The envelopes of isomorphic ∞-operads are isomorphic over pointed finite sets. -/
theorem exists_iso_envelope {O O' : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {p' : O' ⟶ finPointedNerve.{u}} (e : O ≅ O') (h : e.hom ≫ p' = p) :
    ∃ θ : symmetricMonoidalEnvelope p ≅ symmetricMonoidalEnvelope p',
      θ.hom ≫ symmetricMonoidalEnvelope.proj p' = symmetricMonoidalEnvelope.proj p := by
  let f := pullback.map p ((activeArrowCategory (𝟙 finPointedNerve.{u})).ι ≫ evalArrow _ 0) p'
    ((activeArrowCategory (𝟙 finPointedNerve.{u})).ι ≫ evalArrow _ 0) e.hom (𝟙 _) (𝟙 _)
    (by rw [h, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp])
  have : IsIso f := pullback.map_isIso _ _ _ _ _ _ _ _ _
  refine ⟨@asIso _ _ _ _ f this, (pullback.lift_snd_assoc _ _ _ _).trans ?_⟩
  rw [Category.comp_id]
  rfl

end FurtherNotions
