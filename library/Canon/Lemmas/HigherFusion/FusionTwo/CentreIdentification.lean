import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.TensorCat.Centralizer.Subcategory

/-!
# Identifications of the Müger centre with super vector spaces

A nondegenerate braided fusion category over `sVect` is a braided fusion category with an
equivalence of `sVect` with its Müger centre.  The library records the composite of this
equivalence with the inclusion of the centre; here the two are compared.

## Main results

* `HigherFusion.SVectNondegenerate.exists_equivalence_iff`: the functors to a braided category that
  identify `sVect` with the Müger centre are the braided linear equivalences with it.
-/

universe u v w

open CategoryTheory MonoidalCategory

namespace HigherFusion.SVectNondegenerate

open TensorCat

variable {k : Type u} [Field k]

/-- **Identifications of the Müger centre.**  A braided linear functor from `sVect` is full and
faithful with the Müger centre as essential image if and only if it is, up to a monoidal
isomorphism, a braided linear equivalence of `sVect` with the Müger centre followed by the
inclusion. -/
theorem exists_equivalence_iff {B : Type w} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] (F : (SuperVec k).1 ⥤ B) [F.Braided] [F.Additive]
    [F.Linear k] :
    (∃ (G : (SuperVec k).1 ⥤ (mugerCenter B).FullSubcategory) (_ : G.Braided)
      (i : G ⋙ (mugerCenter B).ι ≅ F), (G.Additive ∧ G.Linear k) ∧ G.IsEquivalence ∧
        NatTrans.IsMonoidal i.hom) ↔
      (F.Full ∧ F.Faithful) ∧ F.essImage = mugerCenter B := by
  refine ⟨fun ⟨G, _, i, _, _, _⟩ => ⟨⟨.of_iso i, .of_iso i⟩, ?_⟩, fun ⟨⟨_, _⟩, h⟩ => ?_⟩
  · ext Y
    refine ⟨fun ⟨V, ⟨e⟩⟩ => (mugerCenter B).prop_of_iso (i.app V ≪≫ e) (G.obj V).property,
      fun hY => ⟨G.objPreimage ⟨Y, hY⟩, ⟨(i.app _).symm ≪≫
        (mugerCenter B).ι.mapIso (G.objObjPreimageIso ⟨Y, hY⟩)⟩⟩⟩
  · have hF (V : (SuperVec k).1) : mugerCenter B (F.obj V) := h ▸ F.obj_mem_essImage V
    let _ := SubcategoryLift.monoidal (mugerCenter B) F hF
    have := SubcategoryLift.additive (mugerCenter B) F hF
    have := SubcategoryLift.linear (k := k) (mugerCenter B) F hF
    have : ((mugerCenter B).lift F hF).EssSurj :=
      ⟨fun Y => ((congrFun h Y.obj).mpr Y.property).elim fun V ⟨e⟩ =>
        ⟨V, ⟨(mugerCenter B).isoMk e⟩⟩⟩
    refine ⟨(mugerCenter B).lift F hF,
      { braided V W := (mugerCenter B).hom_ext (Functor.LaxBraided.braided (F := F) V W) },
      Iso.refl _, ⟨inferInstance, inferInstance⟩, { }, ?_, fun V W => ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · change (𝟙 _ ≫ Functor.LaxMonoidal.μ F V W) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ F V W
      simp

end HigherFusion.SVectNondegenerate
