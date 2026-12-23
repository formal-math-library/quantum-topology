import Canon.Other.Proofs.Category.ObjectGrading
import Canon.Lemmas.FurtherTheory.RelativeModular.SemisimpleClass

/-!
# Semisimple full subcategories

The condition `Canon.IsSemisimpleSubcategory` on a class of objects of a linear category is that of
the official `FurtherTheory.IsSemisimpleClass` when the category is monoidal and the scalars are the
endomorphisms of its unit object: in the first an object is isomorphic to a direct sum of simple
objects, in the second it is itself the object of a direct sum.
-/

namespace Published3.Links

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The direct sum with an isomorphic object. -/
def biconeOfIso {J : Type*} {f : J → C} (b : Bicone f) {V : C} (e : V ≅ b.pt) : Bicone f where
  pt := V
  π j := e.hom ≫ b.π j
  ι j := b.ι j ≫ e.inv
  ι_π j j' := by simpa using b.ι_π j j'

/-- **Semisimple subcategories.** -/
theorem isSemisimpleSubcategory_iff (k : Type w) [Field k] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hu : ModifiedTrace.IsSimple k (𝟙_ C))
    (P : ObjectProperty C) :
    Canon.IsSemisimpleSubcategory k P ↔ FurtherTheory.IsSemisimpleClass k P := by
  rw [Supplements.isSemisimpleClass_iff_isSimple hu]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun V hV => ?_, fun V W hV hW hV' hW' => h₂ ⟨hV'⟩ ⟨hW'⟩ hV hW⟩
    obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := h₁ V hV
    refine ⟨n, f, biconeOfIso b e, rfl, ⟨⟨?_, ?_⟩⟩,
      fun i => ⟨(hf i).2, (hf i).1.bijective_smul_id⟩⟩
    · exact IsLimit.ofIsoLimit hb.isLimit (Cone.ext e.symm fun ⟨j⟩ => by simp [biconeOfIso])
    · exact IsColimit.ofIsoColimit hb.isColimit (Cocone.ext e.symm fun ⟨j⟩ => by simp [biconeOfIso])
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun V hV => ?_, fun hV hW hV' hW' => h₂ _ _ hV' hW' hV.1 hW.1⟩
    obtain ⟨n, f, b, rfl, hb, hf⟩ := h₁ V hV
    exact ⟨n, f, fun i => ⟨⟨(hf i).2⟩, (hf i).1⟩, b, hb, ⟨Iso.refl _⟩⟩

end Published3.Links
