/-
Locally presentable categories of orthogonal presheaves.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Extension
import Canon.Lemmas.FurtherNotions.KellyProduct.Orthogonal
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection

/-!
# The locally presentable category of the presheaves orthogonal to a small family

A small family of morphisms of presheaves of `k`-modules on a small category `D` determines a
locally presentable `k`-linear category `P` with a functor `D ⥤ P`, whose nerve is fully faithful
with the orthogonal presheaves as its essential image
(`FurtherNotions.KellyProduct.exists_localisation`).
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

namespace FurtherNotions.KellyProduct

variable (k : Type u) [Field k] {D : Type u} [SmallCategory D]

/-- For a small family of morphisms of presheaves on `D` there is a locally presentable category
under `D` whose nerve is the inclusion of the orthogonal presheaves. -/
theorem exists_localisation {I : Type u} {A B : I → Dᵒᵖ ⥤ ModuleCat.{u} k} (f : ∀ i, A i ⟶ B i) :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P) (t : D ⥤ P),
      IsLocallyPresentable.{u} P ∧ (nerve k t).Full ∧ (nerve k t).Faithful ∧
        ∀ F, (nerve k t).essImage F ↔ ∀ i, Function.Bijective fun g : B i ⟶ F => f i ≫ g := by
  have := isLocallyPresentable_moduleCat k
  obtain ⟨κ, _, _, hκ⟩ := exists_isCardinalPresentable (Sum.elim A B)
  let W := MorphismProperty.ofHoms f
  have hW ⦃X Y : Dᵒᵖ ⥤ ModuleCat.{u} k⦄ (g : X ⟶ Y) (hg : W g) :
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ := by
    obtain ⟨i⟩ := hg
    exact ⟨hκ (.inl i), hκ (.inr i)⟩
  have hP := W.isLocallyPresentable_isLocal κ hW
  have := W.isRightAdjoint_ι_isLocal κ hW
  let adj := Adjunction.ofIsRightAdjoint W.isLocal.ι
  have := adj.left_adjoint_additive
  have := TensorCat.linear_leftAdjoint (k := k) adj
  let e : nerve k (freeYoneda k D ⋙ W.isLocal.ι.leftAdjoint) ≅ W.isLocal.ι :=
    (nerveCompIso (freeYoneda k D) adj).trans
      ((Functor.isoWhiskerLeft _ (nerveFreeYonedaIso k)).trans (Functor.rightUnitor _))
  refine ⟨W.isLocal.FullSubcategory, inferInstance, inferInstance, inferInstance,
    freeYoneda k D ⋙ W.isLocal.ι.leftAdjoint, ⟨κ, inferInstance, hP⟩,
    Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm, fun F => ?_⟩
  rw [Functor.essImage_eq_of_natIso e]
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    exact fun j => W.isLocal.prop_of_iso i X.property _ ⟨j⟩
  · intro h
    exact ⟨⟨F, fun X Y g ⟨i⟩ => h i⟩, ⟨Iso.refl F⟩⟩

end FurtherNotions.KellyProduct
