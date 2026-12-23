/-
Deligne products of finite tensor categories in the proofs and the official ones.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Product

/-!
# Deligne products of finite tensor categories

The universal property `Canon.IsDeligneProduct` of the proofs and the official
`TensorCat.IsDeligneTensorProduct` are equivalent for all linear abelian categories: the first
states essential surjectivity and full faithfulness of the functor that the second says is an
equivalence.  So the data `Canon.FiniteTensorCat.ExternalProduct C D E` of the proofs, which present
a finite tensor category `E` as the Deligne product of `C` and `D`, are the official presentations
`TensorCat.FinTensorCat.Product`, for all finite tensor categories.

## Main statements

* `Published2.Links.TensorCat.isDeligneTensorProduct_iff`: the universal properties.
* `Published2.Links.TensorCat.externalProductEquiv`: the presentations.
-/

universe w

open CategoryTheory TensorCat

namespace Published2.Links.TensorCat

variable {k : Type w} [Field k]

/-- The two universal properties of a Deligne product are equivalent. -/
theorem isDeligneTensorProduct_iff {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M]
    {N : Type (w + 1)} [Category.{w} N] [Abelian N] [Linear k N]
    {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] {T : M ⥤ N ⥤ P} :
    IsDeligneTensorProduct k T ↔ Canon.IsDeligneProduct k T := by
  refine ⟨IsDeligneTensorProduct.toOther, fun h => ?_⟩
  have hT : IsRightExactBilinear k T := isRightExactBilinear_iff_other.2 h.isRightExactBilinear
  refine ⟨hT, ⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩
  let Φ := postcompBilinear k L T hT
  have hb (G G' : (rightExactLinear k P L).FullSubcategory) :=
    h.map_bijective L G.obj G'.obj (isRightExactLinear_iff_other.1 G.property)
      (isRightExactLinear_iff_other.1 G'.property)
  refine
    { faithful := ⟨fun {G G'} η θ e => ?_⟩
      full := ⟨fun {G G'} β => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
  · exact InducedCategory.hom_ext
      ((hb G G').1 (congrArg (fun q : Φ.obj G ⟶ Φ.obj G' => q.hom) e))
  · obtain ⟨η, hη⟩ := (hb G G').2 β.hom
    exact ⟨⟨η⟩, InducedCategory.hom_ext hη⟩
  · obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_iso L F.obj (isRightExactBilinear_iff_other.1 F.property)
    exact ⟨⟨G, isRightExactLinear_iff_other.2 hG⟩,
      ⟨(rightExactBilinear k M N L).isoMk e⟩⟩

/-- The presentations of `E` as the Deligne product of `C` and `D` in the proofs are the official
ones, with the same monoidal functor `C × D ⥤ E`. -/
def externalProductEquiv (C D E : Canon.FiniteTensorCat.{w, w, w + 1} k) :
    Canon.FiniteTensorCat.ExternalProduct C D E ≃
      FinTensorCat.Product (.ofOther C) (.ofOther D) (.ofOther E) where
  toFun T :=
    { functor := T.box
      monoidal := T.monoidal
      isDeligneTensorProduct := isDeligneTensorProduct_iff.2 T.isDeligneProduct }
  invFun T :=
    { box := T.functor
      monoidal := T.monoidal
      isDeligneProduct := isDeligneTensorProduct_iff.1 T.isDeligneTensorProduct }
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.TensorCat
