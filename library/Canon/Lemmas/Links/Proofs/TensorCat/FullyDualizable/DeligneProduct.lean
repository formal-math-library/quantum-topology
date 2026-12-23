import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Other.Proofs.Category.DeligneProduct
import Canon.TensorCat.TC.Product

/-!
# The universal property of a product of finite tensor categories

The universal property of a Deligne product in `TensorCat.FinTensorCat.Product` is
`TensorCat.IsDeligneTensorProduct`, an equivalence of categories. `Canon.IsDeligneProduct` states
it as essential surjectivity and full faithfulness.

## Main results

* `Published.Links.IsFullyDualizable.isDeligneProduct_iff`
-/

open CategoryTheory TensorCat

universe w

namespace Published.Links.IsFullyDualizable

variable {k : Type w} [Field k]
  {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M]
  {N : Type (w + 1)} [Category.{w} N] [Abelian N] [Linear k N]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] {B : M ⥤ N ⥤ P}

/-- A bifunctor is right exact and linear in each variable in one sense exactly when it is in the
other. -/
theorem isRightExactBilinear_iff : Canon.IsRightExactBilinear k B ↔ IsRightExactBilinear k B :=
  ⟨fun h => ⟨fun X => isRightExactLinear_iff_other.2 (h.1 X),
      fun Y => isRightExactLinear_iff_other.2 (h.2 Y)⟩,
    fun h => ⟨fun X => isRightExactLinear_iff_other.1 (h.1 X),
      fun Y => isRightExactLinear_iff_other.1 (h.2 Y)⟩⟩

/-- Composition with a right exact bilinear functor `B` is an equivalence onto the right exact
bilinear functors to `L` exactly when every such functor factors through `B` and the factorisation
is unique up to a unique isomorphism. -/
theorem isEquivalence_postcompBilinear_iff (hB : IsRightExactBilinear k B) (L : Type (w + 1))
    [Category.{w} L] [Abelian L] [Linear k L] :
    (postcompBilinear k L B hB).IsEquivalence ↔
      (∀ F : M ⥤ N ⥤ L, Canon.IsRightExactBilinear k F → ∃ G : P ⥤ L,
        Canon.IsRightExactLinear k G ∧
          Nonempty (B ⋙ (Functor.whiskeringRight N P L).obj G ≅ F)) ∧
      ∀ G G' : P ⥤ L, Canon.IsRightExactLinear k G → Canon.IsRightExactLinear k G' →
        Function.Bijective fun η : G ⟶ G' =>
          Functor.whiskerLeft B ((Functor.whiskeringRight N P L).map η) := by
  let Φ := postcompBilinear k L B hB
  have key (G G' : (rightExactLinear k P L).FullSubcategory) :
      (Function.Bijective fun η : G.obj ⟶ G'.obj =>
        Functor.whiskerLeft B ((Functor.whiskeringRight N P L).map η)) ↔
      Function.Bijective (Φ.map (X := G) (Y := G')) :=
    (Equiv.bijective_comp ((rightExactLinear k P L).fullyFaithfulι.homEquiv (X := G) (Y := G'))
      _).symm.trans (Equiv.comp_bijective (Φ.map (X := G) (Y := G'))
        (rightExactBilinear k M N L).fullyFaithfulι.homEquiv)
  constructor
  · intro h
    refine ⟨fun F hF => ?_, fun G G' hG hG' => (key ⟨G, isRightExactLinear_iff_other.2 hG⟩
      ⟨G', isRightExactLinear_iff_other.2 hG'⟩).2 ⟨Φ.map_injective, Φ.map_surjective⟩⟩
    let F' : (rightExactBilinear k M N L).FullSubcategory := ⟨F, isRightExactBilinear_iff.1 hF⟩
    exact ⟨_, isRightExactLinear_iff_other.1 (Φ.objPreimage F').property,
      ⟨(ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso F')⟩⟩
  · intro h
    have h' (G G' : (rightExactLinear k P L).FullSubcategory) :=
      (key G G').1 (h.2 _ _ (isRightExactLinear_iff_other.1 G.property)
        (isRightExactLinear_iff_other.1 G'.property))
    exact
      { faithful := ⟨fun {G G'} => (h' G G').1⟩
        full := ⟨fun {G G'} => (h' G G').2⟩
        essSurj := ⟨fun F =>
          let ⟨G, hG, ⟨e⟩⟩ := h.1 F.obj (isRightExactBilinear_iff.2 F.property)
          ⟨⟨G, isRightExactLinear_iff_other.2 hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

/-- The two forms of the universal property of a Deligne product agree. -/
theorem isDeligneProduct_iff : Canon.IsDeligneProduct k B ↔ IsDeligneTensorProduct k B :=
  ⟨fun h => ⟨isRightExactBilinear_iff.1 h.1, ⟨inferInstance, rfl⟩, fun L _ _ _ =>
      (isEquivalence_postcompBilinear_iff _ L).2 ⟨h.2 L, h.3 L⟩⟩,
    fun h => ⟨isRightExactBilinear_iff.2 h.1, fun L _ _ _ =>
      ((isEquivalence_postcompBilinear_iff h.1 L).1 (h.3 L)).1, fun L _ _ _ =>
      ((isEquivalence_postcompBilinear_iff h.1 L).1 (h.3 L)).2⟩⟩

end Published.Links.IsFullyDualizable
