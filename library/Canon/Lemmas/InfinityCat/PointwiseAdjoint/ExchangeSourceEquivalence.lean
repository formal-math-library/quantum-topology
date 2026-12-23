import Canon.Lemmas.InfinityCat.ExchangeComposite
import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Exchange maps of a square with a leg changed along an equivalence

If `F₂` is `F` followed by an equivalence `E`, a square under `F₂` has invertible exchange map
when the square under `F` that it gives with `E` has one: every object is isomorphic in the
homotopy category to one in the image of `E`.  So base change for a map follows from base change
for a replacement of it.

## Main results

* `InfinityCat.Adjunction.isExchangeEquivalence_of_source_equivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

open TwoCells

attribute [local instance] Adjunction.quasicategory_obj

variable {C D D₂ C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {E : D ⟶ D₂} {G₂ : D₂ ⟶ C}
  {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- **A square under `F ≫ E` has an invertible exchange map** when the one under `F` has one. -/
theorem isExchangeEquivalence_of_source_equivalence (adj : InfinityCat.Adjunction F G)
    (adj₂ : InfinityCat.Adjunction (F ≫ E) G₂) (adj' : InfinityCat.Adjunction F' G')
    (hE : IsEquivalence E.hom) (a : C ⟶ C') (b : D₂ ⟶ D')
    (w : (F ≫ E).hom ≫ b.hom = a.hom ≫ F'.hom)
    (h : IsExchangeEquivalence adj adj' a (E ≫ b) (fst _ Δ[1] ≫ (a ≫ F').hom)) :
    IsExchangeEquivalence adj₂ adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom) := by
  have hu : a ≫ F' = (F ≫ E) ≫ b := ObjectProperty.hom_ext _ w.symm
  obtain ⟨d, d₀, d₁, hd, -⟩ := exists_isExchangeMap_component adj₂ adj' a b
    (fst _ Δ[1] ≫ (a ≫ F').hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu))
  refine ⟨d, hd, (isInvertibleTransformation_iff_isIso (f := G₂ ≫ a) (g := b ≫ G') d d₀ d₁).2
    fun y₂ => ?_⟩
  have : (HoCat.functor E).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨y, hy⟩ := HomotopyCategory.mk_surjective
    ((HoCat.functor E).objPreimage (HomotopyCategory.mk y₂))
  refine (CategoryTheory.NatTrans.isIso_app_iff_of_iso (homotopyNatTrans (f := G₂ ≫ a) (g := b ≫ G') d d₀ d₁)
    ((HoCat.functor E).mapIso (eqToIso hy) ≪≫
      (HoCat.functor E).objObjPreimageIso (HomotopyCategory.mk y₂))).1 ?_
  refine (isIso_component_iff_mapSquare adj₂ adj' w d₀ d₁ hd (E.hom.app _ y)).2 ?_
  -- the counit at an object of the image of `E` is the image of a counit
  have wid : F.hom ≫ (𝟙 D : D ⟶ D).hom = (𝟙 C : C ⟶ C).hom ≫ F.hom :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have hid : IsExchangeEquivalence adj adj (𝟙 C) (𝟙 D) (fst _ Δ[1] ≫ (𝟙 C ≫ F).hom) :=
    adj.isExchangeEquivalence_of_isStronglyFinal adj _ _ wid fun z =>
      (congrArg IsStronglyFinal (ConcreteCategory.congr_hom (NatTrans.congr_app
        (overObjects.mapSquare_eq_id wid rfl rfl rfl) _) (adj.counitObject z))).mpr
        (adj.isStronglyFinal_counitObject z)
  have hwE : F.hom ≫ (𝟙 D ≫ E).hom = (𝟙 C : C ⟶ C).hom ≫ (F ≫ E).hom := rfl
  have hc := adj.isStronglyFinal_mapSquare_counitObject adj₂ (𝟙 C) (𝟙 D ≫ E) hwE
    (adj.isExchangeEquivalence_comp_isEquivalence adj adj₂ (𝟙 C) (𝟙 D) hE wid hid) y
  have wab : F.hom ≫ (E ≫ b).hom = a.hom ≫ F'.hom := (Category.assoc _ _ _).symm.trans w
  have hwid' : F.hom ≫ (𝟙 D : D ⟶ D).hom = (𝟙 C : C ⟶ C).hom ≫ F.hom := wid
  have e : overObjects.mapSquare (𝟙 C : C ⟶ C).hom (𝟙 D ≫ E).hom hwE
        (rfl : (𝟙 D ≫ E).hom.app _ y = E.hom.app _ y) ≫
      overObjects.mapSquare a.hom b.hom w rfl =
      overObjects.mapSquare (𝟙 C : C ⟶ C).hom (𝟙 D : D ⟶ D).hom hwid' rfl ≫
        overObjects.mapSquare a.hom (E ≫ b).hom wab rfl :=
    overObjects.mapSquare_comp_eq rfl rfl
  have e₀ := (e.trans (congrArg (· ≫ _) (overObjects.mapSquare_eq_id hwid' rfl rfl rfl))).trans
    (Category.id_comp _)
  have h₂ := adj₂.isStronglyFinal_counitObject (E.hom.app _ y)
  obtain ⟨e'⟩ := h₂.nonempty_edge ((overObjects.mapSquare (𝟙 C : C ⟶ C).hom (𝟙 D ≫ E).hom hwE
    (rfl : (𝟙 D ≫ E).hom.app _ y = E.hom.app _ y)).app _ (adj.counitObject y))
  refine IsStronglyFinal.of_edge_from ?_
    ((hc.isInvertibleEdge h₂ e').map (overObjects.mapSquare a.hom b.hom w rfl))
  exact (congrArg IsStronglyFinal ((NatTrans.comp_app_apply _ _ _ _).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app e₀ _) (adj.counitObject y)))).mpr
      (adj.isStronglyFinal_mapSquare_counitObject adj' a (E ≫ b) wab h y)

end InfinityCat.Adjunction
