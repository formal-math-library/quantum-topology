import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.DerivedColimits
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.DerivedWeights
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# Forgetting the action of a linearly reductive group is faithful on derived categories

If monomorphisms of comodules split, a map of complexes of comodules in the derived category is
given by its maps on cohomology, so it is determined by the map of underlying complexes.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.faithful_fibreMap`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

open ComoduleTuple CobordismGeneral.Localisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- **Forgetting coactions is faithful on derived categories** when monomorphisms of comodules
split. -/
theorem faithful_fibreMap [SplitMonoCategory (Comod.{u, u, u} k H)]
    (h : IsDerivedRepresentationCategory k H p l) (h₀ : IsDerivedRepresentationCategory k k p₀ l₀)
    (hl : l ≫ p = ComoduleTuple.proj k H) {Φ : L ⟶ L₀} (hΦ : Φ ≫ p₀ = p)
    (he : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀)) :
    (mapHomotopyCategory
      ((truncation 2).map (InfinityCat.fibreMap Φ hΦ (NFin.pt 1)))).Faithful := by
  obtain ⟨i, hi₁, hqi, hi⟩ := h.exists_isLocalizationAt_point
  obtain ⟨j, hj₁, hqj, hj⟩ := h₀.exists_isLocalizationAt_point
  let w := Bialgebra.counitBialgHom k H
  have h₁ : (l ≫ Φ) ≫ p₀ = ComoduleTuple.proj k H := by rw [Category.assoc, hΦ, hl]
  have h₂ : (nerveMap (ComoduleTuple.restrict w) ≫ l₀) ≫ p₀ = ComoduleTuple.proj k H :=
    (InfinityCat.CatTransfer.comp_eq_of_areNaturallyEquivalentOver he).trans h₁
  have key := (he.fibreMap (hF := h₁) (hG := h₂) (NFin.pt 1)).comp_left (underlyingIso k H).hom
  have e₁ : (underlyingIso k H).hom ≫ InfinityCat.fibreMap (l ≫ Φ) h₁ (NFin.pt 1) =
      i ≫ InfinityCat.fibreMap Φ hΦ (NFin.pt 1) := by
    rw [← cancel_mono (underlying p₀).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι]
    rw [← Category.assoc i, hi₁, Category.assoc, ← Category.assoc, underlyingIso_hom_ι]
  have e₂ : (underlyingIso k H).hom ≫
      InfinityCat.fibreMap (nerveMap (ComoduleTuple.restrict w) ≫ l₀) h₂ (NFin.pt 1) =
      nerveMap (restrictPoint w) ≫ j := by
    rw [← cancel_mono (underlying p₀).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι]
    rw [hj₁, ← Category.assoc, ← Category.assoc, underlyingIso_hom_ι]
    have hr : (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H) ⋙
        ComoduleTuple.restrict w = restrictPoint w ⋙ Functor.Fiber.fiberInclusion :=
      Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    exact SatakeTheory.RankOne.nerveMap_comp_comp_eq_of_square hr l₀
  rw [e₁, e₂] at key
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (Comod.{u, u, u} k k)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let G := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map i)
  let G₀ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map j)
  have : G.IsLocalization (pointQuasiIsos k H) := isLocalization_nerveToHo_comp hi
  have : G₀.IsLocalization (pointQuasiIsos k k) := isLocalization_nerveToHo_comp hj
  have : (toCochainFunctor k H ⋙ DerivedCategory.Q).IsLocalization (pointQuasiIsos k H) :=
    isLocalization_toCochainFunctor_comp_Q
  have : (toCochainFunctor k k ⋙ DerivedCategory.Q).IsLocalization (pointQuasiIsos k k) :=
    isLocalization_toCochainFunctor_comp_Q
  let e := Localization.uniq G (toCochainFunctor k H ⋙ DerivedCategory.Q) (pointQuasiIsos k H)
  let e₀ := Localization.uniq G₀ (toCochainFunctor k k ⋙ DerivedCategory.Q) (pointQuasiIsos k k)
  let σ : G ⋙ e.functor ≅ toCochainFunctor k H ⋙ DerivedCategory.Q :=
    Localization.compUniqFunctor _ _ _
  let σ₀ : G₀ ⋙ e₀.functor ≅ toCochainFunctor k k ⋙ DerivedCategory.Q :=
    Localization.compUniqFunctor _ _ _
  let M := mapHomotopyCategory ((truncation 2).map (InfinityCat.fibreMap Φ hΦ (NFin.pt 1)))
  obtain ⟨θ⟩ := key.nonempty_iso_hoFunctor
  let θ' : G ⋙ M ≅ restrictPoint w ⋙ G₀ :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft nerveToHo
        (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp i _)).symm ≪≫ θ ≪≫
          eqToIso (congrArg Cat.Hom.toFunctor
            (hoFunctor.map_comp (nerveMap (restrictPoint w)) j))) ≪≫
      eqToIso (congrArg (fun Z => Z ⋙ mapHomotopyCategory ((truncation 2).map j))
        (nerveToHo_comp_nerveMap (restrictPoint w))) ≪≫ Functor.associator _ _ _
  let U := (Comod.forget k H).mapDerivedCategory
  let U₀ := (Comod.forget k k).mapDerivedCategory
  let τ : G ⋙ M ⋙ e₀.functor ⋙ U₀ ≅ G ⋙ e.functor ⋙ U :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ' _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (restrictPoint w)
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight σ₀ _ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
            (Comod.forget k k).mapDerivedCategoryFactors ≪≫ (Functor.associator _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight restrictPointForgetIso DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (Comod.forget k H).mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight σ.symm U ≪≫ Functor.associator _ _ _
  let : Localization.Lifting G (pointQuasiIsos k H) (G ⋙ e.functor ⋙ U) (M ⋙ e₀.functor ⋙ U₀) :=
    ⟨τ⟩
  let : Localization.Lifting G (pointQuasiIsos k H) (G ⋙ e.functor ⋙ U) (e.functor ⋙ U) :=
    ⟨Iso.refl _⟩
  let ρ : M ⋙ e₀.functor ⋙ U₀ ≅ e.functor ⋙ U :=
    Localization.liftNatIso G (pointQuasiIsos k H) (G ⋙ e.functor ⋙ U) (G ⋙ e.functor ⋙ U) _ _
      (Iso.refl _)
  have := DerivedCategory.isEquivalence_gradedHomologyFunctor (Comod.{u, u, u} k H)
  have : U.Faithful := ⟨fun {X Y f g} hfg => by
    refine (DerivedCategory.gradedHomologyFunctor _).map_injective (funext fun n => ?_)
    refine (Comod.forget k H).map_injective ?_
    refine (cancel_epi (((Comod.forget k H).mapDerivedHomologyIso n).hom.app X)).1 ?_
    exact (((Comod.forget k H).mapDerivedHomologyIso n).hom.naturality f).symm.trans
      ((congrArg (fun φ => (DerivedCategory.homologyFunctor _ n).map φ ≫
        ((Comod.forget k H).mapDerivedHomologyIso n).hom.app Y) hfg).trans
          (((Comod.forget k H).mapDerivedHomologyIso n).hom.naturality g))⟩
  exact Functor.Faithful.of_comp_iso ρ

end DerivedGeometry.IsDerivedRepresentationCategory

end
