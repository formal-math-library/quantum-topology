import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# Exchange maps of squares followed by an equivalence

If a square of left adjoints has invertible exchange map and its last corner is replaced along an
equivalence `E`, so that the second left adjoint becomes `F₁ ≫ E`, the exchange map stays
invertible: on homotopy categories the comparison of the two right adjoints is invertible, as `E`
is fully faithful there.

## Main results

* `InfinityCat.Adjunction.isExchangeEquivalence_comp_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- If `L'` is `L₁` followed by a fully faithful `E`, the adjunct of the image under `E` of the
counit of `L₁` is invertible. -/
theorem isIso_homEquiv_map_counit {C D D' : Type*} [Category C] [Category D] [Category D']
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L' : C ⥤ D'} {R' : D' ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj' : L' ⊣ R')
    (E : D ⥤ D') [E.Full] [E.Faithful] (i : L' ≅ L₁ ⋙ E) (z : D) :
    IsIso (adj'.homEquiv (R₁.obj z) (E.obj z)
      (i.hom.app (R₁.obj z) ≫ E.map (adj₁.counit.app z))) := by
  let θ : R₁.obj z ⟶ R'.obj (E.obj z) :=
    adj'.homEquiv (R₁.obj z) (E.obj z) (i.hom.app (R₁.obj z) ≫ E.map (adj₁.counit.app z))
  let g : L₁.obj (R'.obj (E.obj z)) ⟶ z :=
    E.preimage (i.inv.app (R'.obj (E.obj z)) ≫ adj'.counit.app (E.obj z))
  let ψ := adj₁.homEquiv _ _ g
  have hθ : L'.map θ ≫ adj'.counit.app _ = i.hom.app _ ≫ E.map (adj₁.counit.app z) :=
    (adj'.homEquiv_counit _ _ θ).symm.trans (Equiv.symm_apply_apply _ _)
  have hψ : L₁.map ψ ≫ adj₁.counit.app z = g :=
    (adj₁.homEquiv_counit _ _ ψ).symm.trans (Equiv.symm_apply_apply _ _)
  refine ⟨ψ, (adj₁.homEquiv _ _).symm.injective (E.map_injective ?_),
    (adj'.homEquiv _ _).symm.injective ?_⟩
  · rw [adj₁.homEquiv_counit, adj₁.homEquiv_counit, L₁.map_comp, L₁.map_id, Category.assoc,
      Category.id_comp, hψ, E.map_comp, E.map_preimage, ← Category.assoc]
    rw [show E.map (L₁.map θ) ≫ i.inv.app _ = i.inv.app _ ≫ L'.map θ from i.inv.naturality θ,
      Category.assoc]
    exact (congrArg (i.inv.app _ ≫ ·) hθ).trans (Iso.inv_hom_id_app_assoc _ _ _)
  · rw [adj'.homEquiv_counit, adj'.homEquiv_counit, L'.map_comp, L'.map_id, Category.assoc,
      Category.id_comp, hθ, ← Category.assoc,
      show L'.map ψ ≫ i.hom.app _ = i.hom.app _ ≫ E.map (L₁.map ψ) from i.hom.naturality ψ,
      Category.assoc, ← E.map_comp, hψ, E.map_preimage, Iso.hom_inv_id_app_assoc]

/-- The adjunct of a map followed by the comparison is the image of the map's adjunct. -/
theorem homEquiv_symm_comp_homEquiv {C D D' : Type*} [Category C] [Category D] [Category D']
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L' : C ⥤ D'} {R' : D' ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj' : L' ⊣ R')
    (E : D ⥤ D') (i : L' ≅ L₁ ⋙ E) {z : D} {x : C} (f : x ⟶ R₁.obj z) :
    (adj'.homEquiv x (E.obj z)).symm (f ≫ adj'.homEquiv (R₁.obj z) (E.obj z)
        (i.hom.app (R₁.obj z) ≫ E.map (adj₁.counit.app z))) =
      i.hom.app x ≫ E.map (L₁.map f ≫ adj₁.counit.app z) := by
  rw [adj'.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, i.hom.naturality_assoc,
    CategoryTheory.Functor.comp_map]
  exact congrArg (i.hom.app x ≫ ·) (E.map_comp _ _).symm

/-- The image of a map preceded by an identification is the image of the map, up to one. -/
theorem map_eqToHom_comp_heq {D D' : Type*} [Category D] [Category D'] (E : D ⥤ D') {a b c : D}
    (h : a = b) (f : b ⟶ c) : HEq (E.map (eqToHom h ≫ f)) (E.map f) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- An identification of functors followed by a map is the map, up to one. -/
theorem eqToIso_hom_app_comp_heq {C D : Type*} [Category C] [Category D] {P Q : C ⥤ D}
    (h : P = Q) (x : C) {c : D} (f : Q.obj x ⟶ c) : HEq ((eqToIso h).hom.app x ≫ f) f := by
  subst h
  rw [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

namespace Adjunction

open TwoCells

variable {C D C' D₁ D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F₁ : C' ⟶ D₁} {G₁ : D₁ ⟶ C'}
  {E : D₁ ⟶ D'} {G' : D' ⟶ C'}

/-- **A square with invertible exchange map followed by an equivalence** still has one. -/
theorem isExchangeEquivalence_comp_isEquivalence (adj : InfinityCat.Adjunction F G)
    (adj₁ : InfinityCat.Adjunction F₁ G₁) (adj' : InfinityCat.Adjunction (F₁ ≫ E) G')
    (a : C ⟶ C') (b : D ⟶ D₁) (hE : IsEquivalence E.hom) (w : F.hom ≫ b.hom = a.hom ≫ F₁.hom)
    (h : IsExchangeEquivalence adj adj₁ a b (fst _ Δ[1] ≫ (a ≫ F₁).hom)) :
    IsExchangeEquivalence adj adj' a (b ≫ E) (fst _ Δ[1] ≫ (a ≫ F₁ ≫ E).hom) := by
  have hu : a ≫ F₁ = F ≫ b := ObjectProperty.hom_ext _ w.symm
  have w' : a ≫ F₁ ≫ E = F ≫ b ≫ E := ObjectProperty.hom_ext _
    (show a.hom ≫ F₁.hom ≫ E.hom = F.hom ≫ b.hom ≫ E.hom by
      rw [← Category.assoc, ← w, Category.assoc])
  obtain ⟨d₁, p₀, p₁, hd₁, hc₁⟩ := exists_isExchangeMap_component adj adj₁ a b
    (fst _ Δ[1] ≫ (a ≫ F₁).hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu))
  obtain ⟨d, r₀, r₁, hd, hc⟩ := exists_isExchangeMap_component adj adj' a (b ≫ E)
    (fst _ Δ[1] ≫ (a ≫ F₁ ≫ E).hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) w'))
  obtain ⟨e, he, hei⟩ := h
  have hd₁i := (isInvertibleTransformation_iff_of_isExchangeMap he hd₁).1 hei
  refine ⟨d, hd, (isInvertibleTransformation_iff_isIso (f := G ≫ a) (g := (b ≫ E) ≫ G') d r₀
    r₁).2 fun y => ?_⟩
  change IsIso (HoCat.component (f := G ≫ a) (g := (b ≫ E) ≫ G') d r₀ r₁ y)
  have : (HoCat.functor E).IsEquivalence := isEquivalence_hoFunctor_map hE
  have hi : HoCat.functor (F₁ ≫ E) = HoCat.functor F₁ ⋙ HoCat.functor E :=
    (Operators.mapHomotopyCategory_congr_comp (f := F₁.hom) (g := E.hom) rfl).symm
  let i : HoCat.functor (F₁ ≫ E) ≅ HoCat.functor F₁ ⋙ HoCat.functor E := eqToIso hi
  let z : ((truncation 2).obj D₁.obj).HomotopyCategory := HomotopyCategory.mk (b.hom.app _ y)
  let θ := adj'.homotopyCategoryAdjunction.homEquiv _ _
    (i.hom.app ((HoCat.functor G₁).obj z) ≫
      (HoCat.functor E).map (adj₁.homotopyCategoryAdjunction.counit.app z))
  have hθ : IsIso θ := isIso_homEquiv_map_counit _ _ _ i z
  have hy : IsIso (HoCat.component (f := G ≫ a) (g := b ≫ G₁) d₁ p₀ p₁ y) :=
    (isInvertibleTransformation_iff_isIso (f := G ≫ a) (g := b ≫ G₁) d₁ p₀ p₁).1 hd₁i y
  suffices hdθ : HoCat.component (f := G ≫ a) (g := (b ≫ E) ≫ G') d r₀ r₁ y =
      HoCat.component (f := G ≫ a) (g := b ≫ G₁) d₁ p₀ p₁ y ≫ θ by
    exact (congrArg IsIso hdθ).mpr (IsIso.comp_isIso' hy hθ)
  refine (adj'.homotopyCategoryAdjunction.homEquiv
    (HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y)))
    (HomotopyCategory.mk ((b ≫ E).hom.app _ y))).symm.injective ?_
  refine (CategoryTheory.Adjunction.homEquiv_counit (adj := adj'.homotopyCategoryAdjunction)
    _ _ _).trans ((hc y).trans ?_)
  have key := homEquiv_symm_comp_homEquiv adj₁.homotopyCategoryAdjunction
    adj'.homotopyCategoryAdjunction (HoCat.functor E) i (z := z)
    (x := HomotopyCategory.mk (a.hom.app _ (G.hom.app _ y)))
    (HoCat.component (f := G ≫ a) (g := b ≫ G₁) d₁ p₀ p₁ y)
  refine Eq.trans ?_ key.symm
  refine Eq.trans ?_ (congrArg (fun t => i.hom.app _ ≫ (HoCat.functor E).map t) (hc₁ y)).symm
  rw [HoCat.component_fst_eqToHom w', HoCat.component_fst_eqToHom hu]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans
    ((Functor.hcongr_hom (Operators.mapHomotopyCategory_congr_comp (f := b.hom) (g := E.hom)
      (rfl : b.hom ≫ E.hom = (b ≫ E).hom)).symm _).trans
      (HEq.trans (b := (HoCat.functor E).map ((HoCat.functor b).map
          (adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y)))) HEq.rfl
        ((map_eqToHom_comp_heq (HoCat.functor E) _ _).symm.trans
          (eqToIso_hom_app_comp_heq hi (HomotopyCategory.mk ((G ≫ a).hom.app _ y)) _).symm))))

end Adjunction

end InfinityCat
