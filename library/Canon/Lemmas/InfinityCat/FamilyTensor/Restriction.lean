import Canon.Lemmas.InfinityCat.FamilyTensor.Tensoring

/-!
# Restriction of the sections of a family along maps to the parameters

For maps `a : L ⟶ K` and `h : K ⟶ P` with `a ≫ h = h'`, restriction is a symmetric monoidal
functor from the coCartesian sections over `h` to those over `h'`.  It commutes with the maps
and the transformations that act on sections, and carries the homotopies that exhibit a tensoring
to those of the restricted sections.

## Main definitions and results

* `InfinityCat.familyOver.IsRestriction`, with `exists_isRestriction`.
* `InfinityCat.familyOver.IsRestriction.isSymmetricMonoidalFunctor`.
* `InfinityCat.familyOver.IsRestriction.comp_tensorHomotopies`: tensorings restrict.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K L : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S} {h : K ⟶ P} {h' : L ⟶ P} {a : L ⟶ K}

variable (hq f h h' a) in
/-- `ρ` restricts coCartesian sections over `h` along `a`. -/
structure IsRestriction (ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total) :
    Prop where
  comp_proj : ρ ≫ (sectionsCategory hq f h').proj = (sectionsCategory hq f h).proj
  family : L ◁ ρ ≫ familiesMap q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
    a ▷ (sectionsCategory hq f h).total ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u})

/-- Restrictions exist. -/
theorem exists_isRestriction (ha : a ≫ h = h') :
    ∃ ρ, IsRestriction hq f h h' a ρ := by
  subst ha
  let G := h ▷ NFin.{u} ≫ f ▷ NFin.{u}
  let C : SSet.{u} := (coCartesianSections q G : SSet.{u})
  obtain ⟨ρ, hρ, hρp⟩ := exists_hom_coCartesianSections (q := q)
    (g := (a ≫ h) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (a ▷ C ≫ familiesMap q G)
    (coCartesianSectionsProj q G)
    (by
      rw [Category.assoc, familiesMap_comp, ← whisker_exchange_assoc, comp_whiskerRight,
        Category.assoc])
    (fun e y => isCoCartesianEdge_familiesMap (a.app _ e) y)
  exact ⟨ρ, hρp, (uncurry_eq_familiesMap _).symm.trans hρ⟩

namespace IsRestriction

variable {ρ : (sectionsCategory hq f h).total ⟶ (sectionsCategory hq f h').total}
  (hρ : IsRestriction hq f h h' a ρ)

include hρ

/-- Restriction is a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor :
    IsSymmetricMonoidalFunctor (sectionsCategory hq f h) (sectionsCategory hq f h') ρ := by
  have := quasicategory_tensor_NFin S
  refine ⟨hρ.comp_proj, fun e he => (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_⟩
  have hk := (hq.1.isCoCartesianEdge_familiesProj_iff e).1 he (a.app _ k)
  rw [← σ_naturality_apply] at hk
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr hk
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hρ.family (op ⦋1⦌))
    ((L.σ 0 k, e) : (L ⊗ (sectionsCategory hq f h).total : SSet.{u}) _⦋1⦌)

/-- Maps to the restricted sections are determined by their families. -/
theorem comp_eq_comp {Y : SSet.{u}} {g : Y ⟶ (sectionsCategory hq f h').total}
    {H : Y ⟶ (sectionsCategory hq f h).total}
    (hp : g ≫ (sectionsCategory hq f h').proj = H ≫ (sectionsCategory hq f h).proj)
    (hF : L ◁ g ≫ familiesMap q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
      a ▷ Y ≫ K ◁ H ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u})) :
    g = H ≫ ρ := by
  refine coCartesianSections_hom_ext ?_ (hp.trans ?_)
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, hF, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hρ.family, whisker_exchange_assoc]
  · refine (congrArg (H ≫ ·) hρ.comp_proj.symm).trans ?_
    exact (Category.assoc _ _ _).symm

/-- The family of the restricted sections is the restricted family. -/
theorem family_underlying (v : NFin.{u} _⦋0⦌)
    (ρv : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶
      (sectionsAt q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}))
    (hρv : ρv ≫ (sectionsAt q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) v).ι =
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v).ι ≫ ρ) (ha : a ≫ h = h') :
    L ◁ ρv ≫ sectionFamily q f v h' = a ▷ _ ≫ sectionFamily q f v h := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, sectionFamily_proj, sectionFamily_proj,
      whiskerLeft_fst_assoc, whiskerRight_fst_assoc, ha]
  · rw [Category.assoc, Category.assoc, sectionFamily_toTotal, sectionFamily_toTotal]
    change L ◁ ρv ≫ L ◁ (sectionsAt q _ v).ι ≫ familiesMap q _ =
      a ▷ _ ≫ K ◁ (sectionsAt q _ v).ι ≫ familiesMap q _
    rw [← whiskerLeft_comp_assoc, hρv, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      hρ.family, whisker_exchange_assoc]

/-- The family of the restriction to the objects over `{*, 1}`. -/
theorem family_underlyingFunctor (ha : a ≫ h = h') :
    L ◁ (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ≫
        sectionFamily q f (NFin.pt 1) h' = a ▷ _ ≫ sectionFamily q f (NFin.pt 1) h :=
  hρ.family_underlying (NFin.pt 1) _
    (underlyingMap_ι ρ hρ.isSymmetricMonoidalFunctor.1) ha

/-- Restriction carries a section to the restricted section. -/
theorem sectionMap_underlyingFunctor (ha : a ≫ h = h')
    (b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌) :
    sectionMap q f (NFin.pt 1) h'
        ((underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom.app _ b) =
      a ≫ sectionMap q f (NFin.pt 1) h b := by
  rw [sectionMap, sectionMap, ← const_comp, ← lift_whiskerLeft_assoc,
    hρ.family_underlyingFunctor ha, lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc,
    comp_lift, Category.comp_id, comp_const]

/-- Maps acting on sections commute with restriction. -/
theorem comp_action (ha : a ≫ h = h') {Ψ : familyOver q f (NFin.pt 1) ⟶ familyOver q f (NFin.pt 1)}
    {φ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u})}
    (hφ : K ◁ φ ≫ sectionFamily q f (NFin.pt 1) h = sectionFamily q f (NFin.pt 1) h ≫ Ψ)
    {φ' : (sectionsAt q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) ⟶
      (sectionsAt q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u})}
    (hφ' : L ◁ φ' ≫ sectionFamily q f (NFin.pt 1) h' = sectionFamily q f (NFin.pt 1) h' ≫ Ψ) :
    (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ≫ φ' =
      φ ≫ (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom := by
  refine sectionFamily_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, hφ', hρ.family_underlyingFunctor ha,
    reassoc_of% hρ.family_underlyingFunctor ha, whisker_exchange_assoc, hφ]

/-- Restriction carries induced homotopies to induced homotopies. -/
theorem comp_tensorHomotopies (ha : a ≫ h = h') {x : P ⟶ familyOver q f (NFin.pt 1)}
    (τ : Tensoring q f x)
    {φ : (sectionsCategory hq f h).underlyingQCat ⟶ (sectionsCategory hq f h).underlyingQCat}
    {b : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    {T : TensorHomotopies (sectionsCategory hq f h) φ b} (hT : τ.IsInduced T)
    {φ' : (sectionsCategory hq f h').underlyingQCat ⟶ (sectionsCategory hq f h').underlyingQCat}
    {b' : (sectionsAt q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    {T' : TensorHomotopies (sectionsCategory hq f h') φ' b'} (hT' : τ.IsInduced T') :
    (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ T'.first = T.first ≫ ρ ∧
    (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ T'.second = T.second ≫ ρ ∧
    (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom ▷ Δ[1] ≫ T'.product = T.product ≫ ρ := by
  let ρA := (underlyingFunctor hρ.isSymmetricMonoidalFunctor).hom
  have key : ∀ {α : NFin.{u} _⦋1⦌} {d : familyOver q f (NFin.pt 1) ⊗ Δ[1] ⟶ X}
      {H : (underlying (sectionsCategory hq f h).proj : SSet.{u}) ⊗ Δ[1] ⟶
        (sectionsCategory hq f h).total}
      {H' : (underlying (sectionsCategory hq f h').proj : SSet.{u}) ⊗ Δ[1] ⟶
        (sectionsCategory hq f h').total},
      H ≫ (sectionsCategory hq f h).proj = snd _ _ ≫ SSet.yonedaEquiv.symm α →
      H' ≫ (sectionsCategory hq f h').proj = snd _ _ ≫ SSet.yonedaEquiv.symm α →
      K ◁ H ≫ familiesMap q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
        (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ d →
      L ◁ H' ≫ familiesMap q (h' ▷ NFin.{u} ≫ f ▷ NFin.{u}) =
        (α_ L _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h' ▷ Δ[1] ≫ d →
      ρA ▷ Δ[1] ≫ H' = H ≫ ρ := fun {α d H H'} hp hp' hF hF' => by
    refine hρ.comp_eq_comp ?_ ?_
    · rw [Category.assoc, hp', hp, whiskerRight_snd_assoc]
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hF',
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        hρ.family_underlyingFunctor ha, comp_whiskerRight_assoc, hF,
        associator_inv_naturality_left_assoc]
  exact ⟨key T.first_proj T'.first_proj hT.family_first hT'.family_first,
    key T.second_proj T'.second_proj hT.family_second hT'.family_second,
    key T.product_proj T'.product_proj hT.family_product hT'.family_product⟩

end IsRestriction

end InfinityCat.familyOver
