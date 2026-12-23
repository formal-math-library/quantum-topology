import Canon.Lemmas.InfinityCat.AdjunctionTransport

/-!
# Transported adjoints over a third category

Let `F` correspond under equivalences to a functor `F'` with a right adjoint whose counit becomes
invertible after a functor `P'`.  Then `F` has a right adjoint whose counit becomes invertible
after every functor that corresponds to `P'`.  For `F'` a product of a functor with an identity
and `P'` the projection this says that adjoints can be taken relative to the fixed factor.

## Main results

* `InfinityCat.exists_rightAdjoint_of_equivalence_over`: the transport.
-/

universe w v u

open CategoryTheory SSet Simplicial

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' c : B}

/-- An adjunction transported along equivalences has a counit that becomes invertible after a
1-morphism if that of the adjunction does after the corresponding one. -/
theorem exists_isIso_counit_whiskerRight {f : a ⟶ b} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : Adjunction f' g') (eC : Bicategory.Equivalence a a')
    (eD : Bicategory.Equivalence b' b) (i : f ≅ eC.hom ≫ f' ≫ eD.hom) (P : b ⟶ c)
    (P' : b' ⟶ c) (j : eD.hom ≫ P ≅ P') [IsIso (adj.counit ▷ P')] :
    ∃ (g : b ⟶ a) (A : Adjunction f g), IsIso (A.counit ▷ P) := by
  let aC : Adjunction eC.hom eC.inv :=
    ⟨eC.unit.hom, eC.counit.hom, eC.left_triangle_hom, eC.right_triangle_hom⟩
  let aD : Adjunction eD.hom eD.inv :=
    ⟨eD.unit.hom, eD.counit.hom, eD.left_triangle_hom, eD.right_triangle_hom⟩
  obtain ⟨A, hA⟩ := exists_of_isoLeft (aC.comp (adj.comp aD)) i.symm
  refine ⟨_, A, ?_⟩
  have h : adj.counit ▷ (eD.hom ≫ P) =
      (g' ≫ f') ◁ j.hom ≫ adj.counit ▷ P' ≫ 𝟙 b' ◁ j.inv := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, j.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
  have : IsIso (adj.counit ▷ (eD.hom ≫ P)) := h ▸ inferInstance
  have : IsIso (adj.counit ▷ eD.hom ▷ P) := by
    have e : adj.counit ▷ eD.hom ▷ P =
        (α_ _ _ _).hom ≫ adj.counit ▷ (eD.hom ≫ P) ≫ (α_ _ _ _).inv := by
      rw [whiskerRight_comp]
      simp
    rw [e]
    infer_instance
  have : IsIso aC.counit := eC.counit.isIso_hom
  have : IsIso aD.counit := eD.counit.isIso_hom
  have key : A.counit ▷ P = 𝟙 _ ⊗≫ ((eD.inv ≫ g') ≫ eC.inv) ◁ i.hom ▷ P ⊗≫
      (eD.inv ≫ g') ◁ (aC.counit ▷ (f' ≫ eD.hom) ▷ P) ⊗≫
        eD.inv ◁ (adj.counit ▷ eD.hom ▷ P) ⊗≫ aD.counit ▷ P ⊗≫ 𝟙 _ := by
    rw [hA]
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, Iso.symm_inv]
    bicategory
  rw [key]
  simp only [bicategoricalComp]
  infer_instance

end CategoryTheory.Bicategory.Adjunction

namespace InfinityCat

open MonoidalCategory CartesianMonoidalCategory TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D C' D' W : SSet.QCat.{u}}

/-- An equivalence of quasicategories is one of the homotopy 2-category. -/
theorem exists_equivalence_of_isEquivalence {Φ : C ⟶ D} (h : IsEquivalence Φ.hom) :
    ∃ e : Bicategory.Equivalence C D, e.hom = Φ := by
  obtain ⟨-, -, G, h₁, h₂⟩ := h
  let Ψ : D ⟶ C := ObjectProperty.homMk G
  obtain ⟨η⟩ := nonempty_iso_of_areNaturallyEquivalent (f := 𝟙 C) (g := Φ ≫ Ψ) h₁
  obtain ⟨ε⟩ := nonempty_iso_of_areNaturallyEquivalent (f := Ψ ≫ Φ) (g := 𝟙 D) h₂
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩

/-- **Transport of right adjoints over a third category.** -/
theorem exists_rightAdjoint_of_equivalence_over (F : C ⟶ D) {F' : C' ⟶ D'} {G' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction F' G') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : IsEquivalence ΦC.hom) (hD : IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) (P : D ⟶ W) (P' : D' ⟶ W)
    (hP : AreNaturallyEquivalent (ΦD.hom ≫ P'.hom) P.hom)
    (hadj : IsInvertibleTransformation (adj.counit ≫ P'.hom)) :
    ∃ (G : D ⟶ C) (A : InfinityCat.Adjunction F G),
      IsInvertibleTransformation (A.counit ≫ P.hom) := by
  obtain ⟨eC, hC'⟩ := exists_equivalence_of_isEquivalence hC
  subst hC'
  obtain ⟨e₀, hD'⟩ := exists_equivalence_of_isEquivalence hD
  subst hD'
  let eD := Bicategory.Equivalence.mkOfAdjointifyCounit e₀.counit.symm e₀.unit.symm
  obtain ⟨i⟩ := nonempty_iso_comp_of_square (ΨD := eD.hom) e₀.unit e
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent (f := e₀.hom ≫ P') (g := P) hP
  let j' : eD.hom ≫ P ≅ P' :=
    Bicategory.whiskerLeftIso e₀.inv j.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e₀.counit P' ≪≫ Bicategory.leftUnitor P'
  let a : Bicategory.Adjunction F' G' :=
    { unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
      counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
      left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
      right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle }
  have : IsIso (Bicategory.whiskerRight a.counit P') := by
    exact (congrArg (fun t => IsIso t) (twoCell_whiskerRight adj.counit adj.ι₀_counit
      adj.ι₁_counit P'
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P'.hom) adj.ι₀_counit))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P'.hom) adj.ι₁_counit)))).mpr
      (isIso_twoCell _ _ _ hadj)
  obtain ⟨G, b, hb⟩ := a.exists_isIso_counit_whiskerRight eC eD i P P' j'
  obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq b.unit
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq b.counit
  refine ⟨G, {
    unit := u
    counit := c
    ι₀_unit := u₀
    ι₁_unit := u₁
    ι₀_counit := c₀
    ι₁_counit := c₁
    left_triangle := (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
      (by rw [hu, hc]; exact b.left_triangle)
    right_triangle := (rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
      (by rw [hu, hc]; exact b.right_triangle) }, ?_⟩
  have h₀ : ι₀ ≫ c ≫ P.hom = ((G ≫ F) ≫ P : D ⟶ W).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.hom) c₀)
  have h₁ : ι₁ ≫ c ≫ P.hom = (𝟙 D ≫ P : D ⟶ W).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.hom) c₁)
  have : IsIso (twoCell (c ≫ P.hom) h₀ h₁) :=
    (congrArg (fun t => IsIso t) (twoCell_whiskerRight c c₀ c₁ P h₀ h₁)).mp (hc.symm ▸ hb)
  exact isInvertibleTransformation_of_isIso_twoCell _ h₀ h₁

end InfinityCat
