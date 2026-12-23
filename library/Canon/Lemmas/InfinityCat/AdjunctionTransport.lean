import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjoints transported along equivalences

In the homotopy 2-category of quasicategories an equivalence is part of an adjunction and a
functor isomorphic to an adjoint is one.  So a functor that corresponds under equivalences to a
functor with a right, or a left, adjoint has such an adjoint.

## Main results

* `InfinityCat.exists_rightAdjoint_of_equivalence`: transport of right adjoints.
* `InfinityCat.exists_leftAdjoint_of_equivalence`: transport of left adjoints.
* `InfinityCat.exists_rightAdjoint_square`, `InfinityCat.exists_leftAdjoint_square`: the same, with
  the compatibility of the adjoints with the equivalences.
-/

universe w v u

open CategoryTheory SSet Simplicial

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- An adjunction transported along an isomorphism of its left adjoint, with its counit. -/
theorem exists_of_isoLeft (adj : Adjunction f g) (i : f ≅ f') :
    ∃ adj' : Adjunction f' g, adj'.counit = g ◁ i.inv ≫ adj.counit := by
  refine ⟨⟨adj.unit ≫ i.hom ▷ g, g ◁ i.inv ≫ adj.counit, ?_, ?_⟩, rfl⟩
  · calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (i.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ i.inv)) ⊗≫
            f' ◁ adj.counit ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ i.inv) ⊗≫
            (i.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ 𝟙 a ◁ i.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ i.hom ▷ 𝟙 b ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange adj.unit, ← whisker_exchange i.hom adj.counit]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = _ := by rw [i.inv_hom_id]; bicategory
  · calc
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ g ◁ ((i.hom ≫ i.inv) ▷ g) ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by rw [i.hom_inv_id]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory

/-- An adjunction transported along an isomorphism of its left adjoint. -/
theorem nonempty_of_isoLeft (adj : Adjunction f g) (i : f ≅ f') :
    Nonempty (Adjunction f' g) :=
  let ⟨adj', _⟩ := exists_of_isoLeft adj i
  ⟨adj'⟩

/-- An adjunction transported along an isomorphism of its right adjoint. -/
theorem nonempty_of_isoRight (adj : Adjunction f g) (i : g ≅ g') :
    Nonempty (Adjunction f g') := by
  refine ⟨⟨adj.unit ≫ f ◁ i.hom, i.inv ▷ f ≫ adj.counit, ?_, ?_⟩⟩
  · calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ f ◁ ((i.hom ≫ i.inv) ▷ f) ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by rw [i.hom_inv_id]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  · calc
      _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ ((g' ≫ f) ◁ i.hom ≫ i.inv ▷ f ▷ g') ⊗≫
            adj.counit ▷ g' ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ i.inv ▷ (f ≫ g)) ⊗≫
            ((g ≫ f) ◁ i.hom ≫ adj.counit ▷ g') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (i.inv ▷ f) i.hom]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ▷ 𝟙 a ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 b ◁ i.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange i.inv adj.unit, whisker_exchange adj.counit i.hom]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [i.inv_hom_id]; bicategory

end CategoryTheory.Bicategory.Adjunction

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D C' D' : SSet.QCat.{u}}

/-- Naturally equivalent functors are isomorphic in the homotopy 2-category. -/
theorem nonempty_iso_of_areNaturallyEquivalent {f g : C ⟶ D}
    (h : AreNaturallyEquivalent f.hom g.hom) : Nonempty (f ≅ g) := by
  obtain ⟨a, a₀, a₁, ha⟩ := h
  have := isIso_twoCell a a₀ a₁ ha
  exact ⟨asIso (twoCell a a₀ a₁)⟩

/-- An equivalence has an inverse that is both left and right adjoint to it. -/
theorem exists_adjoints_of_isEquivalence {Φ : C ⟶ D} (h : IsEquivalence Φ.hom) :
    ∃ Ψ : D ⟶ C, Nonempty (Bicategory.Adjunction Φ Ψ) ∧ Nonempty (Bicategory.Adjunction Ψ Φ) ∧
      Nonempty (𝟙 C ≅ Φ ≫ Ψ) ∧ Nonempty (Ψ ≫ Φ ≅ 𝟙 D) := by
  obtain ⟨-, -, G, h₁, h₂⟩ := h
  let Ψ : D ⟶ C := ObjectProperty.homMk G
  obtain ⟨η⟩ := nonempty_iso_of_areNaturallyEquivalent (f := 𝟙 C) (g := Φ ≫ Ψ) h₁
  obtain ⟨ε⟩ := nonempty_iso_of_areNaturallyEquivalent (f := Ψ ≫ Φ) (g := 𝟙 D) h₂
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  exact ⟨Ψ, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩,
    ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩, ⟨η⟩, ⟨ε⟩⟩

/-- A functor that corresponds to `F'` under equivalences `ΦC` and `ΦD` is the composite of the
three. -/
theorem nonempty_iso_comp_of_square {F : C ⟶ D} {F' : C' ⟶ D'} {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    {ΨD : D' ⟶ D} (i : 𝟙 D ≅ ΦD ≫ ΨD)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    Nonempty (F ≅ ΦC ≫ F' ≫ ΨD) := by
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent (f := F ≫ ΦD) (g := ΦC ≫ F') e
  exact ⟨(Bicategory.rightUnitor F).symm ≪≫ Bicategory.whiskerLeftIso F i ≪≫
    (Bicategory.associator F ΦD ΨD).symm ≪≫ Bicategory.whiskerRightIso j ΨD ≪≫
      Bicategory.associator ΦC F' ΨD⟩

/-- Composing with an inverse and with the equivalence gives back a composite of functors. -/
theorem areNaturallyEquivalent_comp_of_iso {ΦC : C ⟶ C'} {ΨC : C' ⟶ C} (ΦD : D ⟶ D')
    (G' : D' ⟶ C') (ε : ΨC ≫ ΦC ≅ 𝟙 C') :
    AreNaturallyEquivalent ((ΦD ≫ G' ≫ ΨC).hom ≫ ΦC.hom) (ΦD.hom ≫ G'.hom) := by
  let i : (ΦD ≫ G' ≫ ΨC) ≫ ΦC ≅ ΦD ≫ G' :=
    Bicategory.associator ΦD (G' ≫ ΨC) ΦC ≪≫
      Bicategory.whiskerLeftIso ΦD (Bicategory.associator G' ΨC ΦC ≪≫
        Bicategory.whiskerLeftIso G' ε ≪≫ Bicategory.rightUnitor G')
  obtain ⟨h, h₀, h₁, hh⟩ := exists_twoCell_eq i.hom
  have : IsIso (twoCell h h₀ h₁) := hh ▸ i.isIso_hom
  exact ⟨h, h₀, h₁, isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩

/-- A functor that corresponds under equivalences to one with a right adjoint has a right
adjoint, compatible with the equivalences. -/
theorem exists_rightAdjoint_square (F : C ⟶ D) {F' : C' ⟶ D'} {G' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction F' G') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : IsEquivalence ΦC.hom) (hD : IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) ∧
      AreNaturallyEquivalent (G.hom ≫ ΦC.hom) (ΦD.hom ≫ G'.hom) := by
  obtain ⟨ΨC, ⟨aC⟩, -, -, ⟨εC⟩⟩ := exists_adjoints_of_isEquivalence hC
  obtain ⟨ΨD, -, ⟨aD⟩, ⟨iD⟩, -⟩ := exists_adjoints_of_isEquivalence hD
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory F' G').1 ⟨adj⟩
  obtain ⟨i⟩ := nonempty_iso_comp_of_square iD e
  obtain ⟨b⟩ := (aC.comp (a.comp aD)).nonempty_of_isoLeft i.symm
  refine ⟨_, (Adjunction.nonempty_iff_bicategory F _).2 ⟨b⟩, ?_⟩
  exact areNaturallyEquivalent_comp_of_iso ΦD G' εC

/-- A functor that corresponds under equivalences to one with a left adjoint has a left
adjoint, compatible with the equivalences. -/
theorem exists_leftAdjoint_square (F : C ⟶ D) {F' : C' ⟶ D'} {L' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction L' F') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : IsEquivalence ΦC.hom) (hD : IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    ∃ L : D ⟶ C, Nonempty (InfinityCat.Adjunction L F) ∧
      AreNaturallyEquivalent (L.hom ≫ ΦC.hom) (ΦD.hom ≫ L'.hom) := by
  obtain ⟨ΨC, -, ⟨aC⟩, -, ⟨εC⟩⟩ := exists_adjoints_of_isEquivalence hC
  obtain ⟨ΨD, ⟨aD⟩, -, ⟨iD⟩, -⟩ := exists_adjoints_of_isEquivalence hD
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory L' F').1 ⟨adj⟩
  obtain ⟨i⟩ := nonempty_iso_comp_of_square iD e
  obtain ⟨b⟩ := ((aD.comp a).comp aC).nonempty_of_isoRight i.symm
  refine ⟨_, (Adjunction.nonempty_iff_bicategory _ F).2 ⟨b⟩, ?_⟩
  exact areNaturallyEquivalent_comp_of_iso ΦD L' εC

/-- A functor that corresponds under equivalences to one with a right adjoint has a right
adjoint. -/
theorem exists_rightAdjoint_of_equivalence (F : C ⟶ D) {F' : C' ⟶ D'} {G' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction F' G') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : IsEquivalence ΦC.hom) (hD : IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) :=
  let ⟨G, hG, _⟩ := exists_rightAdjoint_square F adj hC hD e
  ⟨G, hG⟩

/-- A functor that corresponds under equivalences to one with a left adjoint has a left
adjoint. -/
theorem exists_leftAdjoint_of_equivalence (F : C ⟶ D) {F' : C' ⟶ D'} {L' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction L' F') {ΦC : C ⟶ C'} {ΦD : D ⟶ D'}
    (hC : IsEquivalence ΦC.hom) (hD : IsEquivalence ΦD.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ ΦD.hom) (ΦC.hom ≫ F'.hom)) :
    ∃ L : D ⟶ C, Nonempty (InfinityCat.Adjunction L F) :=
  let ⟨L, hL, _⟩ := exists_leftAdjoint_square F adj hC hD e
  ⟨L, hL⟩

end InfinityCat
