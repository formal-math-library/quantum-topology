import Canon.Lemmas.Export.Higher.TrivialFibration
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Natural equivalences and equivalences on homotopy categories

Naturally equivalent functors of quasicategories induce isomorphic functors of homotopy
categories, so an equivalence of quasicategories induces an equivalence of homotopy categories.
Conversely an isomorphism between two maps in the homotopy category of maps is a natural
equivalence.

## Main results

* `InfinityCat.isEquivalence_hoFunctor_map`: equivalences give equivalences of homotopy
  categories.
* `InfinityCat.areNaturallyEquivalent_iff_nonempty_iso`: natural equivalence is isomorphism in
  the homotopy category of maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

open LocalizationExistence in
/-- Naturally equivalent functors of quasicategories induce isomorphic functors of homotopy
categories. -/
theorem AreNaturallyEquivalent.nonempty_iso_hoFunctor {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {f g : X ⟶ Y} (hfg : AreNaturallyEquivalent f g) :
    Nonempty ((hoFunctor.map f).toFunctor ≅ (hoFunctor.map g).toFunctor) := by
  obtain ⟨h, h₀, h₁, hh⟩ := hfg
  let f' : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk f
  let g' : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk g
  let ε : Edge (X := (ihom X).obj Y) (diagramVertex f) (diagramVertex g) :=
    TwoCells.edgeOf (f := f') (g := g') h h₀ h₁
  have hε : ((ihom X).obj Y).IsInvertibleEdge ε.edge := by
    refine (isInvertibleEdge_iff_isIso_homMk ε).2 ?_
    have := TwoCells.isIso_twoCell (f := f') (g := g') h h₀ h₁ hh
    obtain ⟨k, hk, hk'⟩ := this.1
    exact ⟨CatEnrichedOrdinary.Hom.base k, congrArg CatEnrichedOrdinary.Hom.base hk,
      congrArg CatEnrichedOrdinary.Hom.base hk'⟩
  obtain ⟨I⟩ := hε
  have key : ∀ k : X ⟶ Y,
      lift (SSet.const (diagramVertex k)) (𝟙 X) ≫
        (lift (snd ((ihom X).obj Y) X) (fst ((ihom X).obj Y) X) ≫ (ihom.ev X).app Y) = k :=
    fun k => by
      rw [comp_lift_assoc, lift_snd, lift_fst]
      ext m x
      exact congrArg (fun z => k.app m z) rfl
  exact Export.nonempty_iso_hoFunctor_of_edge _ (key f) (key g) ε (I.ofEq rfl)

/-- An equivalence of quasicategories induces an equivalence of homotopy categories. -/
theorem isEquivalence_hoFunctor_map {X Y : SSet.{u}} {F : X ⟶ Y} (h : IsEquivalence F) :
    (hoFunctor.map F).toFunctor.IsEquivalence := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨θ⟩ := h₂.nonempty_iso_hoFunctor
  rw [hoFunctor.map_id, hoFunctor.map_comp] at η
  rw [hoFunctor.map_id, hoFunctor.map_comp] at θ
  exact CategoryTheory.Functor.IsEquivalence.mk' (hoFunctor.map G).toFunctor η θ

variable {K D : SSet.{u}} [Quasicategory D]

/-- An isomorphism of the homotopy category of maps gives a natural equivalence. -/
theorem areNaturallyEquivalent_of_iso {f g : K ⟶ D}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K D))
        (MapEdge.mapVertex f) ≅
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex g)) : AreNaturallyEquivalent f g := by
  obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq m.hom
  obtain ⟨b, b₀, b₁, hb⟩ := MapEdge.exists_cls_eq m.inv
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (MapEdge.cls_comp_cls_iff a b (fst K Δ[1] ≫ f) a₀ a₁ b₀ b₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [ha, hb, MapEdge.cls_fst, m.hom_inv_id])
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := (MapEdge.cls_comp_cls_iff b a (fst K Δ[1] ≫ g) b₀ b₁ a₀ a₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [ha, hb, MapEdge.cls_fst, m.inv_hom_id])
  refine ⟨a, a₀, a₁, fun k => ?_⟩
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hσ₂ hσ₀ hσ₁ k
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := b₀) (a₁ := b₁) (b₀ := a₀) (b₁ := a₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hτ₂ hτ₀ hτ₁ k
  rw [MapEdge.component_fst] at s t
  exact isInvertibleEdge_of_edge_eq (f := MapEdge.component a a₀ a₁ k) rfl ⟨_, _, ⟨s⟩, ⟨t⟩⟩

/-- Two maps into a quasicategory are naturally equivalent exactly when they are isomorphic in
the homotopy category of maps. -/
theorem areNaturallyEquivalent_iff_nonempty_iso {f g : K ⟶ D} :
    AreNaturallyEquivalent f g ↔
      Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K D))
          (MapEdge.mapVertex f) ≅
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex g)) := by
  refine ⟨fun ⟨h, h₀, h₁, hh⟩ => ?_, fun ⟨m⟩ => areNaturallyEquivalent_of_iso m⟩
  have := MapEdge.isIso_cls h h₀ h₁ hh
  exact ⟨asIso (MapEdge.cls h h₀ h₁)⟩

end InfinityCat
