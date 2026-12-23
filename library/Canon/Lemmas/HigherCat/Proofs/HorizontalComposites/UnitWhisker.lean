import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedPseudofunctor
import Canon.CobordismLurie.HomotopyBicategory.Proofs.UnitorCells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full

/-!
# Inserting an automorphism of an identity before a 2-morphism

In the homotopy bicategory of a marked space the long side of an arrow between two degenerate
triangles is its second side with an automorphism of the identity inserted before it, and every
automorphism of the identity is inserted in this way. A pseudofunctor keeps such insertions.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_whisker_eq`
* `CobordismLow.DimensionTwo.DualPart.exists_arrow_whisker`
* `CobordismLurie.map₂_unitWhisker`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {b c : MarkedBicat h}

/-- The degenerate triangle on an edge, as a triangle of the edge. -/
theorem levelMap_σ_eq_triangleOf (g : levelPoint W 1) :
    levelMap (SimplexCategory.σ (0 : Fin 2)) g = triangleOf W g 0 0 1 :=
  congrArg (fun θ : ⦋2⦌ ⟶ ⦋1⦌ => levelMap θ g) (by decide)

/-- A cell between edges, read between the edges of their simplices. -/
noncomputable def readCell {G G' : MarkedArr h b c} (φ : G.point ⟶ G'.point) :
    h.isPinned.Cell (edgeOf W G.edge 0 1) (edgeOf W G'.edge 0 1) :=
  selfCell G ≫ φ ≫ inv (selfCell G')

/-- Reading a cell between the edges of the simplices does not change its arrow. -/
theorem arrow_readCell {G G' : MarkedArr h b c} (φ : G.point ⟶ G'.point) :
    HoPoint.arrow (readCell φ) = HoPoint.arrow φ := by
  unfold readCell selfCell
  rw [inv_eqToHom]
  exact HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _

/-- The composite of a cell beside a degenerate edge with a cell `φ` is `φ` with the first cell
inserted before it. -/
theorem paste_readCell {G G' : MarkedArr h b c} (φ : G.point ⟶ G'.point)
    (ζ : (idArr b).point ⟶ (idArr b).point) :
    paste h.isPinned (i := (0 : Fin 2)) (j := 0) (k := 1) (i' := (0 : Fin 2)) (j' := 0) (k' := 1)
        le_rfl (by decide) le_rfl (by decide)
        (unitCell G.edge 0 (markAt_self G).1 ≫ ζ ≫ inv (unitCell G'.edge 0 (markAt_self G').1))
        (readCell φ) =
      readCell ((leftUnitorIso G).inv ≫ horCell ζ (𝟙 G.point) ≫ (leftUnitorIso G).hom ≫ φ) := by
  have e₁ : paste h.isPinned (i := (0 : Fin 2)) (j := 0) (k := 1) (i' := (0 : Fin 2)) (j' := 0)
        (k' := 1) le_rfl (by decide) le_rfl (by decide)
        (unitCell G.edge 0 (markAt_self G).1 ≫ ζ ≫ inv (unitCell G'.edge 0 (markAt_self G').1))
        (readCell φ) ≫ leftUnitBracket G' = leftUnitBracket G ≫ horCell ζ φ := by
    refine (paste_bracket _ _ _ _).trans (Eq.trans ?_ (bracket_horCell _ _ _ _).symm)
    refine congrArg₂ (bracket _ _) ?_ ?_
    · rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · unfold readCell
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have e₂ : horCell ζ φ = horCell ζ (𝟙 G.point) ≫ horCell (𝟙 (idArr b).point) φ := by
    rw [horCell_comp, Category.comp_id, Category.id_comp]
  refine (cancel_mono (leftUnitBracket G')).1 (e₁.trans ?_)
  rw [e₂, horCell_idArr_left]
  simp only [readCell, leftUnitorIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    asIso_hom, asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The long side of an arrow between degenerate triangles with an invertible first side is the
second side with an automorphism of the identity inserted before it. -/
theorem exists_whisker_eq {G G' : b ⟶ c} (φ φ' : G ⟶ G') {U : HoArrow (W _⦋2⦌)}
    (hs : U.src = levelMap (SimplexCategory.σ (0 : Fin 2)) (MarkedArr.edge G))
    (ht : U.tgt = levelMap (SimplexCategory.σ (0 : Fin 2)) (MarkedArr.edge G'))
    (h₀ : U.map (W.δ 0) = HoPoint.arrow (show MarkedArr.point G ⟶ MarkedArr.point G' from φ))
    (h₁ : U.map (W.δ 1) = HoPoint.arrow (show MarkedArr.point G ⟶ MarkedArr.point G' from φ'))
    (h₂ : (U.map (W.δ 2)).IsIso) :
    ∃ ζ : 𝟙 b ≅ 𝟙 b, φ' = (λ_ G).inv ≫ ζ.hom ▷ G ≫ (λ_ G).hom ≫ φ := by
  have hW := h.isPinned
  obtain ⟨u, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) U
    (p := ⟨triangleOf W (MarkedArr.edge G) 0 0 1⟩) (q := ⟨triangleOf W (MarkedArr.edge G') 0 0 1⟩)
    (hs.trans (levelMap_σ_eq_triangleOf _)) (ht.trans (levelMap_σ_eq_triangleOf _))
  let ζ₀ := hW.face _ (IsPinned.levelMap_δ_two (MarkedArr.edge G) 0 0 1)
    (IsPinned.levelMap_δ_two (MarkedArr.edge G') 0 0 1) u
  have : IsIso ζ₀ := (HoPoint.isIso_iff ζ₀).2 (by
    rw [hW.arrow_face]
    exact h₂)
  let v := unitCell (MarkedArr.edge G) 0 (markAt_self G).1
  let v' := unitCell (MarkedArr.edge G') 0 (markAt_self G').1
  let ζ : (idArr b).point ≅ (idArr b).point := (asIso v).symm ≪≫ asIso ζ₀ ≪≫ asIso v'
  refine ⟨isoOfCell ζ, ?_⟩
  have e := paste_readCell (G := G) (G' := G') φ ζ.hom
  rw [show v ≫ ζ.hom ≫ inv v' = ζ₀ by simp [ζ], paste_eq_face hW u rfl (HoPoint.arrow_injective (by
    rw [hW.arrow_face, arrow_readCell]
    exact h₀))] at e
  have e' := congrArg HoPoint.arrow e
  rw [hW.arrow_face, arrow_readCell] at e'
  exact HoPoint.arrow_injective (h₁.symm.trans e')

/-- Each automorphism of the identity is inserted before a 2-morphism by an arrow between degenerate
triangles. -/
theorem exists_arrow_whisker {G G' : b ⟶ c} (φ : G ⟶ G') (ζ : 𝟙 b ≅ 𝟙 b) :
    ∃ U : HoArrow (W _⦋2⦌),
      U.src = levelMap (SimplexCategory.σ (0 : Fin 2)) (MarkedArr.edge G) ∧
      U.tgt = levelMap (SimplexCategory.σ (0 : Fin 2)) (MarkedArr.edge G') ∧
      U.map (W.δ 0) = HoPoint.arrow (show MarkedArr.point G ⟶ MarkedArr.point G' from φ) ∧
      U.map (W.δ 1) = HoPoint.arrow (show MarkedArr.point G ⟶ MarkedArr.point G' from
        (λ_ G).inv ≫ ζ.hom ▷ G ≫ (λ_ G).hom ≫ φ) ∧
      (U.map (W.δ 2)).IsIso := by
  have hW := h.isPinned
  let z : (idArr b).point ⟶ (idArr b).point := ζ.hom
  have : IsIso z := ⟨ζ.inv, ζ.hom_inv_id, ζ.inv_hom_id⟩
  let ζ₀ := unitCell (MarkedArr.edge G) 0 (markAt_self G).1 ≫ z ≫
    inv (unitCell (MarkedArr.edge G') 0 (markAt_self G').1)
  obtain ⟨u, ⟨u₂, u₀⟩, -⟩ := hW.existsUnique_two
    (IsPinned.levelMap_δ_two (MarkedArr.edge G) 0 0 1)
    (IsPinned.levelMap_δ_zero (MarkedArr.edge G) (i := 0) (j := 0) (k := 1) le_rfl (by decide))
    (IsPinned.levelMap_δ_two (MarkedArr.edge G') 0 0 1)
    (IsPinned.levelMap_δ_zero (MarkedArr.edge G') (i := 0) (j := 0) (k := 1) le_rfl (by decide))
    ζ₀ (readCell (G := G) (G' := G') φ)
  refine ⟨HoPoint.arrow u, (levelMap_σ_eq_triangleOf _).symm, (levelMap_σ_eq_triangleOf _).symm,
    ?_, ?_, ?_⟩
  · exact (hW.arrow_face _ _ _ u).symm.trans ((congrArg HoPoint.arrow u₀).trans (arrow_readCell _))
  · refine (hW.arrow_face _ (IsPinned.levelMap_δ_one (MarkedArr.edge G) le_rfl (by decide))
      (IsPinned.levelMap_δ_one (MarkedArr.edge G') le_rfl (by decide)) u).symm.trans ?_
    rw [← paste_eq_face hW u u₂ u₀]
    exact (congrArg HoPoint.arrow (paste_readCell (G := G) (G' := G') φ z)).trans
      (arrow_readCell _)
  · have e := (hW.arrow_face _ _ _ u).symm.trans (congrArg HoPoint.arrow u₂)
    exact (congrArg HoArrow.IsIso e).mpr ((HoPoint.isIso_iff ζ₀).1 inferInstance)

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie

/-- Pseudofunctors keep the insertion of an endomorphism of an identity. -/
theorem map₂_unitWhisker {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C)
    {b c : B} (g : b ⟶ c) (ζ : 𝟙 b ⟶ 𝟙 b) :
    F.map₂ ((λ_ g).inv ≫ ζ ▷ g ≫ (λ_ g).hom) = (λ_ (F.map g)).inv ≫
      ((F.mapId b).inv ≫ F.map₂ ζ ≫ (F.mapId b).hom) ▷ F.map g ≫ (λ_ (F.map g)).hom := by
  have e : F.map₂ (λ_ g).hom ≫ F.map₂ ((λ_ g).inv ≫ ζ ▷ g ≫ (λ_ g).hom) =
      F.map₂ (ζ ▷ g) ≫ F.map₂ (λ_ g).hom := by
    rw [← F.map₂_comp, ← F.map₂_comp, Iso.hom_inv_id_assoc]
  have : IsIso (F.map₂ (λ_ g).hom) :=
    ⟨F.map₂ (λ_ g).inv, by rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id],
      by rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]⟩
  refine (cancel_epi (F.map₂ (λ_ g).hom)).1 (e.trans ?_)
  rw [F.map₂_left_unitor, F.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Bicategory.comp_whiskerRight, Bicategory.hom_inv_whiskerRight_assoc]

/-- A pseudofunctor that is an equivalence on 1-morphisms reflects the insertion of an automorphism
of an identity. -/
theorem exists_eq_unitWhisker {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C)
    [∀ x y, (F.mapFunctor x y).IsEquivalence] {b c : B} {g g' : b ⟶ c} {β β' : g ⟶ g'}
    (ζ : 𝟙 (F.obj b) ≅ 𝟙 (F.obj b))
    (h : F.map₂ β' = (λ_ (F.map g)).inv ≫ ζ.hom ▷ F.map g ≫ (λ_ (F.map g)).hom ≫ F.map₂ β) :
    ∃ ζ' : 𝟙 b ≅ 𝟙 b, β' = (λ_ g).inv ≫ ζ'.hom ▷ g ≫ (λ_ g).hom ≫ β := by
  let ξ : F.map (𝟙 b) ≅ F.map (𝟙 b) := F.mapId b ≪≫ ζ ≪≫ (F.mapId b).symm
  let ζ' : 𝟙 b ≅ 𝟙 b := (F.mapFunctor b b).preimageIso ξ
  have hζ' : F.map₂ ζ'.hom = (F.mapId b).hom ≫ ζ.hom ≫ (F.mapId b).inv :=
    (F.mapFunctor b b).map_preimage ξ.hom
  refine ⟨ζ', (F.mapFunctor b c).map_injective (h.trans ?_)⟩
  have e : (λ_ g).inv ≫ ζ'.hom ▷ g ≫ (λ_ g).hom ≫ β =
      ((λ_ g).inv ≫ ζ'.hom ▷ g ≫ (λ_ g).hom) ≫ β := by simp only [Category.assoc]
  refine Eq.trans ?_ (congrArg F.map₂ e).symm
  rw [F.map₂_comp, map₂_unitWhisker, hζ']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CobordismLurie
