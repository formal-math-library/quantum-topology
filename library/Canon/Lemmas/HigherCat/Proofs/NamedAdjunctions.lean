import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.NamedCell
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Descent

/-!
# Adjunctions with the unit and the counit of an adjunction cell

An adjunction cell of a double Segal space names a unit and a counit.  Over its right adjoint lies a
1-morphism of the homotopy bicategory with a left adjoint, a unit and a counit in the components of
the named ones.

## Main results

* `HigherCat.exists_isLevelZigzag_of_unitCounitCellOf`: the zigzag data of an adjunction cell.
* `HigherCat.exists_adjunction_cellClass`: the adjunction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart HigherFusion.DualizablePart
open CobordismLurie.DualizablePart (edgeCellClass cellClass edgeCellClass_comp_left
  edgeCellClass_comp_right)

noncomputable section

namespace HigherCat

/-- The horizontal composite of two invertible cells is invertible. -/
instance {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {N : ℕ}
    {ω : levelPoint W N} {i j k i' j' k' : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j')
    (hjk' : j' ≤ k') (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')) [IsIso α] [IsIso β] :
    IsIso (hW.hcomp hij hjk hij' hjk' α β) :=
  ⟨hW.hcomp hij' hjk' hij hjk (inv α) (inv β),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, hW.hcomp_id]⟩

section Marked

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} (φ : W ⟶ W')
  (hc : IsCompleteSegalSpace (W' _⦋1⦌)) {ω : levelPoint W 4}
  {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
  {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)}
  {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
  {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
  {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a}

include hc in
/-- The middle edges of a simplex with the triangle identities are adjoint, with the components of
the given unit and the given counit. -/
theorem exists_adjunction_of_isTriangleData [IsIso α] [IsIso β]
    (hd : h.isPinned.IsTriangleData α β η ε)
    (A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) :
    ∃ adj : Bicategory.Adjunction f g, cellClass φ adj.unit = edgeCellClass (h := h) φ η ∧
      cellClass φ adj.counit = edgeCellClass (h := h) φ ε := by
  let B₀ := asIso β ≪≫ B₂
  let A₃ : (⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point := (asIso α).symm ≪≫ A₁
  let h₁ := (markAt_eq_of_cell (by decide : (1 : Fin 5) ≤ 2) A₁.hom).1
  let h₂ := (markAt_eq_of_cell (by decide : (1 : Fin 5) ≤ 2) A₁.hom).2
  let η' := inv (unitCell ω 1 h₁) ≫ η ≫ middleBracket A₁ B₂
  let ε' := inv (firstBracket B₀ A₁) ≫ ε ≫ unitCell ω 2 h₂
  have congr : ∀ (α' : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (β' : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso α'] [IsIso β'] η₁ ε₁,
      α = α' → β = β' → η = η₁ → ε = ε₁ → h.isPinned.IsTriangleData α' β' η₁ ε₁ := by
    intro α' β' _ _ η₁ ε₁ e₁ e₂ e₃ e₄
    subst e₁ e₂ e₃ e₄
    exact hd
  have hd' : h.isPinned.IsTriangleData (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (unitOn A₁ B₂ η')
      (counitOn B₀ A₁ ε') :=
    congr _ _ _ _ (by simp [A₃]) (by simp [B₀]) (by simp [unitOn, η']) (by simp [counitOn, ε'])
  obtain ⟨hl, hr⟩ := (triangles_iff (f := f) (g := g) η' ε').2
    ((isTriangleData_on_iff B₀ A₁ B₂ A₃ η' ε').1 hd')
  exact ⟨⟨η', ε', hl, hr⟩,
    (edgeCellClass_comp_left (h := h) φ hc _ _).trans (edgeCellClass_comp_right (h := h) φ hc _ _),
    (edgeCellClass_comp_left (h := h) φ hc _ _).trans (edgeCellClass_comp_right (h := h) φ hc _ _)⟩

end Marked

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows in
/-- An adjunction cell of a space whose row of triangles is complete has a path from its last
triangle to its first, which with its unit and its counit makes zigzag data. -/
theorem exists_isLevelZigzag_of_unitCounitCellOf (hc : IsCompleteSegalSpace (Y _⦋2⦌))
    {z : levelPoint Y 4} {η ε : HoArrow (Y _⦋1⦌)} (h : UnitCounitCellOf Y z η ε) :
    ∃ q, IsLevelZigzag z q η ε := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hTT', hT'T, hηs, hηt, hεs, hεt, hη',
    hε', ⟨W₁, hW₁s, hW₁t, hW₁₂, hW₁₀, hW₁₁⟩, ⟨V₁, hV₁s, hV₁t, hV₁₂, hV₁₀, hV₁₁⟩,
    ⟨W₂, hW₂s, hW₂t, hW₂₂, hW₂₀, hW₂₁⟩, ⟨V₂, hV₂s, hV₂t, hV₂₂, hV₂₀, hV₂₁⟩,
    ⟨zl, hzl, hzl'⟩, ⟨zr, hzr, hzr'⟩⟩ := h
  have hT's : T'.src = triangleOf Y z 2 3 4 := hTT'.endpoints.1.symm.trans hTt
  have hT't : T'.tgt = triangleOf Y z 0 1 2 := hT'T.endpoints.1.trans hTs
  have hT'i : T'.IsIso :=
    ⟨⟨T, by rw [hT's, ← hTt]; exact hT'T⟩, ⟨T, by rw [hT't, ← hTs]; exact hTT'⟩⟩
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋2⦌)) T'
    (p := ⟨triangleOf Y z 2 3 4⟩) (q := ⟨triangleOf Y z 0 1 2⟩) hT's hT't
  have : IsIso f := (HoPoint.isIso_iff f).2 (by rw [hf]; exact hT'i)
  obtain ⟨q, hqs, hqt, hq⟩ := isPath_of_isIso hc f
  rw [hf] at hq
  have hV : ∀ v, copyVertex q v = T'.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op) :=
    fun v => by rw [copyVertex, copyArrow, hq]
  have hv : ∀ (v : Fin 3) (j : Fin 5),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ SimplexCategory.mkOfLeComp (0 : Fin 5) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2)
        le_sup_left le_sup_left = SimplexCategory.const ⦋0⦌ ⦋4⦌ j →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) T'.tgt =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) z := fun v j e => by
    rw [hT't]
    exact IsPinned.levelMap_levelMap e z
  have hη₁ : η.map (Y.δ 1) = HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z) :=
    (map_source_of_sides hW₁₂ hW₁₀).trans
      (congrArg HoArrow.id (IsPinned.levelMap_edge_vertex z (by decide)).2)
  have hε₀ : ε.map (Y.δ 0) = HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) z) :=
    (map_target_of_sides hV₁₂ hV₁₀).trans
      (congrArg HoArrow.id (IsPinned.levelMap_edge_vertex z (by decide)).1)
  have hη₀ : HoArrow.IsComposite (η.map (Y.δ 0)) (copyVertex q 1)
      (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z)) := by
    rw [hV, ← hv 1 1 (by decide)]
    exact unit_target_of_copy hrows hT'i hη' (map_target_of_sides hW₂₂ hW₂₀)
  have hε₁ : HoArrow.IsComposite (ε.map (Y.δ 1)) (copyVertex q 0)
      (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) z)) := by
    rw [hV, ← hv 0 0 (by decide)]
    exact counit_source_of_copy hrows hT'i hε' (map_source_of_sides hV₂₂ hV₂₀)
  have hzri : zr.IsIso := by
    have he := hzr'.endpoints
    obtain ⟨a, ha⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) zr
      (p := ⟨edgeOf Y z 0 1⟩) (q := ⟨(T'.map (Y.δ 2)).src⟩) he.2.1.symm he.1
    obtain ⟨b, hb⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) (T'.map (Y.δ 2))
      (p := ⟨(T'.map (Y.δ 2)).src⟩) (q := ⟨edgeOf Y z 0 1⟩) rfl he.2.2.symm
    have : IsIso b := (HoPoint.isIso_iff b).2 (by rw [hb]; exact hT'i.map _)
    have e : a ≫ b = 𝟙 _ :=
      (HoPoint.isComposite_arrow_iff a b (𝟙 _)).1 (by rw [ha, hb]; exact hzr')
    obtain rfl : a = inv b := by
      rw [← cancel_mono b, e, IsIso.inv_hom_id]
    rw [← ha]
    exact (HoPoint.isIso_iff (inv b)).1 inferInstance
  refine ⟨q, hqs, hqt, hηs, hηt, hη₁, hη₀, hεs, hεt, hε₁, hε₀,
    ⟨W₁, V₁, zr, hW₁s, hW₁t, hW₁₂, hW₁₀, hV₁s, hV₁t, hV₁₂, hV₁₀, ?_, hzri⟩,
    ⟨W₂, V₂, zl, T.map (Y.δ 0), hW₂s, hW₂t, ?_, hW₂₀, hV₂s, hV₂t, hV₂₂, ?_, ?_, hzl'⟩⟩
  · rw [hW₁₁, hV₁₁]; exact hzr
  · simp only [SimplicialObject.δ] at hW₂₂ hη' ⊢
    rw [hW₂₂, hV, ← map_map_vertex T' (SimplexCategory.δ (0 : Fin 3))
      (SimplexCategory.δ (1 : Fin 2)) (v := 1) (by decide)]
    exact hη'
  · rw [hV₂₀, copyArrow, hq]; exact hε'
  · rw [hW₂₁, hV₂₁]; exact hzl

/-- An adjunction cell is covered by a simplex of the pinned space with the triangle identities,
with the given pinned edge over its right adjoint and the components of its unit and its counit. -/
theorem exists_pinned_isTriangleData (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    {η ε : HoArrow (Y _⦋1⦌)} (h : UnitCounitCellOf Y z η ε) (c : levelPoint (Bridge.pinned Y) 1)
    (hz : SSet.π₀.mk (mapPoint (pinnedι Y) c) = SSet.π₀.mk (edgeOf Y z 2 3)) :
    ∃ ω : levelPoint (Bridge.pinned Y) 4, mapPoint (pinnedι Y) ω = z ∧
      SSet.π₀.mk (edgeOf (Bridge.pinned Y) ω 2 3) = SSet.π₀.mk c ∧
    ∃ (a : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
      (b : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3))
      (_ : IsIso a) (_ : IsIso b)
      (η' : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
      (ε' : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
      (isPinned_pinned hrows hcols).IsTriangleData a b η' ε' ∧
      edgeCellClass (h := isMarked_pinned hrows hcols) (pinnedι Y) η' = η.edgeClass ∧
      edgeCellClass (h := isMarked_pinned hrows hcols) (pinnedι Y) ε' = ε.edgeClass := by
  obtain ⟨q, h⟩ := exists_isLevelZigzag_of_unitCounitCellOf hrows hc₂ h
  obtain ⟨ω, rfl, hπ, ⟨κ₀, h₀⟩, ⟨κ₁, h₁⟩, κ₂, h₂⟩ :=
    exists_pinned_simplex hrows hcols h.src_copy h.tgt_copy c hz
  have := isIso_cell_zero hrows hcols κ₀
  have := isIso_cell_zero hrows hcols κ₁
  obtain ⟨η', hη⟩ := exists_edgeCell_lift hrows hcols η
    (h.src_unit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 1 1).symm)
    (h.tgt_unit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 1 3).symm)
    (IsPinned.levelMap_edge_vertex ω (by decide)).1 (IsPinned.levelMap_edge_vertex ω (by decide)).1
    (𝟙 _) ((pinnedImage_id _).trans
      ((congrArg HoArrow.id (levelMap_mapPoint (pinnedι Y) _ ω).symm).trans h.unit_source.symm))
    (IsPinned.levelMap_edge_vertex ω (by decide)).2 (IsPinned.levelMap_edge_vertex ω (by decide)).2
    (inv κ₁) (Eq.symm (HoArrow.eq_of_inverse (hrows _) (isComposite_pinnedImage_inv κ₁).1
      (h₁.symm ▸ h.unit_target)))
  obtain ⟨ε', hε⟩ := exists_edgeCell_lift hrows hcols ε
    (h.src_counit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 0 2).symm)
    (h.tgt_counit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 2 2).symm)
    (IsPinned.levelMap_edge_vertex ω (by decide)).1 (IsPinned.levelMap_edge_vertex ω (by decide)).1
    (inv κ₀) (Eq.symm (HoArrow.eq_of_inverse (hrows _) (isComposite_pinnedImage_inv κ₀).1
      (h₀.symm ▸ h.counit_source)))
    (IsPinned.levelMap_edge_vertex ω (by decide)).2 (IsPinned.levelMap_edge_vertex ω (by decide)).2
    (𝟙 _) ((pinnedImage_id _).trans
      ((congrArg HoArrow.id (levelMap_mapPoint (pinnedι Y) _ ω).symm).trans h.counit_target.symm))
  obtain ⟨hr, a, b, ha, hb, ε₁, hd⟩ := exists_isTriangleData_of_lifts hrows hcols h κ₀ h₀ κ₁ h₁ κ₂
    h₂ η' hη ε' hε
  have e := (isPinned_pinned hrows hcols).hcomp_rightZigzag_comp a b η' ε₁ hd.left ε'
  exact ⟨ω, rfl, hπ, a, b, ha, hb, η', ε₁, hd, congrArg HoArrow.edgeClass hη,
    (edgeCellClass_comp_left (h := isMarked_pinned hrows hcols) (pinnedι Y) hc₁ _ ε₁).symm.trans
      ((congrArg (edgeCellClass (h := isMarked_pinned hrows hcols) (pinnedι Y)) e).trans
        (congrArg HoArrow.edgeClass hε))⟩

/-- **The unit and the counit of an adjunction cell are those of an adjunction.** A 1-morphism over
the right adjoint of an adjunction cell has a left adjoint over that of the cell, with a unit and a
counit in the components of those of the cell. -/
theorem exists_adjunction_cellClass (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (g : a ⟶ b) {z : levelPoint Y 4} {η ε : HoArrow (Y _⦋1⦌)} (h : UnitCounitCellOf Y z η ε)
    (hg : SSet.π₀.mk (mapPoint (pinnedι Y) g.edge) = SSet.π₀.mk (edgeOf Y z 2 3)) :
    ∃ (f : b ⟶ a) (adj : Bicategory.Adjunction f g),
      SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk (edgeOf Y z 1 2) ∧
      cellClass (pinnedι Y) adj.unit = η.edgeClass ∧
      cellClass (pinnedι Y) adj.counit = ε.edgeClass := by
  obtain ⟨ω, rfl, hω, α, β, _, _, η', ε', hd, hη, hε⟩ :=
    exists_pinned_isTriangleData hrows hcols hc₁ hc₂ h g.edge hg
  obtain ⟨B₂⟩ : Nonempty ((⟨edgeOf (Bridge.pinned Y) ω 2 3⟩ :
      HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)) ≅ MarkedArr.point g) :=
    HoPoint.nonempty_iso_of_π₀_eq hω
  have h₂ := markAt_eq_of_cell (h := isMarked_pinned hrows hcols) (f := g)
    (by decide : (2 : Fin 5) ≤ 3) B₂.hom
  have h₁ := markOf_eq_of_cell (h := isMarked_pinned hrows hcols) α
  let f : b ⟶ a := ⟨edgeOf (Bridge.pinned Y) ω 1 2, h₁.1.trans ((congrArg (markOf _)
      (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1).trans h₂.2),
    (congrArg (markOf _)
      (IsPinned.levelMap_edge_vertex ω (by decide : (1 : Fin 5) ≤ 2)).2).trans h₂.1⟩
  obtain ⟨adj, h₁, h₂⟩ := exists_adjunction_of_isTriangleData (h := isMarked_pinned hrows hcols)
    (f := f) (g := g) (pinnedι Y) hc₁ hd (Iso.refl _) B₂
  exact ⟨f, adj, congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 1 2),
    h₁.trans hη, h₂.trans hε⟩

end HigherCat
