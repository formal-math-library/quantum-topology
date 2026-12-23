import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction

/-!
# Triangles in the bicategory of a bisimplicial space

The 1-morphisms of the homotopy bicategory of a bisimplicial space with discrete marks are edges,
and the composite of two edges is the long side of one chosen triangle. Every triangle gives an
invertible 2-morphism from its long side to the composite of its short sides. Cells between
triangles are horizontal composites, tetrahedra give the associator and degenerate triangles the
unitors.

## Main results

* `Published2.Links.HigherCat.triangleCell`
* `Published2.Links.HigherCat.face_comp_triangleCell`
* `Published2.Links.HigherCat.triangleCell_assoc`
* `Published2.Links.HigherCat.triangleCell_left`, `triangleCell_right`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.HigherCat

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S}

/-- An equality of points, as a cell. -/
noncomputable abbrev cellOfEq (h : IsMarked σ) {N : ℕ} {x y : levelPoint W N} (e : x = y) :
    h.isPinned.Cell x y :=
  eqToHom (congrArg HoPoint.mk e)

variable {h : IsMarked σ} {a b c d : MarkedBicat h}

section Triangle

variable {f f' : MarkedArr h a b} {g g' : MarkedArr h b c} {l l' : MarkedArr h a c}
  {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)}

/-- A triangle with the sides `f`, `g` and `l`, as a cell from `l` to the composite. -/
noncomputable def triangleCell (hij : i ≤ j) (hjk : j ≤ k) (e₂ : edgeOf W ω i j = f.edge)
    (e₀ : edgeOf W ω j k = g.edge) (e₁ : edgeOf W ω i k = l.edge) :
    l.point ⟶ (compArr f g).point :=
  cellOfEq h e₁.symm ≫ bracket hij hjk (cellOfEq h e₂) (cellOfEq h e₀)

instance {hij : i ≤ j} {hjk : j ≤ k} {e₂ : edgeOf W ω i j = f.edge}
    {e₀ : edgeOf W ω j k = g.edge} {e₁ : edgeOf W ω i k = l.edge} :
    IsIso (triangleCell hij hjk e₂ e₀ e₁) :=
  have := isIso_bracket (hij := hij) (hjk := hjk) (cellOfEq h e₂) (cellOfEq h e₀)
  inferInstanceAs (IsIso (cellOfEq h e₁.symm ≫ bracket hij hjk (cellOfEq h e₂) (cellOfEq h e₀)))

/-- A cell between two triangles is a horizontal composite. -/
theorem face_comp_triangleCell {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    {e₂ : edgeOf W ω i j = f.edge} {e₀ : edgeOf W ω j k = g.edge} {e₁ : edgeOf W ω i k = l.edge}
    {e₂' : edgeOf W ω' i' j' = f'.edge} {e₀' : edgeOf W ω' j' k' = g'.edge}
    {e₁' : edgeOf W ω' i' k' = l'.edge}
    (w : h.isPinned.Cell (triangleOf W ω i j k) (triangleOf W ω' i' j' k')) :
    (show l.point ⟶ l'.point from h.isPinned.face _
        ((IsPinned.levelMap_δ_one ω hij hjk).trans e₁)
        ((IsPinned.levelMap_δ_one ω' hij' hjk').trans e₁') w) ≫ triangleCell hij' hjk' e₂' e₀' e₁' =
      triangleCell hij hjk e₂ e₀ e₁ ≫ horCell
        (h.isPinned.face _ ((IsPinned.levelMap_δ_two ω i j k).trans e₂)
          ((IsPinned.levelMap_δ_two ω' i' j' k').trans e₂') w)
        (h.isPinned.face _ ((IsPinned.levelMap_δ_zero ω hij hjk).trans e₀)
          ((IsPinned.levelMap_δ_zero ω' hij' hjk').trans e₀') w) := by
  obtain ⟨f, hf, hf'⟩ := f
  obtain ⟨f', hf₁, hf₁'⟩ := f'
  obtain ⟨g, hg, hg'⟩ := g
  obtain ⟨g', hg₁, hg₁'⟩ := g'
  obtain ⟨l, hl, hl'⟩ := l
  obtain ⟨l', hl₁, hl₁'⟩ := l'
  dsimp only at e₂ e₀ e₁ e₂' e₀' e₁'
  subst e₂ e₀ e₁ e₂' e₀' e₁'
  simp only [triangleCell, cellOfEq, eqToHom_refl]
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
    (congrArg (· ≫ _) (Category.id_comp _)).symm)
  refine (congrArg (· ≫ _) (paste_eq_face h.isPinned (hij := hij) (hjk := hjk) (hij' := hij')
    (hjk' := hjk') w rfl rfl).symm).trans ?_
  refine (paste_bracket _ _ _ _).trans (Eq.trans ?_ (bracket_horCell _ _ _ _).symm)
  exact congrArg₂ (bracket _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The faces of an equality of points with the same images are identities. -/
theorem face_cellOfEq {x y : levelPoint W N} {x' : levelPoint W M} (θ : ⦋M⦌ ⟶ ⦋N⦌)
    (hx : levelMap θ x = x') (hy : levelMap θ y = x') (e : x = y) :
    h.isPinned.face θ hx hy (cellOfEq h e) = 𝟙 _ := by
  subst e
  exact h.isPinned.face_id θ hx

/-- The cell of a triangle does not depend on the simplex around it. -/
theorem triangleCell_congr {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    {e₂ : edgeOf W ω i j = f.edge} {e₀ : edgeOf W ω j k = g.edge} {e₁ : edgeOf W ω i k = l.edge}
    {e₂' : edgeOf W ω' i' j' = f.edge} {e₀' : edgeOf W ω' j' k' = g.edge}
    {e₁' : edgeOf W ω' i' k' = l.edge}
    (e : triangleOf W ω i j k = triangleOf W ω' i' j' k') :
    triangleCell hij hjk e₂ e₀ e₁ = triangleCell hij' hjk' e₂' e₀' e₁' := by
  have key := face_comp_triangleCell (hij := hij) (hjk := hjk) (hij' := hij') (hjk' := hjk')
    (e₂ := e₂) (e₀ := e₀) (e₁ := e₁) (e₂' := e₂') (e₀' := e₀') (e₁' := e₁') (cellOfEq h e)
  rw [face_cellOfEq, face_cellOfEq, face_cellOfEq, horCell_id] at key
  exact ((Category.id_comp _).symm.trans (key.trans (Category.comp_id _))).symm

/-- The associator compares the two ways of cutting a tetrahedron into triangles. -/
theorem triangleCell_assoc {m : MarkedArr h c d} {q : MarkedArr h b d} {r : MarkedArr h a d}
    {t : Fin (N + 1)} {hij : i ≤ j} {hjk : j ≤ k} {hkt : k ≤ t}
    {e₀₁ : edgeOf W ω i j = f.edge} {e₁₂ : edgeOf W ω j k = g.edge} {e₂₃ : edgeOf W ω k t = m.edge}
    {e₀₂ : edgeOf W ω i k = l.edge} {e₁₃ : edgeOf W ω j t = q.edge}
    {e₀₃ : edgeOf W ω i t = r.edge} :
    triangleCell (hij.trans hjk) hkt e₀₂ e₂₃ e₀₃ ≫
        horCell (triangleCell hij hjk e₀₁ e₁₂ e₀₂) (𝟙 m.point) ≫ (assocIso f g m).hom =
      triangleCell hij (hjk.trans hkt) e₀₁ e₁₃ e₀₃ ≫
        horCell (𝟙 f.point) (triangleCell hjk hkt e₁₂ e₂₃ e₁₃) := by
  obtain ⟨f, hf, hf'⟩ := f
  obtain ⟨g, hg, hg'⟩ := g
  obtain ⟨l, hl, hl'⟩ := l
  obtain ⟨m, hm, hm'⟩ := m
  obtain ⟨q, hq, hq'⟩ := q
  obtain ⟨r, hr, hr'⟩ := r
  dsimp only at e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃
  subst e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃
  simp only [triangleCell, cellOfEq, eqToHom_refl]
  have e₁ := bracket_bracket_associator (h := h) (ω := ω) hij hjk hkt
    (f := ⟨edgeOf W ω i j, hf, hf'⟩) (g := ⟨edgeOf W ω j k, hg, hg'⟩)
    (k := ⟨edgeOf W ω k t, hm, hm'⟩) (𝟙 _) (𝟙 _) (𝟙 _)
  refine Eq.trans ?_ (e₁.trans ?_)
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((bracket_horCell _ _ _ _).trans ?_)
    exact congrArg₂ (bracket _ _) ((Category.id_comp _).trans (Category.id_comp _))
      (Category.id_comp _)
  · symm
    refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((bracket_horCell _ _ _ _).trans ?_)
    exact congrArg₂ (bracket _ _) (Category.id_comp _)
      ((Category.id_comp _).trans (Category.id_comp _))

end Triangle

section Unit

variable {f : MarkedArr h a b} {u : MarkedArr h a a} {v : MarkedArr h b b} {N M : ℕ}
  {ω : levelPoint W N} {ω' : levelPoint W M} {i t : Fin (N + 1)} {i' : Fin (M + 1)}

/-- A degenerate edge, compared with the identity edge of its mark. -/
noncomputable def degenerateToId (e : edgeOf W ω i i = u.edge) : u.point ⟶ (idArr a).point :=
  cellOfEq h e.symm ≫ unitCell ω i (markAt_eq_of_cell le_rfl (cellOfEq h e)).1

instance {e : edgeOf W ω i i = u.edge} : IsIso (degenerateToId e) :=
  inferInstanceAs (IsIso (cellOfEq h e.symm ≫
    unitCell ω i (markAt_eq_of_cell le_rfl (cellOfEq h e)).1))

/-- The comparison does not depend on the simplex around the edge. -/
theorem degenerateToId_congr (e : edgeOf W ω i i = u.edge) (e' : edgeOf W ω' i' i' = u.edge) :
    degenerateToId e = degenerateToId e' := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (markAt_eq_of_cell le_rfl (cellOfEq h e)).1
    (markAt_eq_of_cell le_rfl (cellOfEq h e')).1
  have hv : levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ i') ω' :=
    (IsPinned.levelMap_edge_vertex ω le_rfl).1.symm.trans
      ((congrArg (levelMap _) (e.trans e'.symm)).trans (IsPinned.levelMap_edge_vertex ω' le_rfl).1)
  have hc : ∀ {x y : levelPoint W 0} {x' y' : levelPoint W 1} (hx : levelMap _ x = x')
      (hy : levelMap _ y = y') (q : x = y), h.isPinned.face (SimplexCategory.σ (0 : Fin 1)) hx hy
        (cellOfEq h q) = cellOfEq h (hx.symm.trans ((congrArg _ q).trans hy)) := by
    rintro x _ _ _ rfl rfl rfl
    exact h.isPinned.face_id _ rfl
  rw [h.isPinned.cell_zero_eq κ (cellOfEq h hv), vertexCell, hc] at hκ
  rw [degenerateToId, degenerateToId, ← hκ, ← Category.assoc, eqToHom_trans]

/-- A triangle with a degenerate first side gives the inverse of the left unitor. -/
theorem triangleCell_left {hit : i ≤ t} (e₂ : edgeOf W ω i i = u.edge)
    (e₀ : edgeOf W ω i t = f.edge) :
    triangleCell le_rfl hit e₂ e₀ e₀ ≫ horCell (degenerateToId e₂) (𝟙 f.point) ≫
      (leftUnitorIso f).hom = 𝟙 f.point := by
  obtain ⟨f, hf, hf'⟩ := f
  obtain ⟨u, hu, hu'⟩ := u
  dsimp only at e₂ e₀
  subst e₂ e₀
  simp only [triangleCell, degenerateToId, cellOfEq, eqToHom_refl]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
    (bracket_leftUnitor (h := h) (ω := ω) (f := ⟨edgeOf W ω i t, hf, hf'⟩) hit
      (markAt_eq_of_cell (f := ⟨edgeOf W ω i i, hu, hu'⟩) le_rfl (𝟙 _)).1 (𝟙 _)))
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((bracket_horCell _ _ _ _).trans ?_)
  exact congrArg₂ (bracket _ _) ((Category.id_comp _).trans (Category.id_comp _))
    (Category.id_comp _)

/-- A triangle with a degenerate second side gives the inverse of the right unitor. -/
theorem triangleCell_right {hit : i ≤ t} (e₂ : edgeOf W ω i t = f.edge)
    (e₀ : edgeOf W ω t t = v.edge) :
    triangleCell hit le_rfl e₂ e₀ e₂ ≫ horCell (𝟙 f.point) (degenerateToId e₀) ≫
      (rightUnitorIso f).hom = 𝟙 f.point := by
  obtain ⟨f, hf, hf'⟩ := f
  obtain ⟨v, hv, hv'⟩ := v
  dsimp only at e₂ e₀
  subst e₂ e₀
  simp only [triangleCell, degenerateToId, cellOfEq, eqToHom_refl]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
    (bracket_rightUnitor (h := h) (ω := ω) (f := ⟨edgeOf W ω i t, hf, hf'⟩) hit
      (markAt_eq_of_cell (f := ⟨edgeOf W ω t t, hv, hv'⟩) le_rfl (𝟙 _)).1 (𝟙 _)))
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ((bracket_horCell _ _ _ _).trans ?_)
  exact congrArg₂ (bracket _ _) (Category.id_comp _)
    ((Category.id_comp _).trans (Category.id_comp _))

end Unit

end Published2.Links.HigherCat
