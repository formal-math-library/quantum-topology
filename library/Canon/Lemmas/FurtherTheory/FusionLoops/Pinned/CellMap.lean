import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.ChainPins

/-!
# Images of cells under maps of pinned bisimplicial spaces

* `mapCell`: the image of a cell, between given names of the images of its ends.
* `exists_pinned_point`: Pins of the vertices of a simplex give a pinned simplex.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The image of a point of a level under a map of bisimplicial spaces. -/
abbrev mapPoint (φ : W ⟶ W') {a : ℕ} (x : levelPoint W a) : levelPoint W' a :=
  ((φ.app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- Images commute with operators. -/
theorem levelMap_mapPoint (φ : W ⟶ W') {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint W a) :
    levelMap θ (mapPoint φ x) = mapPoint φ (levelMap θ x) :=
  (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) x) (φ.naturality θ.op)).symm

/-- The degenerate simplex on a point. -/
abbrev pointSimplex (N : ℕ) (x : levelPoint W 0) : levelPoint W N :=
  levelMap (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0) x

namespace IsPinned

variable (hW : IsPinned W) (hW' : IsPinned W') (φ : W ⟶ W')

/-- The image of a cell, between given names of the images of its ends. -/
noncomputable def mapCell {a : ℕ} {x y : levelPoint W a} {x' y' : levelPoint W' a}
    (hx : mapPoint φ x = x') (hy : mapPoint φ y = y') (f : hW.Cell x y) : hW'.Cell x' y' := by
  subst hx hy
  exact (HoPoint.map (φ.app (op ⦋a⦌))).map f

variable {a c : ℕ} {x y z : levelPoint W a} {x' y' z' : levelPoint W' a}
  {hx : mapPoint φ x = x'} {hy : mapPoint φ y = y'} {hz : mapPoint φ z = z'}

/-- The arrow of the image of a cell is the image of its arrow. -/
theorem arrow_mapCell (f : hW.Cell x y) :
    HoPoint.arrow (hW.mapCell hW' φ hx hy f) = (HoPoint.arrow f).map (φ.app (op ⦋a⦌)) := by
  subst hx hy
  rfl

/-- Images of composites are composites of images. -/
theorem mapCell_comp (f : hW.Cell x y) (g : hW.Cell y z) :
    hW.mapCell hW' φ hx hz (f ≫ g) =
      hW.mapCell hW' φ hx hy f ≫ hW.mapCell hW' φ hy hz g := by
  subst hx hy hz
  exact (HoPoint.map (φ.app (op ⦋a⦌))).map_comp f g

/-- Images of identities are identities. -/
theorem mapCell_id : hW.mapCell hW' φ hx hx (𝟙 (⟨x⟩ : HoPoint (hW.segal a))) = 𝟙 _ := by
  subst hx
  exact (HoPoint.map (φ.app (op ⦋a⦌))).map_id _

/-- Images of invertible cells are invertible. -/
theorem isIso_mapCell (f : hW.Cell x y) [IsIso f] : IsIso (hW.mapCell hW' φ hx hy f) :=
  ⟨hW.mapCell hW' φ hy hx (inv f),
    by rw [← mapCell_comp, IsIso.hom_inv_id, mapCell_id],
    by rw [← mapCell_comp, IsIso.inv_hom_id, mapCell_id]⟩

/-- Images commute with faces. -/
theorem mapCell_face (θ : ⦋c⦌ ⟶ ⦋a⦌) {x₁ y₁ : levelPoint W c} {x₁' y₁' : levelPoint W' c}
    (h₁ : levelMap θ x = x₁) (h₂ : levelMap θ y = y₁) (k₁ : mapPoint φ x₁ = x₁')
    (k₂ : mapPoint φ y₁ = y₁') (l₁ : levelMap θ x' = x₁') (l₂ : levelMap θ y' = y₁')
    (f : hW.Cell x y) :
    hW.mapCell hW' φ k₁ k₂ (hW.face θ h₁ h₂ f) =
      hW'.face θ l₁ l₂ (hW.mapCell hW' φ hx hy f) := by
  apply HoPoint.arrow_injective
  rw [arrow_mapCell, arrow_face, arrow_face, arrow_mapCell, HoArrow.map_map, HoArrow.map_map,
    φ.naturality θ.op]

section Simplex

variable {N : ℕ} {ω : levelPoint W N}

/-- The name of the image of an edge of a simplex. -/
theorem mapPoint_edgeOf (ω : levelPoint W N) (i j : Fin (N + 1)) :
    mapPoint φ (edgeOf W ω i j) = edgeOf W' (mapPoint φ ω) i j :=
  (levelMap_mapPoint φ _ ω).symm

/-- The name of the image of a triangle of a simplex. -/
theorem mapPoint_triangleOf (ω : levelPoint W N) (i j k : Fin (N + 1)) :
    mapPoint φ (triangleOf W ω i j k) = triangleOf W' (mapPoint φ ω) i j k :=
  (levelMap_mapPoint φ _ ω).symm

/-- The image of a cell between edges of a simplex. -/
noncomputable def mapEdge {i j i' j' : Fin (N + 1)}
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    hW'.Cell (edgeOf W' (mapPoint φ ω) i j) (edgeOf W' (mapPoint φ ω) i' j') :=
  hW.mapCell hW' φ (mapPoint_edgeOf φ ω i j) (mapPoint_edgeOf φ ω i' j') f

end Simplex

end IsPinned

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

namespace Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Pins of the vertices of a simplex give a pinned simplex. -/
theorem exists_pinned_point {n : ℕ} (z : levelPoint Y n)
    (x : Fin (n + 1) → levelPoint (pinned Y) 0)
    (h : ∀ v, mapPoint (pinnedι Y) (x v) = levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) z) :
    ∃ s : levelPoint (pinned Y) n, mapPoint (pinnedι Y) s = z ∧
      ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) s = x v := by
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋n⦌) (b := op ⦋0⦌) (SSet.const z)
    (fun v => (SSet.const (x v) : Δ[0] ⟶ _)) fun v => by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (h v)
  obtain ⟨s, rfl⟩ : ∃ s, φ = SSet.const s := ⟨_, eq_const_yonedaEquiv _⟩
  simp only [SSet.const_comp] at hφ hv
  exact ⟨s, eq_of_const_eq hφ, fun v => eq_of_const_eq (hv v)⟩

/-- A pinned simplex is determined by its image and its pinned vertices. -/
theorem pinned_point_ext {n : ℕ} {s t : levelPoint (pinned Y) n}
    (h : mapPoint (pinnedι Y) s = mapPoint (pinnedι Y) t)
    (hv : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) s =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) t) : s = t := by
  refine eq_of_const_eq (pinned_hom_ext (Y := Y) (T := Δ[0]) (a := op ⦋n⦌) (b := op ⦋0⦌) ?_
    fun v => ?_)
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const h
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hv v)

end Bridge

end HigherCat

end FurtherTheory.FusionLoops
