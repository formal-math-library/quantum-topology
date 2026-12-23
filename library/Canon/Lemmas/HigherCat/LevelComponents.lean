import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.DiscretePullback
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Path components of a level on a localisation of diagrams of simplicial sets

Let `W` be a class of maps of diagrams of simplicial sets each of which is a weak homotopy
equivalence in every level. The set of path components of a fixed level is a functor on the
diagrams that turns the maps of `W` into bijections, so it passes to the localisation at `W`.
A morphism of the localisation thus has a map of path components in every level, and for the
class of a map of diagrams it is the map induced by that map.

## Main definitions and statements

* `HigherCat.levelComponents W hW j`: the path components of the level `j`, as a functor on the
  localisation at `W`.
* `HigherCat.levelComponentsMap W hW j φ`: the map of path components of the level `j` induced
  by a morphism `φ` of the localisation.
* `HigherCat.levelComponentsMap_Q_map`: for the class of a map of diagrams this is the map that
  it induces on path components.
* `HigherCat.Q_map_eq_of_cylinder`: in the localisation at a class that contains the levelwise
  weak homotopy equivalences, two maps of diagrams joined by a simplicial homotopy have the
  same class.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {J : Type*} [Category J] (W : MorphismProperty (J ⥤ SSet.{u}))
  (hW : ∀ ⦃F G : J ⥤ SSet.{u}⦄ (f : F ⟶ G), W f → ∀ j : J, IsWeakEquivalence (f.app j))

include hW in
/-- The path components of a level turn the maps of a class of levelwise weak homotopy
equivalences into bijections. -/
theorem isInvertedBy_evaluation_comp_π₀Functor (j : J) :
    W.IsInvertedBy ((evaluation J SSet.{u}).obj j ⋙ SSet.π₀Functor) := fun _ _ f hf =>
  (isIso_iff_bijective _).2 (hW f hf j).bijective_mapπ₀

/-- The set of path components of the level `j`, as a functor on the localisation of the
diagrams of simplicial sets at a class `W` of levelwise weak homotopy equivalences. -/
noncomputable def levelComponents (j : J) : W.Localization ⥤ Type u :=
  Localization.Construction.lift ((evaluation J SSet.{u}).obj j ⋙ SSet.π₀Functor)
    (isInvertedBy_evaluation_comp_π₀Functor W hW j)

/-- The morphism of sets of path components of the level `j` induced by a morphism of the
localisation at a class `W` of levelwise weak homotopy equivalences. -/
noncomputable def levelComponentsHom (j : J) {F G : J ⥤ SSet.{u}}
    (φ : W.Q.obj F ⟶ W.Q.obj G) : SSet.π₀Functor.obj (F.obj j) ⟶ SSet.π₀Functor.obj (G.obj j) :=
  (levelComponents W hW j).map φ

/-- The identity of the localisation induces the identity of the set of path components. -/
theorem levelComponentsHom_id (j : J) (F : J ⥤ SSet.{u}) :
    levelComponentsHom W hW j (𝟙 (W.Q.obj F)) = 𝟙 _ :=
  (levelComponents W hW j).map_id _

/-- A composite of the localisation induces the composite on path components. -/
theorem levelComponentsHom_comp (j : J) {F G H : J ⥤ SSet.{u}} (φ : W.Q.obj F ⟶ W.Q.obj G)
    (ψ : W.Q.obj G ⟶ W.Q.obj H) :
    levelComponentsHom W hW j (φ ≫ ψ) =
      levelComponentsHom W hW j φ ≫ levelComponentsHom W hW j ψ :=
  (levelComponents W hW j).map_comp _ _

/-- The class of a map of diagrams induces on path components the morphism induced by that
map. -/
theorem levelComponentsHom_Q_map (j : J) {F G : J ⥤ SSet.{u}} (f : F ⟶ G) :
    levelComponentsHom W hW j (W.Q.map f) = SSet.π₀Functor.map (f.app j) :=
  Category.id_comp _

/-- The map of path components of the level `j` induced by a morphism of the localisation at a
class `W` of levelwise weak homotopy equivalences. -/
noncomputable def levelComponentsMap (j : J) {F G : J ⥤ SSet.{u}}
    (φ : W.Q.obj F ⟶ W.Q.obj G) : SSet.π₀ (F.obj j) → SSet.π₀ (G.obj j) :=
  ⇑(ConcreteCategory.hom (levelComponentsHom W hW j φ))

/-- The identity of the localisation fixes every path component. -/
theorem levelComponentsMap_id (j : J) (F : J ⥤ SSet.{u}) (v : SSet.π₀ (F.obj j)) :
    levelComponentsMap W hW j (𝟙 (W.Q.obj F)) v = v := by
  unfold levelComponentsMap
  rw [levelComponentsHom_id]
  rfl

/-- A composite of the localisation acts on path components as the composite of the maps. -/
theorem levelComponentsMap_comp (j : J) {F G H : J ⥤ SSet.{u}} (φ : W.Q.obj F ⟶ W.Q.obj G)
    (ψ : W.Q.obj G ⟶ W.Q.obj H) (v : SSet.π₀ (F.obj j)) :
    levelComponentsMap W hW j (φ ≫ ψ) v =
      levelComponentsMap W hW j ψ (levelComponentsMap W hW j φ v) := by
  unfold levelComponentsMap
  rw [levelComponentsHom_comp]
  rfl

/-- The class of a map of diagrams acts on path components as the map induced by that map. -/
theorem levelComponentsMap_Q_map (j : J) {F G : J ⥤ SSet.{u}} (f : F ⟶ G)
    (v : SSet.π₀ (F.obj j)) :
    levelComponentsMap W hW j (W.Q.map f) v = SSet.mapπ₀ (f.app j) v := by
  unfold levelComponentsMap
  rw [levelComponentsHom_Q_map]
  rfl

/-! ### Homotopic maps -/

/-- The projection of the cylinder on a simplicial set is a weak homotopy equivalence. -/
theorem isWeakEquivalence_fst_stdSimplex_one (X : SSet.{u}) :
    IsWeakEquivalence (fst X (Δ[1] : SSet.{u})) :=
  (isWeakEquivalence_ι₁ X).of_comp_left (by
    rw [SSet.ι₁_fst]
    exact isWeakEquivalence_id X)

omit hW in
/-- Homotopic maps of diagrams have the same class. Let `W` be a class of maps of diagrams of
simplicial sets that contains the levelwise weak homotopy equivalences. Two maps of diagrams
`f` and `g` from `F` to `G` that are the two ends of a map from the cylinder `F × Δ[1]`, the
product of `F` with the constant diagram on the interval, have the same class in the
localisation at `W`. -/
theorem Q_map_eq_of_cylinder
    (hW' : ∀ ⦃F G : J ⥤ SSet.{u}⦄ (f : F ⟶ G), (∀ j : J, IsWeakEquivalence (f.app j)) → W f)
    {F G : J ⥤ SSet.{u}} (H : F ⊗ (Functor.const J).obj Δ[1] ⟶ G) {f g : F ⟶ G}
    (h₀ : ∀ j : J, SSet.ι₀ ≫ H.app j = f.app j) (h₁ : ∀ j : J, SSet.ι₁ ≫ H.app j = g.app j) :
    W.Q.map f = W.Q.map g := by
  have : IsIso (W.Q.map (fst F ((Functor.const J).obj Δ[1]))) :=
    W.Q_inverts _ (hW' _ fun j => isWeakEquivalence_fst_stdSimplex_one (F.obj j))
  let i₀ : F ⟶ F ⊗ (Functor.const J).obj Δ[1] := lift (𝟙 F)
    { app := fun j => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) }
  let i₁ : F ⟶ F ⊗ (Functor.const J).obj Δ[1] := lift (𝟙 F)
    { app := fun j => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) }
  have e₀ : i₀ ≫ H = f := by
    ext j : 2
    exact h₀ j
  have e₁ : i₁ ≫ H = g := by
    ext j : 2
    exact h₁ j
  have e : W.Q.map i₀ = W.Q.map i₁ := by
    rw [← cancel_mono (W.Q.map (fst F ((Functor.const J).obj Δ[1]))), ← Functor.map_comp,
      ← Functor.map_comp, lift_fst, lift_fst]
  rw [← e₀, ← e₁, Functor.map_comp, Functor.map_comp, e]

end HigherCat
