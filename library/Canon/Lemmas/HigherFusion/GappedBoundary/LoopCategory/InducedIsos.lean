/-
Isomorphisms of spaces of chains and grids of endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory

/-!
# Isomorphisms of spaces of chains and grids

Chains of length one are the arrows from the object to itself, isomorphisms induce isomorphisms of
spaces of chains, and so a single column of grids is the space of chains of endomorphisms of the
identity.

* `HigherFusion.isIso_endChainsOneToHom`, `HigherFusion.isIso_endChainsPush`,
  `HigherFusion.isIso_gridColumn_id`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ}

/-- The map of levelwise homotopy fibres induced by identities is the identity. -/
theorem map_id_hoPullbackFunctor {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}} (f : F ⟶ H)
    (g : G ⟶ H) :
    hoPullbackFunctor.map (𝟙 F) (𝟙 G) (𝟙 H) ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.comp_id g).trans (Category.id_comp g).symm) = 𝟙 (hoPullbackFunctor f g) := by
  ext j : 2
  exact hoPullback.map_id _ _

/-- The map induced on chains by the identity is the identity. -/
theorem endChainsPush_id {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)
    (h : objMap (𝟙 Y) y = y) (a : SimplexCategory) :
    endChainsPush (𝟙 Y) h a = 𝟙 (endChainSpace Y y a) := by
  refine Eq.trans ?_ (map_id_hoPullbackFunctor (chainVertices Y a) _)
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl (Pi.hom_ext _ _ fun i => ?_)
  · rw [curryMap_id]; rfl
  · simp [curryMap_id]

/-- Chains of length one are the arrows from the object to itself. -/
theorem isIso_endChainsOneToHom {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj) :
    IsIso (endChainsOneToHom y) := by
  refine ⟨hoPullbackFunctor.map (𝟙 _) (𝟙 _)
    (Pi.lift ![CartesianMonoidalCategory.fst _ _, CartesianMonoidalCategory.snd _ _]) ?_ ?_, ?_, ?_⟩
  · refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [chainVertices]
  · refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp
  · refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (map_id_hoPullbackFunctor _ _))
    refine hoPullbackFunctor.map_congr _ _ (Category.comp_id _) (Category.comp_id _) ?_
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp
  · refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (map_id_hoPullbackFunctor _ _))
    refine hoPullbackFunctor.map_congr _ _ (Category.comp_id _) (Category.comp_id _) ?_
    ext : 1 <;> simp

/-- An isomorphism of multiple simplicial spaces induces isomorphisms of spaces of chains. -/
theorem isIso_endChainsPush {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (g : Y ⟶ Y') [IsIso g]
    {y : Y.Obj} {y' : Y'.Obj} (h : objMap g y = y') (a : SimplexCategory) :
    IsIso (endChainsPush g h a) := by
  have key : ∀ {Z : NUpleSimplicialSpace.{u} (n + 1)} (z : Z.Obj) (f : Z ⟶ Z) (hf : f = 𝟙 Z)
      (hz : objMap f z = z), endChainsPush f hz a = 𝟙 (endChainSpace Z z a) := by
    intro Z z f hf hz
    subst hf
    exact endChainsPush_id z hz a
  have h' : objMap (inv g) y' = y := by
    subst h
    change objMap (g ≫ inv g) y = y
    rw [IsIso.hom_inv_id]
    rfl
  refine ⟨endChainsPush (inv g) h' a, ?_, ?_⟩
  · exact (endChainsPush_comp g (inv g) h h' a).trans (key _ _ (IsIso.hom_inv_id g) _)
  · exact (endChainsPush_comp (inv g) g h' h a).trans (key _ _ (IsIso.inv_hom_id g) _)

/-- A single column of grids is the space of chains of endomorphisms of the identity. -/
theorem isIso_gridColumn_id (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)
    (b : SimplexCategory) : IsIso (gridColumn X x (𝟙 ⦋1⦌) : gridSpace X x ⦋1⦌ b ⟶ _) := by
  have h : IsIso (chainEdge x (𝟙 ⦋1⦌)) := by
    have e : endChainsMap x (𝟙 ⦋1⦌) = 𝟙 (endChainSpace X x ⦋1⦌) := (endChains X x).map_id (op ⦋1⦌)
    rw [chainEdge, e, Category.id_comp]
    exact isIso_endChainsOneToHom x
  exact isIso_endChainsPush _ _ _

end HigherFusion

end
