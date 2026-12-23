import Canon.Lemmas.FurtherTheory.GappedBoundary.ChainWitness
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.InducedIsos

/-!
# Faces of chains and grids of endomorphisms

Chains of two endomorphisms of an object are composition witnesses, and their three faces are the
second endomorphism, the composite and the first one. In the same way the three faces of a grid of
two cells, in each of its two directions, are the two cells and their composite.

* `HigherFusion.exists_iso_compSpace`: the faces of chains of two endomorphisms.
* `HigherFusion.nonempty_tensor_iso_gridMap`: the faces of grids of two cells.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ)

noncomputable section

namespace HigherFusion

/-- **The faces of a chain of two endomorphisms.** The chains of two endomorphisms of `y` are the
composition witnesses of arrows from `y` to `y`, and the maps given by the three faces take such a
chain to the second endomorphism, to the composite and to the first one. -/
theorem exists_iso_compSpace {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj) :
    ∃ e : endChainSpace Y y ⦋2⦌ ≅ Y.compSpace y y y,
      endChainsMap y (δ (0 : Fin 3)) ≫ endChainsOneToHom y = e.hom ≫ Y.compSecond y y y ∧
        endChainsMap y (δ (1 : Fin 3)) ≫ endChainsOneToHom y = e.hom ≫ Y.compComposite y y y ∧
          endChainsMap y (δ (2 : Fin 3)) ≫ endChainsOneToHom y = e.hom ≫ Y.compFirst y y y := by
  have h : IsIso (FurtherTheory.chainTwoToComp Y y) := by
    refine ⟨hoPullbackFunctor.map (𝟙 _) (𝟙 _)
      (Pi.lift ![CartesianMonoidalCategory.fst _ _,
        CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _,
        CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _]) ?_ ?_, ?_, ?_⟩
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
      ext : 1 <;> [skip; ext : 1] <;> simp
  obtain ⟨h₁, h₂, h₃⟩ := FurtherTheory.chainTwoToComp_sides Y y
  exact ⟨asIso (FurtherTheory.chainTwoToComp Y y), h₂.symm, h₃.symm, h₁.symm⟩

/-- **The faces of a grid of two cells.** In a braided category of endomorphisms of the identity of
`x` two neighbouring cells and their composite correspond to two objects and their tensor product;
the maps of grids given by the outer faces take the grid to the two cells, the second one first, and
the map given by the inner face takes it to the composite. This holds along `x` and along the
identity of `x`. -/
theorem nonempty_tensor_iso_gridMap {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
    {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    (c : LoopComparisons X x B) :
    (∀ (T : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) (face : Fin 3 → B),
      (∀ i, face i = (cellFunctor X x c.realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj
        ((hoCat.map (gridMap X x (δ i) (𝟙 ⦋1⦌))).obj T)) → Nonempty (face 0 ⊗ face 2 ≅ face 1)) ∧
    ∀ (T : hoCat (gridSpace X x ⦋1⦌ ⦋2⦌)) (face : Fin 3 → B),
      (∀ i, face i = (cellFunctor X x c.realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj
        ((hoCat.map (gridMap X x (𝟙 ⦋1⦌) (δ i))).obj T)) → Nonempty (face 0 ⊗ face 2 ≅ face 1) := by
  refine ⟨fun T face h => ?_, fun T face h => ?_⟩
  · let e (i : Fin 3) := cellCompIso X x c.realize (δ i) (𝟙 ⦋1⦌) (Category.id_comp _)
      (Category.id_comp _) T
    rw [h, h, h]
    exact ⟨((e 0).symm ⊗ᵢ (e 2).symm) ≪≫ c.alongIso.app T ≪≫ e 1⟩
  · let e (i : Fin 3) := cellCompIso X x c.realize (𝟙 ⦋1⦌) (δ i) (Category.id_comp _)
      (Category.id_comp _) T
    rw [h, h, h]
    exact ⟨((e 0).symm ⊗ᵢ (e 2).symm) ≪≫
      c.tensorIso.app ((hoCat.map (gridColumn X x (𝟙 ⦋1⦌))).obj T) ≪≫ e 1⟩

end HigherFusion

end
