import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.HomotopicFibres
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Homotopy fibres over the points of one component

A path between two points of a Kan complex gives a weak equivalence between the homotopy fibres of a
map over them.  In particular the space of arrows between two points of a simplicial space depends
only on the components of these points.

## Main results

* `HigherCat.exists_isWeakEquivalence_hoPullback`
* `HigherCat.exists_isWeakEquivalence_mapSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

/-- A weak equivalence of Kan complexes has an inverse up to homotopy, a weak equivalence too. -/
theorem IsWeakEquivalence.exists_isWeakEquivalence_symm {X Y : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    ∃ g : Y ⟶ X, IsWeakEquivalence g :=
  let ⟨g, h, h'⟩ := hf.exists_homotopyInverse
  ⟨g, isWeakEquivalence_of_homotopyInverse g f h' h⟩

/-- **The homotopy fibres of a map of Kan complexes over two points of one component** are weakly
equivalent, over the source of the map up to homotopy. -/
theorem exists_isWeakEquivalence_hoPullback {S Z : SSet.{u}} [SSet.KanComplex S]
    [SSet.KanComplex Z] (f : S ⟶ Z) {z z' : Z _⦋0⦌} (h : SSet.π₀.mk z = SSet.π₀.mk z') :
    ∃ e : hoPullback f (SSet.const z : Δ[0] ⟶ Z) ⟶ hoPullback f (SSet.const z' : Δ[0] ⟶ Z),
      IsWeakEquivalence e ∧ HomotopyClass.mk (e ≫ hoPullback.fst _ _) =
        HomotopyClass.mk (hoPullback.fst _ _) := by
  obtain ⟨γ, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge z z').2 (nonempty_edge_of_π₀_mk_eq Z h)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_pathSpace Z
  have hf (i : Fin 2) : (f ≫ pathSpace.const Z) ≫ pathSpace.ev Z i = 𝟙 S ≫ f := by
    rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]
  let m (i : Fin 2) {w : Z _⦋0⦌} (hw : γ ≫ pathSpace.ev Z i = SSet.const w) :
      hoPullback (f ≫ pathSpace.const Z) γ ⟶ hoPullback f (SSet.const w : Δ[0] ⟶ Z) :=
    hoPullback.map (𝟙 S) (𝟙 Δ[0]) (pathSpace.ev Z i) (hf i)
      (hw.trans (Category.id_comp (SSet.const w)).symm)
  have hm (i : Fin 2) {w : Z _⦋0⦌} (hw : γ ≫ pathSpace.ev Z i = SSet.const w) :
      m i hw ≫ hoPullback.fst _ _ = hoPullback.fst _ _ :=
    (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)
  have key (i : Fin 2) {w : Z _⦋0⦌} (hw : γ ≫ pathSpace.ev Z i = SSet.const w) :
      IsWeakEquivalence (m i hw) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z i) _ _
  have := kanComplex_hoPullback f (SSet.const z : Δ[0] ⟶ Z)
  have := kanComplex_hoPullback (f ≫ pathSpace.const Z) γ
  obtain ⟨g, hg, hg'⟩ := (key 0 h₀).exists_homotopyInverse
  refine ⟨g ≫ m 1 h₁, (isWeakEquivalence_of_homotopyInverse _ _ hg' hg).comp (key 1 h₁), ?_⟩
  have e := HomotopyClass.mk_comp_congr_left hg' (hoPullback.fst f (SSet.const z))
  rwa [Category.assoc, hm 0 h₀, Category.id_comp, ← hm 1 h₁, ← Category.assoc] at e

/-- **The space of arrows depends only on the components of their ends**, over the space of all
arrows up to homotopy. -/
theorem exists_isWeakEquivalence_mapSpace {X : SimplicialObject SSet.{u}}
    [SSet.KanComplex (X _⦋0⦌)] [SSet.KanComplex (X _⦋1⦌)] {x x' y y' : (X _⦋0⦌) _⦋0⦌}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    ∃ e : mapSpace X x y ⟶ mapSpace X x' y', IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) := by
  have : SSet.KanComplex (X _⦋0⦌ ⊗ X _⦋0⦌) := kanComplex_tensor _ _
  have key {f : X _⦋1⦌ ⟶ X _⦋0⦌ ⊗ X _⦋0⦌} {p p' : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌}
      (h : p = SSet.const (X := Δ[0]) (Y := X _⦋0⦌ ⊗ X _⦋0⦌) (x, y))
      (h' : p' = SSet.const (X := Δ[0]) (Y := X _⦋0⦌ ⊗ X _⦋0⦌) (x', y')) :
      ∃ e : hoPullback f p ⟶ hoPullback f p', IsWeakEquivalence e ∧
        HomotopyClass.mk (e ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) := by
    subst h h'
    exact exists_isWeakEquivalence_hoPullback _ (π₀_mk_prod_eq hx hy)
  exact key rfl rfl

end HigherCat

end
