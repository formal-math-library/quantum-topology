/-
Squares carrying units and adjunctions of the official homotopy 2-category.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Squares carrying units

The proofs on bordisms of dimension two say when a square of a bisimplicial space carries the unit
of an adjunction.  The adjunctions meant there are those of the pinned space.  For the space of 1-
and 2-morphisms of an n-fold Segal space they can be taken in the official homotopy 2-category
`CobordismLurie.HomotopyBicategory`.

## Main definitions

* `Published2.Links.HigherCat.CarriesCell`: a square carries a 2-morphism, from an identity to a
  composite, of the official homotopy 2-category.

## Main results

* `Published2.Links.HigherCat.isUnitSquare_iff`: the squares carrying units are those that carry the
  unit of an official adjunction.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open CobordismLurie.HomotopyBicategory CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace Published2.Links.HigherCat

section Transfer

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : Pseudofunctor B C) [∀ a b : B, (F.mapFunctor a b).Full]
  [∀ a b : B, (F.mapFunctor a b).Faithful] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Every adjunction between the images of two 1-morphisms under a locally fully faithful
pseudofunctor has the same unit as the image of an adjunction between the two. -/
theorem exists_mapAdjunction_unit (adj : F.map f ⊣ F.map g) :
    ∃ adj' : f ⊣ g, (F.mapAdjunction adj').unit = adj.unit := by
  obtain ⟨adj₀⟩ := nonempty_adjunction_of_map F ⟨adj⟩
  let i : F.map g ≅ F.map g :=
    Bicategory.conjugateIsoEquiv (F.mapAdjunction adj₀) adj (Iso.refl _)
  refine ⟨adj₀.ofIsoRight ((F.mapFunctor b a).preimageIso i), ?_⟩
  have h := (F.mapAdjunction adj₀).unit_conjugateEquiv adj (𝟙 _)
  have hi : F.map₂ ((F.mapFunctor b a).preimageIso i).hom = i.hom :=
    (F.mapFunctor b a).map_preimage i.hom
  rw [Bicategory.id_whiskerRight, Category.comp_id] at h
  rw [← h]
  simp only [Pseudofunctor.mapAdjunction_unit, Bicategory.Adjunction.ofIsoRight, F.map₂_comp,
    F.map₂_whisker_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hi]
  rfl

end Transfer

section Squares

/-- An invertible cell to an edge, followed by an isomorphism of edges, is invertible. -/
private theorem isIso_cell_comp {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h} {f g : MarkedArr h a b}
    {e : levelPoint W 1} {φ : h.isPinned.Cell e f.edge} (hφ : IsIso φ) (i : f ≅ g) :
    IsIso (φ ≫ (i.hom : f.point ⟶ g.point)) :=
  have : IsIso (C := HoPoint (h.isPinned.segal 1)) (X := f.point) (Y := g.point) i.hom :=
    ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  IsIso.comp_isIso' hφ this

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- The square `U` onto the long edge of the triangle `z` carries the 2-morphism `η` of the official
homotopy 2-category, which goes from an identity to the composite of `f` and `g`: up to invertible
2-morphisms the short edges of `z` are `f` and `g`, the other edge of `U` is the identity, and the
2-morphism of `U` is `η`. -/
def CarriesCell {a b : HomotopyBicategory X hX} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (U : (((X.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌) (z : levelPoint (X.cells 1) 2) : Prop :=
  ∃ (L : levelPoint (pinned (X.cells 1)) 2) (P : levelPoint (pinned (X.cells 1)) 1)
    (k : ((pinned (X.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : (isMarked_pinnedCells hX).isPinned.Cell (edgeOf (pinned (X.cells 1)) P 0 1)
      (edgeOf (pinned (X.cells 1)) L 0 2))
    (i₀₁ : (isMarked_pinnedCells hX).isPinned.Cell (edgeOf (pinned (X.cells 1)) L 0 1)
      ((cellsComparison hX).edge f).edge)
    (i₁₂ : (isMarked_pinnedCells hX).isPinned.Cell (edgeOf (pinned (X.cells 1)) L 1 2)
      ((cellsComparison hX).edge g).edge)
    (φ : (isMarked_pinnedCells hX).isPinned.Cell (edgeOf (pinned (X.cells 1)) P 0 1)
      ((cellsComparison hX).edge (𝟙 a)).edge),
    mapPoint (pinnedι (X.cells 1)) L = z ∧
      (((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
      HoPoint.arrow w = HoArrow.ofEdge k ∧ IsIso i₀₁ ∧ IsIso i₁₂ ∧ IsIso φ ∧
      w ≫ bracket (i := 0) (j := 1) (k := 2) (f := (cellsComparison hX).edge f)
          (g := (cellsComparison hX).edge g) (by decide) (by decide) i₀₁ i₁₂ =
        φ ≫ ((cellsComparison hX).hom a a).map η ≫ ((cellsComparison hX).comp f g).hom

/-- **Squares carrying units.**  In the space of 1- and 2-morphisms of an n-fold Segal space with
`n ≥ 2`, a square carries a unit in the sense of the proofs exactly when it carries the unit of an
adjunction in the official homotopy 2-category. -/
theorem isUnitSquare_iff (U : (((X.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌) (z : levelPoint (X.cells 1) 2) :
    IsUnitSquare (isSegalSpace_cellsOne_row hX) (isSegalSpace_cellsOne_column hX) U z ↔
      ∃ (a b : HomotopyBicategory X hX) (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g),
        CarriesCell hX adj.unit U z := by
  let M := cellsComparison hX
  let F := M.pseudofunctor
  have := isEquivalence_hom_cellsComparison hX
  have (a b : HomotopyBicategory X hX) : (F.mapFunctor a b).IsEquivalence :=
    isEquivalence_hom_cellsComparison hX a b
  constructor
  · rintro ⟨L, P, k, w, a', b', f', g', i₀₁, i₁₂, φ, adj', hL, hk, hw, h₀₁, h₁₂, hφ, e⟩
    obtain ⟨a, rfl⟩ := surjective_obj_cellsComparison hX a'
    obtain ⟨b, rfl⟩ := surjective_obj_cellsComparison hX b'
    let α : F.map ((F.mapFunctor a b).objPreimage f') ≅ f' :=
      (F.mapFunctor a b).objObjPreimageIso f'
    let β : F.map ((F.mapFunctor b a).objPreimage g') ≅ g' :=
      (F.mapFunctor b a).objObjPreimageIso g'
    obtain ⟨adj, hadj⟩ :=
      exists_mapAdjunction_unit F ((adj'.ofIsoLeft α.symm).ofIsoRight β.symm)
    refine ⟨a, b, _, _, adj, L, P, k, w, i₀₁ ≫ α.inv, i₁₂ ≫ β.inv, φ ≫ (M.unit a).inv, hL, hk,
      hw, isIso_cell_comp h₀₁ α.symm, isIso_cell_comp h₁₂ β.symm,
      isIso_cell_comp hφ (M.unit a).symm, ?_⟩
    have h₁ : (adj'.ofIsoLeft α.symm).unit ≫ M.edge _ ◁ β.inv = adj'.unit ≫ horCell α.inv β.inv :=
      (Category.assoc _ _ _).trans (congrArg (adj'.unit ≫ ·) ((horCell_comp _ _ _ _).trans
        (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))))
    refine (congrArg (w ≫ ·) (bracket_horCell i₀₁ i₁₂ α.inv β.inv)).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ horCell α.inv β.inv) e).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (φ ≫ ·) (h₁.symm.trans hadj.symm)
  · rintro ⟨a, b, f, g, adj, L, P, k, w, i₀₁, i₁₂, φ, hL, hk, hw, h₀₁, h₁₂, hφ, e⟩
    refine ⟨L, P, k, w, M.obj a, M.obj b, M.edge f, M.edge g, i₀₁, i₁₂, φ ≫ (M.unit a).hom,
      F.mapAdjunction adj, hL, hk, hw, h₀₁, h₁₂, isIso_cell_comp hφ (M.unit a), ?_⟩
    refine e.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (φ ≫ ·) ?_
    exact ((Iso.hom_inv_id_assoc (M.unit a) _)).symm

end Squares

end Published2.Links.HigherCat
