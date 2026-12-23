/-
The edges between two marks and the official mapping spaces.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.Links3.SegalSpace.MappingSpace

/-!
# Edges between marks

The proofs on duals read 1-morphisms in a bisimplicial space whose objects carry marks:
`CobordismLow.DimensionTwo.DualPart.MarkedArr h a b` consists of the edges from an object with the
mark `a` to an object with the mark `b`. These are the points of the official mapping spaces
`Published3.SegalSpace.mappingSpace` of all pairs of objects with these marks.

## Main definitions and statements

* `Published2.Links.HigherCat.markedArrEquiv`: the bijection.
* `Published2.Links.HigherCat.homEquivalence`: for the 1- and 2-morphisms of an n-fold Segal space,
  marked by its objects, the category of these edges is equivalent to the category of morphisms in
  the official homotopy 2-category.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.HigherCat

open Published3

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

variable (W) in
/-- A bisimplicial space as a 2-uple simplicial space. -/
abbrev twofold : NUpleSimplicialSpace.{u} 2 :=
  NUpleSimplicialSpace.ofBisimplicial 0 1 W

/-- The operators of the second direction fix the points of level `(0, 0)`. -/
private theorem map_levelMap {m : ℕ} (θ : ⦋0⦌ ⟶ ⦋m⦌) (φ : ⦋0⦌ ⟶ ⦋0⦌) (f : levelPoint W m) :
    ((W _⦋0⦌).map φ.op).app (op ⦋0⦌) (levelMap θ f) = levelMap θ f := by
  rw [Subsingleton.elim φ (𝟙 _), op_id, (W _⦋0⦌).map_id]
  rfl

/-- The `i`-th vertex of an edge is the image of an object exactly if it is the object. -/
private theorem eq_objectImage_iff (z : levelPoint W 0) (i : Fin 2) (f : levelPoint W 1) :
    (((twofold W).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op (zeroIndex 1))).app
        (op ⦋0⦌) f = SegalSpace.objectImage (twofold W) z (op (zeroIndex 1)) ↔
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) f = z := by
  have h₁ := map_levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _) f
  have h₂ : SegalSpace.objectImage (twofold W) z (op (zeroIndex 1)) = z :=
    (map_levelMap _ _ z).trans (levelMap_const_self z)
  exact ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩

/-- An edge belongs to the official mapping space of `x` and `y` exactly if these are its ends. -/
theorem mem_level_twofold (x y : levelPoint W 0) (f : levelPoint W 1) :
    (f : ((twofold W).curry _⦋1⦌).obj (op (zeroIndex 1)) _⦋0⦌) ∈
      (SegalSpace.chainSpace.level (twofold W) ![x, y] (op (zeroIndex 1))).obj (op ⦋0⦌) ↔
      startOf f = x ∧ endOf f = y := by
  refine (SegalSpace.mem_level_zero_iff _ _ _).trans (Fin.forall_fin_two.trans (and_congr ?_ ?_))
  · rw [startOf, SimplexCategory.δ_one_eq_const]
    exact eq_objectImage_iff x 0 f
  · rw [endOf, SimplexCategory.δ_zero_eq_const]
    exact eq_objectImage_iff y 1 f

section Marks

variable {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- **The edges from the mark `a` to the mark `b` are the points of the official mapping spaces of
the pairs of objects with the marks `a` and `b`.** -/
noncomputable def markedArrEquiv (a b : MarkedBicat h) :
    MarkedArr h a b ≃ Σ (x : {x // markOf σ x = a.mark}) (y : {y // markOf σ y = b.mark}),
      (SegalSpace.mappingSpace (twofold W) x.1 y.1).Obj where
  toFun f := ⟨⟨startOf f.edge, f.start_eq⟩, ⟨endOf f.edge, f.end_eq⟩,
    ⟨f.edge, (mem_level_twofold _ _ _).2 ⟨rfl, rfl⟩⟩⟩
  invFun t := {
    edge := t.2.2.1
    start_eq := (congrArg (markOf σ) ((mem_level_twofold _ _ _).1 t.2.2.2).1).trans t.1.2
    end_eq := (congrArg (markOf σ) ((mem_level_twofold _ _ _).1 t.2.2.2).2).trans t.2.1.2 }
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, f, hf⟩
    obtain ⟨rfl, rfl⟩ := (mem_level_twofold _ _ _).1 hf
    rfl

end Marks

open CobordismLurie CobordismLurie.HomotopyBicategory in
/-- For the 1- and 2-morphisms of an n-fold Segal space `X`, marked by the objects of `X`, the
category of the edges between two marks is equivalent to the category of morphisms between the two
objects in the official homotopy 2-category of `X`. -/
noncomputable def homEquivalence {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) (a b : HomotopyBicategory X hX) :
    (a ⟶ b) ≌ MarkedArr (isMarked_pinnedCells hX) ⟨cellMark X a.obj⟩ ⟨cellMark X b.obj⟩ :=
  have := isEquivalence_hom_cellsComparison hX a b
  ((cellsComparison hX).hom a b).asEquivalence

end Published2.Links.HigherCat
