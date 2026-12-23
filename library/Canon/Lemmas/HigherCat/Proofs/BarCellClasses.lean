import Canon.Lemmas.HigherCat.Proofs.CellAdjoints
import Canon.StandardForms.AnySize.ConformalNets.Proofs.Criterion

/-!
# Classes of 2-morphisms among the cells of the bar construction

The 2-morphisms of a symmetric monoidal complete n-fold Segal space are 3-morphisms of its bar
construction. An adjunction between 1-morphisms gives adjunction cells there with the classes of its
unit and counit, and adjoint 2-morphisms have adjoint classes.

## Main definitions

* `HigherCat.barCellClass`: the class of a 2-morphism.

## Main results

* `HigherCat.areAdjointClasses_of_rel`
* `HigherCat.exists_cells_barCellClass`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLurie FieldTheoryResults StandardForms.AnySize
open CobordismLurie.DualizablePart (arrClass cellClass cellClass_comp_left cellClass_comp_right
  deloopingCells homCells)
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable
open scoped CategoryTheory.Bicategory

noncomputable section

namespace HigherCat

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 2)}
  (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
  {a b : HomotopyBicategory (n := n + 1) (C.obj (1 : ℕ)) hC.1} {f g : a ⟶ b}

/-- The class of a 2-morphism among the 3-morphisms of the bar construction. -/
def barCellClass (τ : f ⟶ g) :
    SSet.π₀ ((((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌) _⦋0⦌) :=
  raise (cellClass (pinnedι ((C.obj (1 : ℕ)).cells 1) ≫ deloopingCells C one_pos)
    (((HomotopyBicategory.cellsComparison hC.1).hom a b).map τ))

/-- The class of the 2-morphism of a 1-morphism between arrows. -/
theorem barCellClass_cellOf {hY : IsNFoldSegal
      (NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj)}
    (w : (⟨HomotopyBicategory.Hom.arrow f⟩ : HomotopyBicategory (n := n)
        (NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj) hY) ⟶
      ⟨HomotopyBicategory.Hom.arrow g⟩) :
    barCellClass hC (cellOf (n := n) (X := C.obj (1 : ℕ)) (f := f) (g := g) w) = arrClass (n := n)
      (X := NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj)
      (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj)
      (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj one_pos ≫
        deloopingCells C (j := 1 + 1) (by omega)) (HomotopyBicategory.Hom.arrow w) := by
  rw [barCellClass, cellOf, cellClass_cellsComparison_map hC, raise_cellClass_arrFunctor_map]
  rfl

/-- The class of the 2-morphism of a 1-morphism between arrows, as simplices. -/
theorem barCellClass_arrowCell (w : arrowPoint f ⟶ arrowPoint g) :
    barCellClass hC (arrowCell w) = arrClass (n := n)
      (X := simplexSpace (C.obj (1 : ℕ)) ![a.obj, b.obj])
      (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj)
      (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj one_pos ≫
        deloopingCells C (j := 1 + 1) (by omega)) (HomotopyBicategory.Hom.arrow w) :=
  barCellClass_cellOf hC (hY := (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj).1) w

/-- Adjoint 2-morphisms have adjoint classes. -/
theorem areAdjointClasses_of_rel
    (h₃ : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌))
    {α : f ⟶ g} {β : g ⟶ f} (h : (cellAdjoints (hX := hC.1) hC).rel α β) :
    AreAdjointClasses (barCellClass hC α) (barCellClass hC β) := by
  obtain ⟨w, rfl⟩ := exists_arrowCell_eq α
  obtain ⟨v, rfl⟩ := exists_arrowCell_eq β
  obtain ⟨adj⟩ := (cellAdjoints_rel_iff hC).1 h
  obtain ⟨ω, η, ε, hω, h₁, h₂⟩ := exists_arrClass_cells_of_adjunction (n := n)
    (X := simplexSpace (C.obj (1 : ℕ)) ![a.obj, b.obj])
    (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj)
    (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj one_pos ≫
      deloopingCells C (j := 1 + 1) (by omega)) h₃ adj
  exact ⟨ω, η, ε, hω, h₁.trans (barCellClass_arrowCell hC w).symm,
    h₂.trans (barCellClass_arrowCell hC v).symm⟩

variable (h₂ : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1)) _⦋1⦌))

include h₂ in
/-- An isomorphism before keeps the class. -/
theorem barCellClass_comp_left {f' : a ⟶ b} (i : f' ≅ f) (τ : f ⟶ g) :
    barCellClass hC (i.hom ≫ τ) = barCellClass hC τ := by
  rw [barCellClass, Functor.map_comp]
  exact congrArg raise (cellClass_comp_left _ h₂
    (((HomotopyBicategory.cellsComparison hC.1).hom a b).mapIso i) _)

include h₂ in
/-- An isomorphism after keeps the class. -/
theorem barCellClass_comp_right {g' : a ⟶ b} (τ : f ⟶ g) (i : g ≅ g') :
    barCellClass hC (τ ≫ i.hom) = barCellClass hC τ := by
  rw [barCellClass, Functor.map_comp]
  exact congrArg raise (cellClass_comp_right _ h₂ _
    (((HomotopyBicategory.cellsComparison hC.1).hom a b).mapIso i))

include h₂ in
/-- The classes of the units, and of the counits, of two adjunctions of a 1-morphism agree. -/
theorem barCellClass_unit_eq {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (adj' : f ⊣ g') :
    barCellClass hC adj.unit = barCellClass hC adj'.unit ∧
      barCellClass hC adj.counit = barCellClass hC adj'.counit :=
  CobordismGeneral.Values.AdjointRelation.invariant_unit_eq (fun _ _ _ _ => barCellClass hC)
    (fun _ _ _ _ _ => barCellClass_comp_left hC h₂)
    (fun _ _ _ _ _ => barCellClass_comp_right hC h₂) adj adj'

include h₂ in
/-- An adjunction gives an adjunction cell of the bar construction, whose unit and counit have the
classes of its unit and counit. -/
theorem exists_cells_barCellClass {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    ∃ (ω : levelPoint ((deloopingSpace C).cells (1 + 1)) 4)
      (u v : HoArrow (((deloopingSpace C).cells (1 + 1)) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace C).cells (1 + 1)) ω u v ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace C).cells (1 + 1)) ω 1 2) =
        arrClass hC (deloopingCells C one_pos) (HomotopyBicategory.Hom.arrow f) ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace C).cells (1 + 1)) ω 2 3) =
        arrClass hC (deloopingCells C one_pos) (HomotopyBicategory.Hom.arrow g) ∧
      raise u.edgeClass = barCellClass hC adj.unit ∧
      raise v.edgeClass = barCellClass hC adj.counit := by
  have : IsIso (Bicategory.leftZigzag adj.unit adj.counit) := adj.left_triangle ▸ inferInstance
  have : IsIso (Bicategory.rightZigzag adj.unit adj.counit) := adj.right_triangle ▸ inferInstance
  obtain ⟨ω, u, v, hω, hf, hg, hu, hv⟩ :=
    exists_arrClass_cells_of_zigzag hC (deloopingCells C one_pos) h₂ adj.unit adj.counit
  exact ⟨ω, u, v, hω, hf, hg, congrArg raise hu, congrArg raise hv⟩

end HigherCat
