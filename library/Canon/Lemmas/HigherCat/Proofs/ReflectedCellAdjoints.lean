/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.Proofs.AdjunctionCells
import Canon.Lemmas.HigherCat.Proofs.BarCellClasses

/-!
# Right adjoints of 2-morphisms from those of their classes

The cells of a symmetric monoidal n-fold Segal space are those of its bar construction, one degree
up, and a cell of a space of arrows has an adjoint when the cell under it has one.  So a 2-morphism
has a right adjoint when its class among the 3-morphisms of the bar construction has one.

## Main results

* `HigherCat.isSide_of_homCells`: adjoints in spaces of arrows.
* `HigherCat.exists_rel_of_areAdjointClasses`: adjoints of 2-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLurie Published3.Links.FibreAdjoints
open CobordismLurie.DualizablePart (arrClass curryLevel deloopingCells homCells)
open StandardForms.AnySize (AreAdjointClasses)

namespace HigherCat

/-- A map of bisimplicial spaces is an isomorphism when it is one on every level. -/
theorem isIso_of_isIso_app_app {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    (h : ∀ a b, IsIso ((φ.app a).app b)) : IsIso φ :=
  have := fun a => NatIso.isIso_of_isIso_app (φ.app a)
  NatIso.isIso_of_isIso_app φ

/-- The cells of the value at `⟨1⟩` are those one degree up of the bar construction. -/
theorem isIso_deloopingCells {N j : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) (hj : 0 < j) :
    IsIso (deloopingCells C hj) :=
  isIso_of_isIso_app_app _ fun a b => inferInstanceAs (IsIso (𝟙 _ ≫
    (deloopingSpace C).map ((cellIndexSuccIso j N hj).inv.app (a.unop, b.unop)).op))

/-- A cell of a space of arrows is a side of an adjunction when the cell under it is one. -/
theorem isSide_of_homCells {N k : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}
    (hX : IsCompleteNFoldSegal X) {a b : X.Obj} (h₀ : 0 < k) (hk : k < N) {i j : Fin 5}
    (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3) {g : levelPoint ((X.homSpace a b).cells k) 1}
    (h : IsSide (X.cells (k + 1)) i j (mapPoint (homCells X a b h₀) g)) :
    IsSide ((X.homSpace a b).cells k) i j g := by
  let t : NUpleSimplicialSpace.cells k (X.curry _⦋1⦌) ⟶ X.cells (k + 1) :=
    cellsMap k (curryLevel X) ≫ Functor.curry.map
      (Functor.whiskerLeft _ (Functor.whiskerRight (NatTrans.op (cellIndexSuccIso k N h₀).inv) X))
  have : IsIso t := isIso_of_isIso_app_app t fun a b => IsIso.comp_isIso'
    (Functor.map_isIso X
      ((consIso N).hom.app (⦋1⦌, (cellIndexFunctor k N).obj (a.unop, b.unop))).op)
    (Functor.map_isIso X ((cellIndexSuccIso k N h₀).inv.app (a.unop, b.unop)).op)
  exact isSide_homSpace_of_fst hX.1.1 h₀ hk (hX.2.2 _) hij (isSide_of_iso (asIso t) h)

/-- The class of an arrow is that of the 1-morphism under it. -/
theorem arrClass_eq_edge {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {W : SimplicialObject (SimplicialObject SSet.{u})}
    (Φ : X.cells 1 ⟶ W) {a b : HomotopyBicategory X hX.1} (f : a ⟶ b) :
    arrClass hX Φ (HomotopyBicategory.Hom.arrow f) =
      SSet.π₀.mk (mapPoint Φ (HomotopyBicategory.edge f)) :=
  (FieldTheoryResults.arrClass_eq_cellsComparison hX Φ f).trans (congrArg (fun x => SSet.π₀.mk (mapPoint Φ x))
    (HomotopyBicategory.mapPoint_pinnedι_cellsComparison hX.1 f))

/-- A 2-morphism whose class among the 3-morphisms of the bar construction has a right adjoint has
one. -/
theorem exists_rel_of_areAdjointClasses {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 2)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    {a b : HomotopyBicategory (n := n + 1) (C.obj (1 : ℕ)) hC.1} {f g : a ⟶ b} (τ : f ⟶ g)
    {d : SSet.π₀ ((((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌) _⦋0⦌)}
    (h : AreAdjointClasses (barCellClass hC τ) d) :
    ∃ σ, (cellAdjoints (hX := hC.1) hC).rel τ σ := by
  obtain ⟨w, rfl⟩ := exists_arrowCell_eq τ
  obtain ⟨ω, η, ε, hω, e, -⟩ := h
  have hH : IsCompleteNFoldSegal (simplexSpace (C.obj (1 : ℕ)) ![a.obj, b.obj]) :=
    isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj
  have hj : 0 < 1 + 1 := by omega
  have := isIso_deloopingCells C hj
  -- the 2-morphism of `C⟨1⟩` under `w` is a left adjoint
  have hw : IsSide ((C.obj (1 : ℕ)).cells (1 + 1)) 1 2
      (mapPoint (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj one_pos)
        (HomotopyBicategory.edge w)) :=
    isSide_of_iso (asIso (deloopingCells C hj))
      ⟨ω, (unitCounitCell_iff_exists_unitCounitCellOf ω).2 ⟨η, ε, hω⟩,
        e.trans ((barCellClass_arrowCell hC w).trans (arrClass_eq_edge hH _ w))⟩
  -- so `w` is one among the arrows
  have hw' : IsSide ((simplexSpace (C.obj (1 : ℕ)) ![a.obj, b.obj]).cells 1) 1 2
      (HomotopyBicategory.edge w) :=
    isSide_of_homCells (N := n + 1 + 1) (a := a.obj) (b := b.obj) hC one_pos (by omega)
      (.inl ⟨rfl, rfl⟩) hw
  have hr := (exists_isAdjointPair_iff_isAdjunctionCell hH (k := 1) (by omega)
    (HomotopyBicategory.edge w)).2.2 hw'
  obtain ⟨v, hv⟩ := (HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair hH.1 hH w).2 hr
  exact ⟨arrowCell v, (cellAdjoints_rel_iff hC).2 hv⟩

end HigherCat
