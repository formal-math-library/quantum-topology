/-
Adjoint pairs of classes of arrows and adjunctions in the official homotopy 2-category.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer
import Canon.Lemmas.Links2.Proofs.HigherCat.HomotopyBicategory

/-!
# Adjoint pairs of classes of arrows

The proofs on duals of braided fusion categories call two classes of arrows of a complete n-fold
Segal space in opposite directions an adjoint pair
(`BraidedDualizability.Reading.IsAdjointPair`) when the 1-morphisms of two of their representatives
are adjoint in the homotopy bicategory of the cells. These are exactly the classes of two adjoint
1-morphisms of the official homotopy 2-category `CobordismLurie.HomotopyBicategory`
(`isAdjointPair_iff`), since an arrow gives the same 1-morphism in both readings
(`levelComparison_map_eq_markedHom`).
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge BraidedDualizability
open CobordismLurie CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The two maps of a space of arrows into the pinned edges are equal. -/
theorem pinHom_eq_simplexToPinned (x y : X.Obj) :
    Reading.pinHom X x y = simplexToPinned X ![x, y] := by
  refine NatTrans.ext (funext fun b => ?_)
  have h := hoPullback.map_comp _ _ _
    (congrArg (fun t => t.app b) (leg_comp_markTuple X (l := vertexTuple X 1)
      (proj := tuplePr _) fun i => tupleLift_pr _ i))
    (congrArg (fun t => t.app b) ((point_comp_markTuple X (x := ![x, y])
      fun i => tupleLift_pr _ i).trans (Category.id_comp _).symm))
    (f'' := ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b)
    (g'' := ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b)
    (𝟙 _) ((marksPoint (X.cells 1) (cellMark X ∘ ![x, y])).app b) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  refine Eq.trans ?_ h.symm
  have hc : ∀ a, (Reading.cellsLevel X a).app b = ((cellsRowsIso X).inv.app a).app b := fun a => by
    refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i => ?_))
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl
  refine hoPullback.map_congr (congrArg (fun t => t.app b) (Reading.ends_comp_endsBack X))
    (congrArg (fun t => t.app b) (Reading.objPoints_comp_endsBack X x y)) ?_ ?_ ?_
  · exact (hc _).trans (Category.comp_id _).symm
  · refine Eq.trans ?_ (Category.id_comp _).symm
    have e : ![levelObject x, levelObject y] = cellMark X ∘ ![x, y] := by
      funext v
      fin_cases v <;> rfl
    exact congrArg (fun m => (marksPoint (X.cells 1) m).app b) e
  · refine Eq.trans (vertexPower.hom_ext fun (v : Fin 2) => ?_) (Category.comp_id _).symm
    refine (vertexPower.lift_π (a := op ⦋1⦌) _ v).trans
      (Eq.trans ?_ (vertexPower.lift_π (a := op ⦋1⦌) _ v).symm)
    fin_cases v
    · exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (hc _)
    · refine (congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) (hc _)).trans ?_
      refine congrArg (· ≫ ((cellsRowsIso X).inv.app (op ⦋0⦌)).app b) ?_
      exact congrArg (fun t => ((firstRowFunctor n).map t).app b) (Category.comp_id
        (CartesianMonoidalCategory.snd (X.curry.obj (op ⦋0⦌)) (X.curry.obj (op ⦋0⦌)))).symm

/-- A 1-morphism of the official homotopy 2-category goes to the 1-morphism of its arrow. -/
theorem levelComparison_map_eq_markedHom (hX : IsCompleteNFoldSegal X)
    {a b : HomotopyBicategory X hX.1} (f : a ⟶ b) :
    (levelComparison hX.1).map f =
      (Reading.markedHom hX a.obj b.obj).obj (hoCat.mk (HomotopyBicategory.Hom.arrow f)) := by
  have ext : ∀ {p q : levelHomotopyBicat hX.1.1} {f g : p ⟶ q},
      MarkedArr.edge f = MarkedArr.edge g → f = g := by
    rintro p q ⟨e, _, _⟩ ⟨_, _, _⟩ rfl
    rfl
  exact ext (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)
    ((X.homSpace a.obj b.obj).objZero (HomotopyBicategory.Hom.arrow f)))
    (pinHom_eq_simplexToPinned a.obj b.obj).symm)

/-- **Two classes of arrows of a complete n-fold Segal space, `n ≥ 2`, in opposite directions are
an adjoint pair in the sense of the proofs if and only if they are the classes of two 1-morphisms
of the official homotopy 2-category that are adjoint there.** -/
theorem isAdjointPair_iff (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (φ : hoCat.mk x ⟶ hoCat.mk y) (ψ : hoCat.mk y ⟶ hoCat.mk x) :
    Reading.IsAdjointPair hX φ ψ ↔
      ∃ (f : (⟨x⟩ : HomotopyBicategory X hX.1) ⟶ ⟨y⟩)
        (g : (⟨y⟩ : HomotopyBicategory X hX.1) ⟶ ⟨x⟩),
        hoCat.homMk (HomotopyBicategory.Hom.arrow f) = φ ∧
          hoCat.homMk (HomotopyBicategory.Hom.arrow g) = ψ ∧
            Nonempty (Bicategory.Adjunction f g) := by
  have key : ∀ (f : (⟨x⟩ : HomotopyBicategory X hX.1) ⟶ ⟨y⟩)
      (g : (⟨y⟩ : HomotopyBicategory X hX.1) ⟶ ⟨x⟩),
      Nonempty (Bicategory.Adjunction
        ((Reading.markedHom hX x y).obj (hoCat.mk (HomotopyBicategory.Hom.arrow f)))
        ((Reading.markedHom hX y x).obj (hoCat.mk (HomotopyBicategory.Hom.arrow g)))) ↔
      Nonempty (Bicategory.Adjunction f g) := fun f g =>
    (iff_of_eq (congrArg₂ (fun f g => Nonempty (Bicategory.Adjunction f g))
      (levelComparison_map_eq_markedHom hX f) (levelComparison_map_eq_markedHom hX g))).symm.trans
      (HomotopyBicategory.nonempty_adjunction_map_iff (levelComparison hX.1))
  exact ⟨fun ⟨a, b, ha, hb, h⟩ =>
      ⟨HomotopyBicategory.homMk a, HomotopyBicategory.homMk b, ha, hb, (key _ _).1 h⟩,
    fun ⟨f, g, hf, hg, h⟩ => ⟨_, _, hf, hg, (key f g).2 h⟩⟩

end Published2.Links.HigherCat
