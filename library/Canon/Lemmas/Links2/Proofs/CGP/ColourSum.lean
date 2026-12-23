import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links2.Proofs.CGP.WeightDiagram
import Canon.Published2.ColourExpansion

/-!
# Ribbon graphs coloured by formal combinations of weight modules

Some colours of a ribbon graph may be formal linear combinations of weight modules; the value of the
graph is then linear in each of them.  The proofs take such values of sliced diagrams,
`Canon.UnrolledWeightModule.colourSum`, and the official ones are values of ribbon graphs,
`Published2.ColourExpansion.evalSum`.

## Main results

* `Published2.Links.WeightDiagram.colourSum_comp_lineIso`: if the sliced diagrams draw the ribbon
  graphs, for every choice of the open colours, then both values are the same.
* `Published2.Links.WeightDiagram.exists_ribbonDiagram`,
  `Published2.Links.WeightDiagram.exists_weightDiagram`: all sliced diagrams draw ribbon graphs, and
  all ribbon graphs are drawn by sliced diagrams.
-/

open CategoryTheory MonoidalCategory
open RibbonDiagramB (GraphCat)
open RibbonDiagramB.OtherBridge (line lineIso sliced evaluation_map_sliced)
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

noncomputable section

namespace Published2.Links.WeightDiagram

variable {r : ℕ} [r.AtLeastTwo]

/-- **Values at formal combinations of colours.**  Let `T` be a family of sliced diagrams with `n`
open colours, which for every choice of these colours draws the official ribbon graph `D`.  Then the
two expansions at formal combinations `Ω` of weight modules are the same, up to the brackets in the
tensor products of the modules at the two ends. -/
theorem colourSum_comp_lineIso {n : ℕ}
    {X Y : FreeMonoidalCategory (UnrolledWeightModule r × Bool)}
    {D : (Fin n → UnrolledWeightModule r) → RibbonDiagramB (UnrolledWeightModule r) X Y}
    {T : (Fin n → UnrolledWeightModule r) →
      UnrolledWeightModule.WeightDiagram (line X).ends (line Y).ends}
    (h : ∀ V, graphEquiv X Y (GraphCat.homMk (D V)) = Quotient.mk _ (T V))
    (Ω : Fin n → UnrolledWeightModule r →₀ ℂ) :
    UnrolledWeightModule.colourSum Ω T ≫ (lineIso Y).hom =
      (lineIso X).hom ≫ ColourExpansion.evalSum (TensorCat.otherTwist _) D Ω := by
  refine (Preadditive.sum_comp _ _ (lineIso Y).hom).trans
    ((Finset.sum_congr rfl fun V _ => ?_).trans (Preadditive.comp_sum _ (lineIso X).hom _).symm)
  have e := evaluation_map_sliced (TensorCat.otherTwist (UnrolledWeightModule r)) (fun _ => rfl)
    (D V)
  rw [show sliced (D V) = _ from h V] at e
  exact (Linear.smul_comp ..).trans ((congrArg _ e).trans (Linear.comp_smul ..).symm)

variable (X Y : FreeMonoidalCategory (UnrolledWeightModule r × Bool))

/-- Every family of sliced diagrams draws official ribbon graphs. -/
theorem exists_ribbonDiagram {ι : Type*}
    (T : ι → UnrolledWeightModule.WeightDiagram (line X).ends (line Y).ends) :
    ∃ D : ι → RibbonDiagramB (UnrolledWeightModule r) X Y,
      ∀ i, graphEquiv X Y (GraphCat.homMk (D i)) = Quotient.mk _ (T i) := by
  choose D hD using fun i => Quot.exists_rep ((graphEquiv X Y).symm (Quotient.mk _ (T i)))
  exact ⟨D, fun i => (graphEquiv X Y).symm_apply_eq.1 (hD i).symm |>.symm⟩

/-- Every family of official ribbon graphs is drawn by sliced diagrams. -/
theorem exists_weightDiagram {ι : Type*} (D : ι → RibbonDiagramB (UnrolledWeightModule r) X Y) :
    ∃ T : ι → UnrolledWeightModule.WeightDiagram (line X).ends (line Y).ends,
      ∀ i, graphEquiv X Y (GraphCat.homMk (D i)) = Quotient.mk _ (T i) := by
  choose T hT using fun i => Quotient.exists_rep (graphEquiv X Y (GraphCat.homMk (D i)))
  exact ⟨T, fun i => (hT i).symm⟩

end Published2.Links.WeightDiagram
