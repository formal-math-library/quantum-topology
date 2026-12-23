/-
The linear extension of the renormalised invariant, on sliced diagrams and on graphs of the cube.
-/
import Canon.Lemmas.Links3.Proofs.CGP.SpaceValue
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Published3.CGP.LinkColouring

/-!
# Renormalised values of graphs coloured by combinations

The proofs extend the renormalised invariant linearly to families of sliced diagrams: the colours of
some components are left open and are then given as formal combinations of modules.  The official
extension, `Published3.IsLinkColouredValue`, has a ribbon graph of the cube and the ribbons that
carry the combinations.  When the diagrams of the family draw the recoloured graphs, the two have
the same values.

## Main definitions

* `Published3.Links.CombinationValue.Draws`

## Main results

* `Published3.Links.CombinationValue.isExtendedRenormalizedValue_iff`
* `Published3.Links.CombinationValue.exists_draws`
-/

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2
open RibbonDiagramB.OtherBridge Canon.SlicedTangle.DiagramCategory
open Canon (ClosedRibbonGraphDiagram UnrolledWeightModule)
open CGP.Bridge (moduleEquiv toOtherObj transfer weightRibbon)

noncomputable section

namespace Published3.Links.CombinationValue

attribute [local instance] weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {m : ℕ}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {κ : Fin m → Fin Λ.graph.ribbons}

/-- The sliced diagram `L` draws the graph `Λ` with the ribbons `κ i` recoloured by the modules
`V i`: it is a diagram, with the colours translated, of an expression in elementary graphs that
presents the recoloured graph. -/
def Draws (κ : Fin m → Fin Λ.graph.ribbons) (V : Fin m → WeightModuleB r)
    (L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)) : Prop :=
  ∃ Λ', Λ.IsRecolouring κ V Λ' ∧
    ∃ (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (d : ClosedRibbonGraphDiagram (WeightModuleB r)), Λ'.IsPresentedBy E ∧
        homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E ∧ (transfer r).mapDiagram d = L

/-- A sliced diagram of a recoloured graph has the values of that graph. -/
private theorem Draws.isProjectiveRenormalizedValue_iff {V : Fin m → WeightModuleB r}
    {L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} (h : Draws κ V L) (x : ℂ) :
    UnrolledWeightModule.IsProjectiveRenormalizedValue r L x ↔
      ∃ Λ', Λ.IsRecolouring κ V Λ' ∧ CGP.IsRenormalizedValue r Λ' x := by
  obtain ⟨Λ', hΛ', E, d, hE, hd, rfl⟩ := h
  rw [SpaceGraph.isProjectiveRenormalizedValue_iff hE hd]
  refine ⟨fun hx => ⟨Λ', hΛ', hx⟩, fun ⟨Λ'', h, hx⟩ => hx.of_isDeformableTo ?_⟩
  exact RibbonGraphB.Diagram.isDeformableTo_of_figure_eq
    (Prod.ext (h.2.trans hΛ'.2.symm) (h.1.trans hΛ'.1.symm))

/-- **The linear extensions agree.**  Let `G` be a family of sliced diagrams with `m` open colours
that draws the graph `Λ` of the cube with the ribbons `κ i` recoloured.  For combinations `c i` of
modules the values of the family are the values of the official extension on `Λ`. -/
theorem isExtendedRenormalizedValue_iff
    {G : (Fin m → UnrolledWeightModule r) → ClosedRibbonGraphDiagram (UnrolledWeightModule r)}
    {c : Fin m → WeightModuleB r →₀ ℂ}
    (hG : ∀ V, (∀ i, V i ∈ (c i).support) → Draws κ V (G fun i => toOtherObj (V i))) (x : ℂ) :
    UnrolledWeightModule.IsExtendedRenormalizedValue G
      (fun i => (c i).mapDomain toOtherObj) x ↔ IsLinkColouredValue r Λ κ c x := by
  classical
  have hinj : Function.Injective (toOtherObj (r := r)) := (moduleEquiv r).injective
  have happ (V : Fin m → WeightModuleB r) (i : Fin m) :
      (c i).mapDomain toOtherObj (toOtherObj (V i)) = c i (V i) :=
    Finsupp.mapDomain_apply hinj _ _
  have hmem (V : Fin m → WeightModuleB r) :
      V ∈ Fintype.piFinset (fun i => (c i).support) ↔ (fun i => toOtherObj (V i)) ∈
        Fintype.piFinset fun i => ((c i).mapDomain toOtherObj).support := by
    simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff, happ]
  have hsum (v : (Fin m → UnrolledWeightModule r) → ℂ) :
      ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) *
          v (fun i => toOtherObj (V i)) =
        ∑ V ∈ Fintype.piFinset fun i => ((c i).mapDomain toOtherObj).support,
          (∏ i, (c i).mapDomain toOtherObj (V i)) * v V :=
    Finset.sum_equiv (Equiv.piCongrRight fun _ => moduleEquiv r) hmem fun V _ =>
      congrArg (· * _) (Finset.prod_congr rfl fun i _ => (happ V i).symm)
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Nat.AtLeastTwo.prop, fun V => v fun i => toOtherObj (V i), fun V hV => ?_, ?_⟩
    · exact ((hG V (Fintype.mem_piFinset.1 hV)).isProjectiveRenormalizedValue_iff _).1
        (hv _ ((hmem V).1 hV))
    · exact (hsum v).symm
  · rintro ⟨-, v, hv, rfl⟩
    refine ⟨fun V => v fun i => (moduleEquiv r).symm (V i), fun V hV => ?_, ?_⟩
    · obtain ⟨W, rfl⟩ := (Equiv.piCongrRight fun _ : Fin m => moduleEquiv r).surjective V
      have hW := (hmem W).2 hV
      refine ((hG W (Fintype.mem_piFinset.1 hW)).isProjectiveRenormalizedValue_iff _).2 ?_
      convert hv W hW
      exact (moduleEquiv r).symm_apply_apply _
    · refine Eq.trans ?_ (hsum _)
      refine Finset.sum_congr rfl fun V _ => congrArg (_ * v ·) (funext fun i => ?_)
      exact ((moduleEquiv r).symm_apply_apply (V i)).symm

/-- **Families of diagrams exist.**  For distinct closed ribbons `κ i` of a graph `Λ` of the cube
some family of sliced diagrams with `m` open colours draws the graph with these ribbons
recoloured. -/
theorem exists_draws (hκ : Function.Injective κ) (ha : ∀ i, Λ.graph.annular (κ i) = true) :
    ∃ G : (Fin m → UnrolledWeightModule r) → ClosedRibbonGraphDiagram (UnrolledWeightModule r),
      ∀ V, Draws κ V (G fun i => toOtherObj (V i)) := by
  have h (V : Fin m → UnrolledWeightModule r) :
      ∃ L, Draws κ (fun i => (moduleEquiv r).symm (V i)) L := by
    obtain ⟨Λ', hΛ'⟩ := Λ.exists_isRecolouring_of_annular κ hκ ha fun i =>
      (moduleEquiv r).symm (V i)
    obtain ⟨E, D, hD, hdef⟩ := RibbonGraphB.Diagram.exists_isDeformableTo_drawn
      (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) Λ'
    obtain ⟨d, hd⟩ : ∃ d : ClosedRibbonGraphDiagram (WeightModuleB r),
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E := Quotient.exists_rep (sliced E)
    exact ⟨_, Λ', hΛ', E, d, ⟨D, hD, hdef.symm⟩, hd, rfl⟩
  choose G hG using h
  refine ⟨G, fun V => ?_⟩
  have := hG fun i => toOtherObj (V i)
  simpa only [show ∀ i, (moduleEquiv r).symm (toOtherObj (V i)) = V i from
    fun i => (moduleEquiv r).symm_apply_apply _] using this

end Published3.Links.CombinationValue

end
