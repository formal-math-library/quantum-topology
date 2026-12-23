/-
The Reshetikhin–Turaev theory of a category with one simple object.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.FurtherTheory.UnitColours.ClosedCobordism
import Canon.Lemmas.FurtherTheory.UnitColours.Trivialisation

/-!
# The theory of a category with one simple object

In a modular category whose simple objects are all isomorphic to the unit object, with the root one
of its dimension, the Reshetikhin–Turaev theory is trivial on surfaces without marked points and
cobordisms without ribbon graph, and on cobordisms with a ribbon graph whose colours are isomorphic
to the unit object by morphisms that its coupons respect.

## Main results

* `FurtherTheory.UnitColours.map_eq_id`: the closed cobordisms.
* `FurtherTheory.UnitColours.exists_lines`: the spaces of surfaces and the maps of cobordisms.
* `FurtherTheory.UnitColours.hom_comp_map_of_isUnitalGraph`: cobordisms with ribbon graphs.
-/

open CategoryTheory MonoidalCategory DGGPR DecoratedCobordism
open DefectTQFT (RTTheory)

noncomputable section

universe v u

namespace FurtherTheory.UnitColours

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (Z : RTTheory k θ 1) (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C))

section

variable {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V}
  (hts : ∀ V : C, Nonempty (V ≅ 𝟙_ C) → t V ≫ s V = 𝟙 V ∧ s V ≫ t V = 𝟙 (𝟙_ C))

include hC hts

/-- A closed cobordism with a graph of unit colours acts as the identity. -/
theorem map_eq_id
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : IsUnitalGraph t s X.graph) : Z.map X = 𝟙 _ := by
  refine map_eq_id_of_connected Z.isGraphTQFT.1 (fun X hX hc => ?_) X hX
  obtain ⟨T, hT, ⟨z, hz⟩, h⟩ := Z.isGraphTQFT.2.2 X hc
  have e := h z hz
  rw [eq_one_of_isGraphInvariant hC hts hX hT hz, one_smul] at e
  simpa using congrArg (fun f => Z.unit.inv ≫ f ≫ Z.unit.hom) e

/-- **Cobordisms with graphs of unit colours** act on surfaces without marked points as those
without ribbon graph do. -/
theorem hom_comp_map_of_isUnitalGraph
    {e : ∀ S : DecoratedSurface C, S.marks = ∅ → (𝟙_ (ModuleCat.{v} k) ≅ Z.obj S)}
    (he : ∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
      (M : DecoratedCobordism S T), M.graph.figure = (∅, ∅) →
        (e S hS).hom ≫ Z.map M = (e T hT).hom)
    {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅) (M : DecoratedCobordism S T)
    (hM : IsUnitalGraph t s M.graph) : (e S hS).hom ≫ Z.map M = (e T hT).hom := by
  obtain ⟨W⟩ := SurfaceBounds.nonempty_bordism S.surface
  obtain ⟨W'⟩ := SurfaceBounds.nonempty_bordism T.surface
  let F := plain (S := (DecoratedSurface.empty : DecoratedSurface C)) rfl hS W 0
  let G := plain (S' := (DecoratedSurface.empty : DecoratedSurface C)) hT rfl W'.reverse 0
  have hF : F.graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.empty) rfl hS W
  have hG : G.graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons (S' := DecoratedSurface.empty) hT rfl W'.reverse
  obtain ⟨Y, hY⟩ := exists_isGluing M G
  obtain ⟨X, hX⟩ := exists_isGluing F Y
  have e₁ : Z.map F ≫ Z.map M ≫ Z.map G = 𝟙 _ :=
    ((Z.isGraphTQFT.1.map_comp _ _ _ hX).trans (congrArg (Z.map F ≫ ·)
      (Z.isGraphTQFT.1.map_comp _ _ _ hY))).symm.trans (map_eq_id Z hC hts X
        ((isUnitalGraph_of_figure_eq hF).of_isGluing
          (hM.of_isGluing (isUnitalGraph_of_figure_eq hG) hY hT) hX hS))
  have e₂ := he rfl hS F hF
  have e₃ := he hT rfl G hG
  have : IsIso (Z.map G) := by
    rw [← Iso.eq_inv_comp] at e₃
    rw [e₃]
    infer_instance
  rw [← cancel_mono (Z.map G), e₃, ← e₂, Category.assoc, Category.assoc, e₁, Category.comp_id]

end

include hC in
/-- **The spaces of surfaces without marked points are lines**, with isomorphisms to the line that
the cobordisms without ribbon graph and the monoidal structure respect. -/
theorem exists_lines [CharZero k] :
    ∃ e : ∀ S : DecoratedSurface C, S.marks = ∅ → (𝟙_ (ModuleCat.{v} k) ≅ Z.obj S),
      (∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
        (M : DecoratedCobordism S T), M.graph.figure = (∅, ∅) →
          (e S hS).hom ≫ Z.map M = (e T hT).hom) ∧
      (∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅),
        ((e S hS).hom ⊗ₘ (e T hT).hom) ≫ (Z.μ S T).hom = (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫
          (e (S.sum T) (GraphTheory.marks_sum hS hT)).hom) ∧
      e DecoratedSurface.empty rfl = Z.unit := by
  classical
  refine exists_trivialisation Z.isGraphTQFT.1 fun X hX => map_eq_id Z hC
    (t := fun V => if h : Nonempty (V ≅ 𝟙_ C) then h.some.hom else 0)
    (s := fun V => if h : Nonempty (V ≅ 𝟙_ C) then h.some.inv else 0) (fun V hV => by simp [hV]) X
    (isUnitalGraph_of_figure_eq hX)

end FurtherTheory.UnitColours
