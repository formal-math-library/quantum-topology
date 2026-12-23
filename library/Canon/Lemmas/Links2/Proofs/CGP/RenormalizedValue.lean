import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Lemmas.SharedLemmasB.Proofs.RenormalizedValue
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance

/-!
# Renormalised values of closed ribbon graphs: the proofs' versions and the official ones

The renormalised invariant `F'` of a closed coloured ribbon graph is the modified trace of the graph
cut open at an edge with a colour in an ideal. The official versions cut an expression in elementary
graphs (`RibbonDiagramB.IsRenormalizedValue`) or a ribbon graph of the cube
(`CGP.IsRenormalizedValue`); the proofs cut a diagram that is divided into slices
(`Canon.IsRenormalizedValue`). Every ribbon graph of the cube has a sliced diagram and every sliced
diagram comes from such a graph, and the values are the same.

For weight modules of the unrolled quantum group of `sl(2)` the proofs have a second version,
`Canon.UnrolledWeightModule.IsProjectiveRenormalizedValue`, in which the modules are modules over
the quotient of the quantum group by `E ^ r` and `F ^ r`. It has the same values too.

## Main results

* `Published2.Links.RenormalizedValue.isRenormalizedValue_expression_iff`
* `Published2.Links.RenormalizedValue.isRenormalizedValue_iff`
* `Published2.Links.RenormalizedValue.isProjectiveRenormalizedValue_iff`
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.RenormalizedValue

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge (sliced nest wordExpression sliced_wordExpression)

section Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The sliced diagram `d` shows the closed ribbon graph `Λ` of the cube: some expression in
elementary graphs presents `Λ` up to isotopy, and `d` is its division into slices, up to moves. -/
def Shows (d : ClosedRibbonGraphDiagram C)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) : Prop :=
  ∃ E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
    Λ.IsPresentedBy E ∧ homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E

/-- Every closed ribbon graph of the cube is shown by a sliced diagram. -/
theorem exists_diagram_shows
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) : ∃ d, Shows d Λ := by
  obtain ⟨E, D, hD, hdef⟩ := RibbonGraphB.Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) Λ
  obtain ⟨d, hd⟩ := Quotient.exists_rep (sliced E)
  exact ⟨d, E, ⟨D, hD, hdef.symm⟩, hd⟩

/-- Every closed sliced diagram shows a ribbon graph of the cube. -/
theorem exists_graph_shows (d : ClosedRibbonGraphDiagram C) : ∃ Λ, Shows d Λ := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn (X := FreeMonoidalCategory.unit)
    (Y := FreeMonoidalCategory.unit) (wordExpression d.slices d.isPath)
  refine ⟨D, _, ⟨D, hD, .refl _⟩, ?_⟩
  exact ((sliced_wordExpression d.slices d.isPath).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {I : ObjectProperty C}

/-- **The renormalised values of a closed expression in elementary graphs are those of its sliced
diagrams**, in every ribbon category and for every right trace on an ideal. -/
theorem isRenormalizedValue_expression_iff (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (RibbonCategory.twist X).hom)
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (ht : ModifiedTrace.IsRightTrace θ I t)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {d : ClosedRibbonGraphDiagram C} (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced L) {x : k} :
    Canon.IsRenormalizedValue k I (fun P hP => t ⟨P, hP⟩) d x ↔
      RibbonDiagramB.IsRenormalizedValue θ I t L x :=
  (SharedLemmasB.isRenormalizedValue_iff_sliced θ hθ ht hd).symm

end Diagrams

section Transfer

open CGP.Bridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided] (D : RibbonTransfer Φ)

/-- Changing the colours of a line of ends and back gives the line. -/
theorem map_map_ends {κ κ' : Type*} {f : κ → κ'} {f' : κ' → κ} (h : Function.LeftInverse f' f)
    (l : List (TangleEnd κ)) :
    (l.map (Prod.map f _root_.id)).map (Prod.map f' _root_.id) = l := by
  rw [List.map_map, Prod.map_comp_map, h.comp_eq_id, Function.id_comp, Prod.map_id, List.map_id]

/-- A coupon of the target of a full functor that is bijective on objects, as a coupon of the
source. -/
theorem exists_backCoupon [Φ.Full] {σ : C' → C} (hσ : Function.LeftInverse Φ.obj σ)
    {s t : List (TangleEnd C')} (g : CouponColour C' s t) :
    ∃ f : CouponColour C (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id)),
      HEq (D.translateCoupon f) g := by
  obtain ⟨f, hf⟩ := D.translateCoupon_surjective (s := s.map (Prod.map σ _root_.id))
    (t := t.map (Prod.map σ _root_.id)) (cast (by rw [map_map_ends hσ, map_map_ends hσ]) g)
  exact ⟨f, hf ▸ cast_heq _ g⟩

/-- **Closed sliced diagrams are isotopic exactly when their translations are**, along a full and
faithful ribbon functor that is bijective on objects. -/
theorem equivalent_mapDiagram_iff [Φ.Full] [Φ.Faithful] (hobj : Function.Bijective Φ.obj)
    {a b : ClosedRibbonGraphDiagram C} :
    SlicedTangle.Equivalent (D.mapDiagram a) (D.mapDiagram b) ↔ SlicedTangle.Equivalent a b := by
  refine ⟨fun h => ?_, SlicedTangle.Equivalent.mapColours _ _⟩
  obtain ⟨σ, hl, hr⟩ := Function.bijective_iff_has_inverse.1 hobj
  choose g hg using fun (s t : List (TangleEnd C')) (f : CouponColour C' s t) =>
    exists_backCoupon D hr f
  have hbox : ∀ {s t s' t' : List (TangleEnd C)} (f : CouponColour C s t)
      (f' : CouponColour C s' t'), s' = s → t' = t →
      HEq (D.translateCoupon f') (D.translateCoupon f) →
      (Generator.coupon f' : Generator C (CouponColour C)) = Generator.coupon f := by
    rintro s t s' t' f f' rfl rfl h
    rw [D.translateCoupon_injective (eq_of_heq h)]
  have hslice : ∀ x : Slice C (CouponColour C),
      Slice.mapColours σ (fun {s t} => g s t) (Slice.mapColours Φ.obj D.translateCoupon x) = x := by
    rintro ⟨l, x, r⟩
    refine (Slice.mk.injEq ..).mpr ⟨map_map_ends hl l, ?_, map_map_ends hl r⟩
    cases x with
    | crossing a b o =>
      exact congrArg₂ (Generator.crossing · · o) (Prod.ext (hl a.1) rfl) (Prod.ext (hl b.1) rfl)
    | cup a => exact congrArg Generator.cup (Prod.ext (hl a.1) rfl)
    | cap a => exact congrArg Generator.cap (Prod.ext (hl a.1) rfl)
    | coupon f => exact hbox f _ (map_map_ends hl _) (map_map_ends hl _) (hg _ _ _)
  have hword : ∀ c : ClosedRibbonGraphDiagram C,
      SlicedTangle.mapColours σ (fun {s t} => g s t) (D.mapDiagram c) = c := fun c =>
    SlicedTangle.ext ((List.map_map ..).trans
      ((List.map_congr_left fun x _ => hslice x).trans (List.map_id _)))
  have hback := SlicedTangle.Equivalent.mapColours σ (fun {s t} => g s t) h
  exact hword a ▸ hword b ▸ hback

end Transfer

section WeightModules

open QuantumGroup UnrolledSl2
open CGP (IsModifiedTrace)
open CGP.Bridge (transfer moduleEquiv toOtherModule projective_toOtherObj_iff trace_eq)

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo]
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty} {d : ClosedRibbonGraphDiagram (WeightModuleB r)} {x : ℂ}

/-- **The renormalised values of a ribbon graph of the cube are those of its sliced diagrams**, for
the modified trace on the projective weight modules. -/
theorem isRenormalizedValue_iff (h : Shows d Λ)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) :
    Canon.IsRenormalizedValue ℂ (isProjective (WeightModuleB r)) (fun P hP => t ⟨P, hP⟩) d x ↔
      CGP.IsRenormalizedValue r Λ x := by
  obtain ⟨E, hE, hd⟩ := h
  exact (SharedLemmasB.isRenormalizedValue_cube_iff hE hd ht).symm

/-- **The renormalised values of a ribbon graph of the cube are the projective renormalised values
of its sliced diagrams**, with the colours read as modules over the quotient of the quantum group by
`E ^ r` and `F ^ r`. -/
theorem isProjectiveRenormalizedValue_iff (h : Shows d Λ) :
    UnrolledWeightModule.IsProjectiveRenormalizedValue r ((transfer r).mapDiagram d) x ↔
      CGP.IsRenormalizedValue r Λ x := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hto : ∀ {y : ℂ}, CGP.IsRenormalizedValue r Λ y →
      UnrolledWeightModule.IsProjectiveRenormalizedValue r ((transfer r).mapDiagram d) y :=
    fun hy => ⟨UnrolledWeightModule.projectiveTrace r,
      UnrolledWeightModule.isModifiedTrace_projectiveTrace,
      fun _ hα _ => UnrolledWeightModule.projectiveTrace_highestWeightModule hα _,
      (transfer r).isRenormalizedValue_mapDiagram
        (fun V hV => (projective_toOtherObj_iff V).2 hV)
        (fun V hV f => (trace_eq ht ⟨V, hV⟩ f _).symm) ((isRenormalizedValue_iff h ht).2 hy)⟩
  refine ⟨fun hx => ?_, hto⟩
  have hobj : Function.Bijective (toOtherModule r).obj := (moduleEquiv r).bijective
  obtain ⟨V', hV', T', hT', -⟩ := hx.choose_spec.2.2
  obtain ⟨V, rfl⟩ := hobj.2 V'
  obtain ⟨T, rfl⟩ := (transfer r).exists_mapDiagram_eq hobj (s := [(V, true)]) (t := [(V, true)]) T'
  have hT : SlicedTangle.Equivalent T.closeUp d := by
    refine (equivalent_mapDiagram_iff (transfer r) hobj).1 ?_
    have e : SlicedTangle.closeUp ((transfer r).mapDiagram T) =
        (transfer r).mapDiagram T.closeUp :=
      SlicedTangle.ext (CGP.Bridge.RibbonTransfer.slices_mapColours_closeUp T).symm
    exact e ▸ hT'
  have hy := (isRenormalizedValue_iff h ht).1
    ⟨V, (projective_toOtherObj_iff V).1 hV', T, hT, rfl⟩
  exact eq_of_isProjectiveRenormalizedValue_of_equivalent (.refl _) hx (hto hy) ▸ hy

/-- Every closed diagram of the proofs, coloured by modules over the quotient of the quantum group,
is the translation of a sliced diagram that shows a ribbon graph of the cube. -/
theorem exists_shows_mapDiagram_eq
    (e : ClosedRibbonGraphDiagram (UnrolledWeightModule r)) :
    ∃ Λ d, Shows (C := WeightModuleB r) d Λ ∧ (transfer r).mapDiagram d = e := by
  obtain ⟨d, hd⟩ :=
    (transfer r).exists_mapDiagram_eq (moduleEquiv r).bijective (s := []) (t := []) e
  obtain ⟨Λ, hΛ⟩ := exists_graph_shows d
  exact ⟨Λ, d, hΛ, hd⟩

end WeightModules

end Published2.Links.RenormalizedValue

end
