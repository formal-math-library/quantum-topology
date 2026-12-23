/-
Sliced diagrams of tangles and the official diagrams of coloured ribbon graphs.
-/
import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Lemmas.Links2.Proofs.RibbonTangles.PlainWords
import Canon.RibbonDiagram.TangleCat

/-!
# Sliced diagrams and ribbon graphs

The proofs draw framed tangles and ribbon graphs by sliced diagrams `Canon.SlicedTangle`, words of
slices with one crossing, minimum, maximum or coupon each, up to the moves of
`Canon.SlicedTangle.Equivalent`.  The official ribbon graphs are the expressions `RibbonDiagramB` in
elementary graphs, up to `RibbonDiagramB.IsotopicB`.  A sliced diagram becomes an expression slice
by slice, once its colours are read as objects of a monoidal category with duals and its coupons as
coupons of ribbon graphs.  Isotopic diagrams give isotopic ribbon graphs.  For diagrams without
coupons, with one object for each colour, the converse holds as well.  With coupons it holds when
these carry morphisms, the official colours of coupons: then ribbon graphs and sliced diagrams form
equivalent categories (`Canon.Lemmas.Links2.Proofs.RibbonGraph.SlicedFunctor`).

## Main definitions and results

* `Published2.Links.RibbonTangles.graph`: the official ribbon graph of a sliced diagram.
* `Published2.Links.RibbonTangles.isotopicB_graph`: isotopic diagrams have isotopic ribbon graphs.
* `Published2.Links.RibbonTangles.tangle`: the official ribbon tangle of a diagram without coupons.
* `Published2.Links.RibbonTangles.isotopicB_tangle_iff`: sliced diagrams without coupons are
  isotopic exactly when their official ribbon tangles are.
-/

universe w' w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.RibbonTangles

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Sound

open SharedLemmasB

attribute [local instance] Row.rightRigid RowReading.ribbonCategory

/-- Ribbon graphs that are the same sliced diagram up to isotopy are isotopic. -/
theorem isotopicB_of_rowsValue_eq {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : rowsReading.value T = rowsReading.value T') :
    IsotopicB T T' := by
  have e := (RowReading.reading (C := C)).value_eq_of_rowsValue_eq h
  refine Row.isotopic ((cancel_epi (RowReading.rebuild X).hom).1 ?_)
  exact (RowReading.value_comp_rebuild T).symm.trans
    ((congrArg (· ≫ _) e).trans (RowReading.value_comp_rebuild T'))

end Sound

section Graph

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'} (F : κ → C)
  (G : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    BracketedColour C (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)))
  {s t : List (TangleEnd κ)} {X Y : FreeMonoidalCategory (C × Bool)}

/-- **The official ribbon graph of a sliced diagram.**  The strands of colour `c` are coloured by
the object `F c` and the coupons are read as coupons of ribbon graphs by `G`; the lines of ends of
the diagram are bracketed as the rows `X` and `Y`.  The slices are stacked in their order, each of
them being its crossing, minimum, maximum or coupon between parallel strands. -/
def graph (hX : ends X = s.map (Prod.map F _root_.id)) (hY : ends Y = t.map (Prod.map F _root_.id))
    (T : SlicedTangle κ Coupon s t) : RibbonDiagramB C X Y :=
  (RibbonDiagramB.struct (toNest hX).hom).comp
    ((rowsExpression (T.mapColours F G).slices (T.mapColours F G).isPath).comp
      (RibbonDiagramB.struct (toNest hY).inv))

/-- Read as a sliced diagram again, the ribbon graph of a sliced diagram is that diagram in the new
colours. -/
theorem rowsValue_graph (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) (T : SlicedTangle κ Coupon s t) :
    rowsReading.value (graph F G hX hY T) =
      eqToHom (lineRow_eq hX) ≫
        homMk (X := ⟨s.map (Prod.map F _root_.id)⟩) (Y := ⟨t.map (Prod.map F _root_.id)⟩)
          (T.mapColours F G) ≫
        eqToHom (lineRow_eq hY).symm :=
  value_conj (K := BracketedColour C) (fun {_ _} box => box) _ _ _ _ (lineRow_eq hX)
    (lineRow_eq hY) (lineRow_eq (ends_nest _)) (lineRow_eq (ends_nest _))
    (rowsValue_rowsExpression (T.mapColours F G))

/-- **Isotopic sliced diagrams have isotopic ribbon graphs**, whatever objects stand for the colours
and whatever coupons of ribbon graphs for the coupons. -/
theorem isotopicB_graph (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) {T T' : SlicedTangle κ Coupon s t}
    (h : T.Equivalent T') : IsotopicB (graph F G hX hY T) (graph F G hX hY T') := by
  have e : homMk (X := ⟨s.map (Prod.map F _root_.id)⟩) (Y := ⟨t.map (Prod.map F _root_.id)⟩)
      (T.mapColours F G) = homMk (T'.mapColours F G) := Quotient.sound (h.mapColours F G)
  exact isotopicB_of_rowsValue_eq ((rowsValue_graph F G hX hY T).trans
    ((congrArg (fun m => _ ≫ m ≫ _) e).trans (rowsValue_graph F G hX hY T').symm))

end Graph

section Blank

/-- Coupons without a mark, one for each pair of lines. -/
abbrev Blank (κ : Type w) : List (TangleEnd κ) → List (TangleEnd κ) → Type := fun _ _ => Unit

/-- The reading of ribbon graphs as sliced diagrams in which the coupons lose their marks. -/
abbrev blankReading : Interpretation C (DiagramCategory C (Blank C)) :=
  lineReading fun {_ _} _ => ()

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A coupon without a mark between equal lines. -/
theorem eqToHom_comp_coupon {A A' B B' : DiagramCategory C (Blank C)} (h : A' = A) (h' : B = B') :
    eqToHom h ≫ homMk (X := A) (Y := B)
        (ofGenerator (Generator.coupon (s := A.ends) (t := B.ends) ())) ≫ eqToHom h' =
      homMk (X := A') (Y := B')
        (ofGenerator (Generator.coupon (s := A'.ends) (t := B'.ends) ())) := by
  subst h h'
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Isotopic ribbon graphs are isotopic sliced diagrams when the marks of the coupons are
forgotten. -/
theorem blankValue_eq {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y}
    (h : IsotopicB D D') : blankReading.value D = blankReading.value D' := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id X Y => exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X => exact (FreeMonoidalCategory.project lineEnd).map_id X
  | struct_comp s s' => exact (FreeMonoidalCategory.project lineEnd).map_comp s s'
  | struct_tensor s s' => exact project_map_tensor lineEnd s s'
  | alpha_naturality f g h => exact associator_naturality _ _ _
  | lambda_naturality f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | @coupon_struct X X' Y Y' s f s' =>
    obtain ⟨p, hp⟩ := exists_project_eq_eqToHom (K := Blank C) s
    obtain ⟨q, hq⟩ := exists_project_eq_eqToHom (K := Blank C) s'
    show (FreeMonoidalCategory.project lineEnd).map s ≫ _ ≫
      (FreeMonoidalCategory.project lineEnd).map s' = _
    rw [hp, hq]
    exact eqToHom_comp_coupon p q
  | crossing_crossingInv X Y => exact Iso.hom_inv_id _
  | crossingInv_crossing X Y => exact Iso.inv_hom_id _
  | crossing_naturality f g => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward (blankReading.row X) (blankReading.row Y)
      (blankReading.row Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse (blankReading.row X) (blankReading.row Y)
      (blankReading.row Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X => exact Iso.hom_inv_id _
  | twistInv_twist X => exact Iso.inv_hom_id _
  | twist_naturality f => exact RibbonCategory.twist_naturality (blankReading.value f)
  | twist_tensor X Y => exact RibbonCategory.twist_tensor _ _
  | cup_cap V =>
    have h := ExactPairing.evaluation_coevaluation (lineEnd (K := Blank C) (V, true))
      (lineEnd (K := Blank C) (V, true))ᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup V =>
    have h := ExactPairing.coevaluation_evaluation (lineEnd (K := Blank C) (V, true))
      (lineEnd (K := Blank C) (V, true))ᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup V =>
    have h := coevaluation_comp_rightAdjointMate
      (RibbonCategory.twist (lineEnd (K := Blank C) (V, true))).hom
    rw [← RibbonCategory.twist_rightDual, ← tensorHom_id, ← id_tensorHom] at h
    exact h.symm

end Blank

section Tangle

variable {κ : Type w} {F : κ → C} {s t : List (TangleEnd κ)} {X Y : FreeMonoidalCategory (C × Bool)}

/-- **The official ribbon tangle of a sliced diagram without coupons**: its official ribbon graph,
the strands of colour `c` being coloured by the object `F c`. -/
abbrev tangle (F : κ → C) (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) (T : SlicedTangle κ (NoCoupon κ) s t) :
    RibbonDiagramB C X Y :=
  graph F noBox hX hY T

/-- The official ribbon tangle of a sliced diagram without coupons is a ribbon tangle: a ribbon
graph without coupons. -/
theorem isTangle_tangle (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) (T : SlicedTangle κ (NoCoupon κ) s t) :
    IsTangle (tangle F hX hY T) := by
  have hg : ∀ g : Generator κ (NoCoupon κ),
      IsTangle (genExpression (g.mapColours (Coupon' := BracketedColour C) F noBox))
    | .crossing _ _ true | .crossing _ _ false | .cup (_, true) | .cap (_, false) => trivial
    | .cup (_, false) => ⟨trivial, trivial, trivial, trivial⟩
    | .cap (_, true) => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  have hw : ∀ (w : List (Slice κ (NoCoupon κ))) {s t : List (TangleEnd C)}
      (h : IsPath s (w.map (Slice.mapColours (Coupon' := BracketedColour C) F noBox)) t),
      IsTangle (rowsExpression _ h) := by
    intro w
    induction w with
    | nil => exact fun _ => trivial
    | cons x w ih =>
      exact fun h => ⟨trivial, ⟨trivial, ⟨trivial, hg x.gen, trivial⟩, trivial⟩, ih h.2⟩
  exact ⟨trivial, hw _ _, trivial⟩

/-- **Sliced diagrams without coupons are isotopic exactly when their official ribbon tangles are.**
This holds for all colours and all directions of the strands, if different colours are read as
different objects. -/
theorem isotopicB_tangle_iff (hF : Function.Injective F)
    (hX : ends X = s.map (Prod.map F _root_.id)) (hY : ends Y = t.map (Prod.map F _root_.id))
    {T T' : SlicedTangle κ (NoCoupon κ) s t} :
    IsotopicB (tangle F hX hY T) (tangle F hX hY T') ↔ T.Equivalent T' := by
  have hv := fun T : SlicedTangle κ (NoCoupon κ) s t =>
    value_conj (K := Blank C) (fun {_ _} _ => ()) (toNest hX).hom (toNest hY).inv _ _
      (lineRow_eq hX) (lineRow_eq hY) (lineRow_eq (ends_nest _)) (lineRow_eq (ends_nest _))
      (value_rowsExpression _ _ (T.mapColours F noBox).isPath)
  refine ⟨fun h => ?_, isotopicB_graph F noBox hX hY⟩
  have e := (hv T).symm.trans ((blankValue_eq h).trans (hv T'))
  refine equivalent_of_mapColours hF (equivalent_of_lift
    (Quotient.exact ((cancel_mono _).1 ((cancel_epi _).1 e))) ?_ ?_)
  all_goals
    refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact box.elim
    | _ => rfl

end Tangle

end Published2.Links.RibbonTangles
