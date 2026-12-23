/-
Closing strands of sliced diagrams and of official ribbon graphs.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.RibbonTangles
import Canon.Lemmas.Links2.Proofs.RibbonTangles.Isotopy
import Canon.ModifiedTrace
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram
import Canon.RibbonDiagram.BraidClosure

/-!
# Closing strands

To close the last strand of a sliced diagram by an arc on its right, or a diagram with a single
strand altogether, is the operation of the same name on the official ribbon graphs: the partial
trace `ModifiedTrace.rightPartialTrace` of the ribbon category of ribbon graphs, which for an upward
strand is `RibbonDiagramB.closeLast`, and the closure `RibbonDiagramB.closure`.

## Main results

* `Published2.Links.RibbonTangles.homMk_graph_closeStrand`: `Canon.SlicedTangle.closeStrand`, which
  closes an upward strand, is the partial trace.
* `Published2.Links.RibbonTangles.homMk_tangle_closeLast`: `Canon.SlicedTangle.closeLast`, which
  closes a strand of any direction in a word without coupons, is the partial trace.
* `Published2.Links.RibbonTangles.isotopicB_graph_closeUp`: `Canon.SlicedTangle.closeUp`, which
  closes up a diagram with one strand, is the closure.
-/

universe w' w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.RibbonTangles

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

section Line

variable {κ : Type w} {K : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- A line with one end. -/
abbrev endAt (a : TangleEnd κ) : DiagramCategory κ K := ⟨[a]⟩

/-- A word with its last strand closed, as a composite. -/
theorem close_eq {A : DiagramCategory κ K} {s L : List (TangleEnd κ)} (hA : A = ⟨s⟩)
    (a : TangleEnd κ) (hL : L = s ++ [a]) (M : SlicedTangle κ K L L) (N : SlicedTangle κ K s s)
    (hN : N.slices = ⟨s, .cup a, []⟩ :: (M.slices.map (Slice.whisker · [] [a.flip]) ++
      [⟨s, .cap a, []⟩]))
    {m : A ⊗ endAt a ⟶ A ⊗ endAt a}
    (hm : m = eqToHom (by rw [hA, hL]; rfl) ≫ homMk (X := ⟨L⟩) (Y := ⟨L⟩) M ≫
      eqToHom (by rw [hA, hL]; rfl))
    {u : 𝟙_ (DiagramCategory κ K) ⟶ endAt a ⊗ endAt a.flip}
    (hu : u = generatorHom (.cup a))
    {c : (endAt a : DiagramCategory κ K) ⊗ endAt a.flip ⟶ 𝟙_ _}
    (hc : c = generatorHom (.cap a)) :
    (ρ_ A).inv ≫ (𝟙 A ⊗ₘ u) ≫ (α_ A (endAt a) (endAt a.flip)).inv ≫
        (m ⊗ₘ 𝟙 (endAt a.flip)) ≫ (α_ A (endAt a) (endAt a.flip)).hom ≫ (𝟙 A ⊗ₘ c) ≫
          (ρ_ A).hom =
      eqToHom hA ≫ homMk (X := ⟨s⟩) (Y := ⟨s⟩) N ≫ eqToHom hA.symm := by
  subst hA hL hm hu hc
  simp only [generatorHom, associator_hom_eq, associator_inv_eq, rightUnitor_hom_eq,
    rightUnitor_inv_eq, eqToHom_eq_homMk, id_eq_homMk, tensorHom_homMk, homMk_comp]
  refine homMk_eq_of_slices ?_
  simp only [SlicedTangle.comp, ends_tensorObj, ends_tensorUnit, SlicedTangle.copy,
    SlicedTangle.id, List.cons_append, List.nil_append, slices_whiskerRight, Slice.whisker_nil,
    List.map_nil, SlicedTangle.tensor, List.append_nil, slices_whiskerLeft, hN]
  have e : ∀ g : Generator κ K, ((ofGenerator g).whiskerLeft s).slices = [⟨s, g, []⟩] := fun g => by
    simp [ofGenerator, Slice.whisker]
  exact congrArg₂ (· ++ ·) (e _) (congrArg (_ ++ ·) (e _))

/-- A diagram with one strand closed up, as a composite. -/
theorem closeUp_eq (a : TangleEnd κ) (M : SlicedTangle κ K [a] [a]) {m θ : endAt a ⟶ endAt a}
    (hm : m = homMk (X := endAt a) (Y := endAt a) M)
    {u : 𝟙_ (DiagramCategory κ K) ⟶ endAt a ⊗ endAt a.flip} (hu : u = generatorHom (.cup a))
    {c : (endAt a : DiagramCategory κ K) ⊗ endAt a.flip ⟶ 𝟙_ _}
    (hc : (θ ⊗ₘ 𝟙 (endAt a.flip)) ≫ c = generatorHom (.cap a)) :
    u ≫ ((m ≫ θ) ⊗ₘ 𝟙 (endAt a.flip)) ≫ c = homMk (X := 𝟙_ _) (Y := 𝟙_ _) M.closeUp := by
  have h : (m ≫ θ) ⊗ₘ 𝟙 (endAt a.flip) = (m ⊗ₘ 𝟙 (endAt a.flip)) ≫ (θ ⊗ₘ 𝟙 (endAt a.flip)) := by
    simp
  rw [h, Category.assoc, hc, hu, hm, tensorHom_id]
  rfl

end Line

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Values

/-- The official cup over a downward end is a minimum. -/
theorem value_nestedCup (V : C) :
    rowsReading.value (nestedCup (.of (V, false))) = generatorHom (.cup (V, false)) := by
  refine Eq.trans ?_ (generatorHom_cup_down V).symm
  refine Eq.trans ?_ (RibbonCategory.leftCoevaluation_eq
    (endAt (V, true) : DiagramCategory C (BracketedColour C))).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ _ ≫ ·) (id_tensorHom _ _))

/-- The official cap of the other side over an upward end is a maximum. -/
theorem value_cap_up (V : C) :
    rowsReading.value (((RibbonDiagramB.twist (.of (V, true))).tensor
        (RibbonDiagramB.id (.of (V, false)))).comp
      ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp
        (RibbonDiagramB.cap V))) = generatorHom (.cap (V, true)) :=
  Eq.trans (congrArg (· ≫ _ ≫ _) (tensorHom_id _ _)) (generatorHom_cap_up V).symm

/-- The official cap of the other side over a downward end is a maximum. -/
theorem value_cap_down (V : C) :
    rowsReading.value (((RibbonDiagramB.twist (.of (V, false))).tensor
        (RibbonDiagramB.id (.of (V, true)))).comp
      ((RibbonDiagramB.crossing (.of (V, false)) (.of (V, true))).comp
        (nestedCap (.of (V, false))))) = generatorHom (.cap (V, false)) := by
  refine Eq.trans ?_ (RibbonCategory.evaluation_eq_twisted (lineEnd (V, true))).symm
  refine (congrArg (· ≫ _ ≫ _) (tensorHom_id _ _)).trans ?_
  exact congrArg (fun f => _ ≫ _ ≫ f ≫ _) (tensorHom_id _ _)

/-- The ribbon graph `f` with the last end `a` of its two rows joined by an arc on its right. -/
private def closeEnd (a : C × Bool) {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C (X.tensor (.of a)) (Y.tensor (.of a))) : RibbonDiagramB C X Y :=
  (RibbonDiagramB.struct (ρ_ X).inv).comp
    (((RibbonDiagramB.id X).tensor (nestedCup (.of a))).comp
      ((RibbonDiagramB.struct (α_ X (.of a) (dualRow (.of a))).inv).comp
        ((f.tensor (RibbonDiagramB.id (dualRow (.of a)))).comp
          ((RibbonDiagramB.struct (α_ Y (.of a) (dualRow (.of a))).hom).comp
            (((RibbonDiagramB.id Y).tensor
                (((RibbonDiagramB.twist (.of a)).tensor (RibbonDiagramB.id (dualRow (.of a)))).comp
                  ((RibbonDiagramB.crossing (.of a) (dualRow (.of a))).comp
                    (nestedCap (.of a))))).comp
              (RibbonDiagramB.struct (ρ_ Y).hom))))))

end Values

section Graph

open FurtherTheory.RibbonTangles

attribute [local instance] graphBraided graphRigid

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'} (F : κ → C)
  (G : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    BracketedColour C (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)))
  {s : List (TangleEnd κ)} {X : FreeMonoidalCategory (C × Bool)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of a row with one more end. -/
theorem ends_snoc (hX : ends X = s.map (Prod.map F _root_.id)) (a : TangleEnd κ) :
    ends (X.tensor (.of (F a.1, a.2))) = (s ++ [a]).map (Prod.map F _root_.id) := by
  rw [List.map_append, ← hX]
  rfl

/-- A word whose last strand is closed has the ribbon graph whose last strand is closed. -/
private theorem isotopicB_graph_close (hX : ends X = s.map (Prod.map F _root_.id))
    (a : TangleEnd κ) (M : SlicedTangle κ Coupon (s ++ [a]) (s ++ [a]))
    (N : SlicedTangle κ Coupon s s)
    (hN : N.slices = ⟨s, .cup a, []⟩ :: (M.slices.map (Slice.whisker · [] [a.flip]) ++
      [⟨s, .cap a, []⟩])) :
    IsotopicB (graph F G hX hX N)
      (closeEnd (F a.1, a.2) (graph F G (ends_snoc F hX a) (ends_snoc F hX a) M)) := by
  refine isotopicB_of_rowsValue_eq ((rowsValue_graph F G hX hX N).trans ?_)
  have hN' : (N.mapColours F G).slices = ⟨s.map (Prod.map F _root_.id), .cup (F a.1, a.2), []⟩ ::
      ((M.mapColours F G).slices.map (Slice.whisker · [] [TangleEnd.flip (F a.1, a.2)]) ++
        [⟨s.map (Prod.map F _root_.id), .cap (F a.1, a.2), []⟩]) := by
    simp only [SlicedTangle.mapColours, hN, List.map_cons, List.map_append, List.map_nil,
      map_mapColours_whisker F G]
    rfl
  have hm := rowsValue_graph F G (ends_snoc F hX a) (ends_snoc F hX a) M
  obtain ⟨c, b⟩ := a
  cases b
  · exact (close_eq (lineRow_eq hX) (F c, false) (List.map_append ..) (M.mapColours F G)
      (N.mapColours F G) hN' hm (value_nestedCup (F c)) (value_cap_down (F c))).symm
  · exact (close_eq (lineRow_eq hX) (F c, true) (List.map_append ..) (M.mapColours F G)
      (N.mapColours F G) hN' hm rfl (value_cap_up (F c))).symm

/-- The words that `Canon.SlicedTangle.closeStrand` consists of. -/
private theorem slices_closeStrand (δ : κ)
    (M : SlicedTangle κ Coupon (s ++ [(δ, true)]) (s ++ [(δ, true)])) :
    (closeStrand s δ M).slices = ⟨s, .cup (δ, true), []⟩ ::
      (M.slices.map (Slice.whisker · [] [TangleEnd.flip (δ, true)]) ++
        [⟨s, .cap (δ, true), []⟩]) := by
  simp [closeStrand, ofGenerator, Slice.whisker, TangleEnd.flip]

/-- Closing the last, upward strand of a sliced diagram gives, up to isotopy, the official ribbon
graph `RibbonDiagramB.closeLast` of its ribbon graph. -/
theorem isotopicB_graph_closeStrand (hX : ends X = s.map (Prod.map F _root_.id)) (δ : κ)
    (M : SlicedTangle κ Coupon (s ++ [(δ, true)]) (s ++ [(δ, true)])) :
    IsotopicB (graph F G hX hX (closeStrand s δ M)) (RibbonDiagramB.closeLast (F δ)
      (graph F G (ends_snoc F hX (δ, true)) (ends_snoc F hX (δ, true)) M)) :=
  isotopicB_graph_close F G hX (δ, true) M _ (slices_closeStrand δ M)

/-- **Closing the last, upward strand of a sliced diagram is the partial trace of its ribbon
graph**, for all diagrams, colours and coupons: the isotopy class of the ribbon graph of the closed
diagram is the official right partial trace, in the ribbon category of ribbon graphs, of the class
of the ribbon graph of the diagram. -/
theorem homMk_graph_closeStrand (hX : ends X = s.map (Prod.map F _root_.id)) (δ : κ)
    (M : SlicedTangle κ Coupon (s ++ [(δ, true)]) (s ++ [(δ, true)])) :
    GraphCat.homMk (graph F G hX hX (closeStrand s δ M)) =
      ModifiedTrace.rightPartialTrace (C := GraphCat C) graphTwist (V := X) (V' := X)
        (FreeMonoidalCategory.of (F δ, true))
        (GraphCat.homMk (graph F G (ends_snoc F hX (δ, true)) (ends_snoc F hX (δ, true)) M)) :=
  GraphCat.Hom.sound (isotopicB_graph_closeStrand F G hX δ M)

/-- **Closing up a diagram with one strand is the closure of its ribbon graph**, for both directions
of the strand. -/
theorem isotopicB_graph_closeUp (a : TangleEnd κ) (T : SlicedTangle κ Coupon [a] [a]) :
    IsotopicB (graph F G (X := .unit) (Y := .unit) rfl rfl T.closeUp)
      (RibbonDiagramB.closure
        (graph F G (X := .of (F a.1, a.2)) (Y := .of (F a.1, a.2)) rfl rfl T)) := by
  have hT : (T.closeUp.mapColours F G).slices =
      (SlicedTangle.closeUp (a := (F a.1, a.2)) (T.mapColours F G)).slices := by
    simp only [SlicedTangle.closeUp, SlicedTangle.mapColours, SlicedTangle.comp,
      SlicedTangle.whiskerRight, ofGenerator, List.map_append, map_mapColours_whisker F G]
    rfl
  refine isotopicB_of_rowsValue_eq ((rowsValue_graph F G _ _ _).trans ?_)
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  refine (homMk_eq_of_slices hT).trans ?_
  have hm := (rowsValue_graph F G (X := .of (F a.1, a.2)) (Y := .of (F a.1, a.2)) rfl rfl T).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨c, b⟩ := a
  cases b
  · exact (closeUp_eq (F c, false) (T.mapColours F G) hm (value_nestedCup (F c))
      (value_cap_down (F c))).symm
  · exact (closeUp_eq (F c, true) (T.mapColours F G) hm rfl (value_cap_up (F c))).symm

end Graph

section Tangle

open FurtherTheory.RibbonTangles

attribute [local instance] graphBraided graphRigid

variable {κ : Type} (F : κ → C) {A : List (TangleEnd κ)} {X : FreeMonoidalCategory (C × Bool)}
  {w : List (Slice κ (NoCoupon κ))}

/-- **Closing the last strand of a word of slices is the partial trace of its ribbon tangle**, for
all words without coupons and both directions of the strand: the isotopy class of the ribbon tangle
of the closed word is the official right partial trace, in the ribbon category of ribbon graphs, of
the class of the ribbon tangle of the word. -/
theorem homMk_tangle_closeLast (hX : ends X = A.map (Prod.map F _root_.id)) (a : TangleEnd κ)
    (h : IsPath (A ++ [a]) w (A ++ [a])) :
    GraphCat.homMk (tangle F hX hX ⟨Canon.SlicedTangle.closeLast A a w, isPath_closeLast h⟩) =
      ModifiedTrace.rightPartialTrace (C := GraphCat C) graphTwist (V := X) (V' := X)
        (FreeMonoidalCategory.of (F a.1, a.2))
        (GraphCat.homMk (tangle F (ends_snoc F hX a) (ends_snoc F hX a) ⟨w, h⟩)) :=
  GraphCat.Hom.sound (isotopicB_graph_close F noBox hX a ⟨w, h⟩ _ rfl)

/-- Closing the last strand of a word of slices, if it is an upward one, gives up to isotopy the
official ribbon graph `RibbonDiagramB.closeLast` of its ribbon tangle. -/
theorem isotopicB_tangle_closeLast (hX : ends X = A.map (Prod.map F _root_.id)) (c : κ)
    (h : IsPath (A ++ [(c, true)]) w (A ++ [(c, true)])) :
    IsotopicB (tangle F hX hX ⟨Canon.SlicedTangle.closeLast A (c, true) w, isPath_closeLast h⟩)
      (RibbonDiagramB.closeLast (F c)
        (tangle F (ends_snoc F hX (c, true)) (ends_snoc F hX (c, true)) ⟨w, h⟩)) :=
  isotopicB_graph_close F noBox hX (c, true) ⟨w, h⟩ _ rfl

end Tangle

end Published2.Links.RibbonTangles
