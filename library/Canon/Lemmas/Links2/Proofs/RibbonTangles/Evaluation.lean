/-
The evaluation of sliced diagrams and the official graphical calculus of a ribbon category.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links2.Proofs.RibbonTangles.Isotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours
import Canon.TensorCat.TangleCalculus

/-!
# The evaluation of tangles is the graphical calculus

The proofs evaluate a sliced diagram without coupons, coloured by objects of a ribbon category, with
the functor `Canon.SlicedTangle.tangleEvaluation`.  The official functor of Reshetikhin and Turaev
is `TensorCat.RibbonStructure.tangleCalculus`, on the category of coloured ribbon graphs.  Sliced
diagrams are drawn in that category by a functor, and after it the two evaluations are isomorphic.

## Main definitions and results

* `Published2.Links.RibbonTangles.drawing`: the functor that draws sliced diagrams as official
  ribbon graphs.
* `Published2.Links.RibbonTangles.tangleEvaluationIso`: the isomorphism of the two evaluations.
-/

universe w' w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.RibbonTangles

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Canon.RenormalizedInvariant (couponColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two morphisms between equal objects, one after the other. -/
private theorem eqToHom_comp_glue {D : Type*} [Category D] {A A' B B' E E' : D} (hA : A = A')
    (hB : B' = B) (hB' : B = B') (hE : E' = E) (m : A' ⟶ B') (n : B' ⟶ E') :
    (eqToHom hA ≫ m ≫ eqToHom hB) ≫ eqToHom hB' ≫ n ≫ eqToHom hE =
      eqToHom hA ≫ (m ≫ n) ≫ eqToHom hE := by
  subst hA hB hE
  simp

/-- A morphism between equal objects, read in two ways. -/
private theorem eqToHom_comp_eq {D : Type*} [Category D] {E P L E' P' L' O : D} (a : E = P)
    (b : P' = E') (c : E' = L') (a' : E = L) (p : L = P) (q : P' = L') (m : P ⟶ P')
    (n : L' ⟶ O) :
    (eqToHom a ≫ m ≫ eqToHom b) ≫ eqToHom c ≫ n =
      eqToHom a' ≫ (eqToHom p ≫ m ≫ eqToHom q) ≫ n := by
  subst a b p q
  simp

section Drawing

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'} (F : κ → C)
  (G : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    BracketedColour C (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)))

/-- **Sliced diagrams drawn as official ribbon graphs**, as a functor: a line of ends becomes the
row of its ends, bracketed to the right, and the class of a sliced diagram becomes the class of its
official ribbon graph. -/
def drawing : DiagramCategory κ Coupon ⥤ GraphCat C where
  obj A := nest (A.ends.map (Prod.map F _root_.id))
  map := Quotient.lift (fun T => GraphCat.homMk (graph F G (ends_nest _) (ends_nest _) T))
    fun _ _ h => GraphCat.Hom.sound (isotopicB_graph F G _ _ h)
  map_id A := GraphCat.Hom.sound (isotopicB_of_rowsValue_eq ((rowsValue_graph F G _ _ _).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))))
  map_comp {A B D} f g := by
    induction f using hom_ind with | h d => ?_
    induction g using hom_ind with | h e => ?_
    refine GraphCat.Hom.sound (isotopicB_of_rowsValue_eq ((rowsValue_graph F G _ _ _).trans ?_))
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (rowsValue_graph F G _ _ _)
      (rowsValue_graph F G _ _ _)).symm
    have h : homMk (X := ⟨A.ends.map (Prod.map F _root_.id)⟩)
        (Y := ⟨D.ends.map (Prod.map F _root_.id)⟩) ((d.comp e).mapColours F G) =
        homMk (X := ⟨A.ends.map (Prod.map F _root_.id)⟩) (d.mapColours F G) ≫
          homMk (Y := ⟨D.ends.map (Prod.map F _root_.id)⟩) (e.mapColours F G) :=
      homMk_eq_of_slices List.map_append
    exact (congrArg (_ ≫ · ≫ _) h).trans (eqToHom_comp_glue _ _ _ _ _ _).symm

end Drawing

section Value

/-- The line of a row consists of its ends. -/
theorem line_eq {X : FreeMonoidalCategory (C × Bool)} {s : List (TangleEnd C)} (h : ends X = s) :
    line X = ⟨s⟩ :=
  DiagramCategory.ext ((ends_line X).trans h)

variable [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- Read as a sliced diagram with morphisms as coupons, the ribbon tangle of a sliced diagram is
that diagram in the new colours. -/
theorem sliced_tangle {s t : List (TangleEnd κ)} {X Y : FreeMonoidalCategory (C × Bool)}
    (hX : ends X = s.map (Prod.map F _root_.id)) (hY : ends Y = t.map (Prod.map F _root_.id))
    (T : SlicedTangle κ (NoCoupon κ) s t) :
    sliced (tangle F hX hY T) = eqToHom (line_eq hX) ≫
      homMk (X := ⟨s.map (Prod.map F _root_.id)⟩) (Y := ⟨t.map (Prod.map F _root_.id)⟩)
        (T.mapColours F noBox) ≫ eqToHom (line_eq hY).symm := by
  rw [← value_forgetReading]
  refine (value_conj (K := CouponColour C) (fun {_ _} box => forgetBox box) (toNest hX).hom
    (toNest hY).inv _ _ (lineRow_eq hX) (lineRow_eq hY) (lineRow_eq (ends_nest _))
    (lineRow_eq (ends_nest _)) (value_rowsExpression _ _ (T.mapColours F noBox).isPath)).trans ?_
  refine congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (homMk_eq_of_slices ?_)
  refine (List.map_map ..).trans (List.map_congr_left fun x _ => ?_)
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => rfl

/-- The evaluation of a diagram without coupons in the colours `F` is that of the diagram whose
colours are the objects. -/
theorem tangleEvaluation_map_eq {s t : List (TangleEnd κ)} (T : SlicedTangle κ (NoCoupon κ) s t) :
    (tangleEvaluation F).map (homMk (X := ⟨s⟩) (Y := ⟨t⟩) T) =
      eqToHom (endsObject_map_comp (_root_.id : C → C) F s).symm ≫
        evalFunctor.map (homMk (X := ⟨s.map (Prod.map F _root_.id)⟩)
          (Y := ⟨t.map (Prod.map F _root_.id)⟩) (T.mapColours F noBox)) ≫
        eqToHom (endsObject_map_comp (_root_.id : C → C) F t) := by
  refine Eq.trans ?_ (evalPath_mapColours (_root_.id : C → C) F couponColour noBox T.isPath)
  have h : noCouponMap F = pullCoupon (_root_.id : C → C) F couponColour noBox := by
    funext s t box
    exact box.elim
  exact congrArg (fun G => evalPath F G T.slices T.isPath) h

/-- The object of a line of ends is that of the line of its row. -/
theorem endsObject_eq (s : List (TangleEnd κ)) :
    endsObject F s = evalFunctor.obj (line (nest (s.map (Prod.map F _root_.id)))) :=
  (endsObject_map_comp (_root_.id : C → C) F s).symm.trans
    (congrArg evalFunctor.obj (line_nest (s.map (Prod.map F _root_.id))).symm)

/-- The object of a line of ends is isomorphic to the official object of its row, by associators and
unitors. -/
def endsIso (s : List (TangleEnd κ)) :
    endsObject F s ≅ RibbonDiagramB.obj (nest (s.map (Prod.map F _root_.id))) :=
  eqToIso (endsObject_eq F s) ≪≫ lineIso _

variable (C) in
/-- A ribbon category of the proofs as an official one: the ribbon structure is its twist. -/
abbrev ribbonStructure : TensorCat.RibbonStructure C :=
  ⟨TensorCat.otherTwist C, TensorCat.isRibbon_otherTwist C⟩

/-- **The evaluation of tangles of the proofs is the official graphical calculus.**  For every
ribbon category and every colouring `F` of the strands by its objects, the evaluation of sliced
diagrams without coupons is isomorphic to the functor that draws them as official ribbon graphs
followed by the functor of Reshetikhin and Turaev.  The isomorphism only moves brackets and units in
the tensor products of the objects of the ends. -/
def tangleEvaluationIso :
    tangleEvaluation F ≅ drawing F noBox ⋙ (ribbonStructure C).tangleCalculus :=
  NatIso.ofComponents (fun A => endsIso F A.ends) fun {A B} f => by
    induction f using hom_ind with | h T => ?_
    have h := evaluation_map_sliced (TensorCat.otherTwist C) (fun _ => rfl)
      (tangle F (ends_nest (A.ends.map (Prod.map F _root_.id)))
        (ends_nest (B.ends.map (Prod.map F _root_.id))) T)
    rw [sliced_tangle, evalFunctor.map_comp, evalFunctor.map_comp, eqToHom_map, eqToHom_map] at h
    refine (congrArg (· ≫ _) (tangleEvaluation_map_eq F T)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (eqToHom_comp_eq _ _ (endsObject_eq F B.ends) (endsObject_eq F A.ends) _ _ _ _).trans
      (congrArg (_ ≫ ·) h)

/-- The morphism that the proofs give to a sliced diagram without coupons is the official value of
its ribbon tangle, up to the brackets of the tensor products of the objects of the ends. -/
theorem tangleEvaluation_map_comp {s t : List (TangleEnd κ)}
    (T : SlicedTangle κ (NoCoupon κ) s t) :
    (tangleEvaluation F).map (homMk (X := ⟨s⟩) (Y := ⟨t⟩) T) ≫ (endsIso F t).hom =
      (endsIso F s).hom ≫
        RibbonDiagramB.eval (TensorCat.otherTwist C) (tangle F (ends_nest _) (ends_nest _) T) :=
  (tangleEvaluationIso F).hom.naturality (homMk (X := ⟨s⟩) (Y := ⟨t⟩) T)

end Value

end Published2.Links.RibbonTangles
