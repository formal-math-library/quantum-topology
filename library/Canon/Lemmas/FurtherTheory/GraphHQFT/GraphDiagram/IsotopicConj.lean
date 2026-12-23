import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.ConjConj

/-!
# Conjugation of isotopic coloured `G`-graphs

* `FurtherTheory.GraphHQFT.GraphDiagram.Isotopic.conj`: the conjugates of isotopic graphs are
  isotopic.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C]

/-- A graph slides behind a row into its conjugate, whatever the names of the rows. -/
theorem isotopic_crossing_naturality_right (X : Row S) {Y Y' Z Z' : Row S} (f : GraphDiagram S Y Y')
    (h : (moveRow S (rowDegree X)).obj Y = Z) (h' : (moveRow S (rowDegree X)).obj Y' = Z')
    (t : GraphDiagram S Z Z') (ht : HEq (f.conj (rowDegree X)) t) :
    (((id X).tensor f).comp (.crossing X Y' Z' h')).Isotopic
      ((GraphDiagram.crossing X Y Z h).comp (t.tensor (id X))) := by
  subst h h'
  rw [← eq_of_heq ht]
  exact .crossing_naturality_right X f

/-- Conjugation by two names of one element. -/
theorem conj_congr {g g' : G} (h : g = g') {X Y : Row S} (f : GraphDiagram S X Y) :
    HEq (f.conj g) (f.conj g') := by
  subst h
  rfl

/-- **The conjugates of isotopic graphs are isotopic.** -/
theorem Isotopic.conj (g : G) {X Y : Row S} {f f' : GraphDiagram S X Y} (h : f.Isotopic f') :
    (f.conj g).Isotopic (f'.conj g) := by
  induction h with
  | refl f => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact .tensor_comp _ _ _ _
  | strands_comp s t =>
    change (GraphDiagram.strands ((moveRow S g).map (s ≫ t))).Isotopic _
    rw [Functor.map_comp]
    exact .strands_comp _ _
  | strands_tensor s t =>
    induction s using Quotient.inductionOn
    induction t using Quotient.inductionOn
    exact .strands_tensor _ _
  | associator f g h => exact .associator _ _ _
  | leftUnitor f => exact .leftUnitor _
  | rightUnitor f => exact .rightUnitor _
  | coupon_strands s f t =>
    have h := Isotopic.coupon_strands ((moveRow S g).map s)
      ((moveIso g _).hom ≫ (S.action.F g).map f ≫ (moveIso g _).inv) ((moveRow S g).map t)
    have e : (rowFunctor S).map ((moveRow S g).map s) ≫
        ((moveIso g _).hom ≫ (S.action.F g).map f ≫ (moveIso g _).inv) ≫
          (rowFunctor S).map ((moveRow S g).map t) = (moveIso g _).hom ≫
        (S.action.F g).map ((rowFunctor S).map s ≫ f ≫ (rowFunctor S).map t) ≫
          (moveIso g _).inv := by
      rw [← cancel_mono (moveIso g _).hom]
      simp only [Category.assoc]
      rw [moveIso_naturality, reassoc_of% moveIso_naturality]
      simp
    rw [e] at h
    exact h
  | crossing_inv X Y Y' h => exact .crossing_inv _ _ _ _
  | inv_crossing X Y Y' h => exact .inv_crossing _ _ _ _
  | crossing_tensor X Y Y' Z Z' h h' => exact .crossing_tensor _ _ _ _ _ _ _
  | tensor_crossing X X' Y Y' Y'' h' h h'' => exact .tensor_crossing _ _ _ _ _ _ _ _
  | crossing_naturality_left f hf Y Y' h h' =>
    exact .crossing_naturality_left _ ((rowDegree_moveRow g _).trans
      ((congrArg (g * · * g⁻¹) hf).trans (rowDegree_moveRow g _).symm)) _ _ _ _
  | crossing_naturality_right X f =>
    refine isotopic_crossing_naturality_right _ _ _ _ _ ((conj_conj _ g f).trans
      ((conj_congr ?_ f).trans (conj_conj g _ f).symm))
    exact (congrArg (· * g) (rowDegree_moveRow g X)).trans (inv_mul_cancel_right _ _)
  | cup_cap X X' h => exact .cup_cap _ _ _
  | cap_cup X X' h => exact .cap_cup _ _ _
  | cup_unit => exact .cup_unit
  | cup_tensor X X' Y Y' h h' => exact .cup_tensor _ _ _ _ _ _
  | cup_slide hX hX' hY hY' _ _ _ ih => exact .cup_slide _ _ _ _ _ _ ih
  | turn_curl V W h =>
    refine .turn_curl (V.move g) (W.move g) ?_
    rw [V.degree_move, Colour.move_move, inv_mul_cancel_right, ← Colour.move_move, h]

end FurtherTheory.GraphHQFT.GraphDiagram

end
