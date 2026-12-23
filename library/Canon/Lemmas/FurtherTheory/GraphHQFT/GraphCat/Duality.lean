import Canon.FurtherTheory.GraphHQFT.GraphCat
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.Trace

/-!
# Duals of rows and closures of graphs

* `FurtherTheory.GraphHQFT.GraphCat.matesAgree`: the dual row is a dual on both sides in the
  category of coloured `G`-graphs, and both sides turn a graph upside down in the same way.
* `FurtherTheory.GraphHQFT.GraphDiagram.closure_comp_comm`: the closure of a graph does not depend
  on the place where it is cut.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

namespace GraphCat

/-- Every graph has a diagram. -/
theorem exists_homMk {X Y : GraphCat S} (f : X ⟶ Y) : ∃ T : GraphDiagram S X Y, homMk T = f :=
  Quotient.exists_rep f

/-- Diagrams give the same graph exactly when they are isotopic. -/
theorem homMk_eq_iff {X Y : GraphCat S} {f g : GraphDiagram S X Y} :
    homMk f = homMk g ↔ f.Isotopic g :=
  ⟨fun h => Quotient.exact (s := isotopy X Y) h, fun h => Quotient.sound (s := isotopy X Y) h⟩

/-- Cups and caps make the dual row a dual. -/
@[instance_reducible]
def pairing {X X' : GraphCat S} (h : dualRow X = X') : ExactPairing X X' where
  coevaluation' := homMk (.cup X X' h)
  evaluation' := homMk (.cap X X' h)
  coevaluation_evaluation' :=
    (homMk_eq_iff.2 (.cap_cup X X' h)).trans (homMk_eq_iff.2 (.strands_comp _ _))
  evaluation_coevaluation' :=
    (homMk_eq_iff.2 (.cup_cap X X' h)).trans (homMk_eq_iff.2 (.strands_comp _ _))

/-- **Both sides turn a graph upside down in the same way.** -/
theorem matesAgree {X X' Y Y' : GraphCat S} (hX : dualRow X = X') (hX' : dualRow X' = X)
    (hY : dualRow Y = Y') (hY' : dualRow Y' = Y) (f : X ⟶ Y) :
    @Pivotal.MatesAgree _ _ _ X X' Y Y' (pairing hX) (pairing hX') (pairing hY) (pairing hY')
      f := by
  let _ := pairing hX
  let _ := pairing hX'
  let _ := pairing hY
  let _ := pairing hY'
  obtain ⟨T, rfl⟩ := exists_homMk f
  obtain ⟨T', h⟩ := exists_homMk (Pivotal.rightMate X X' Y Y' (homMk T))
  have h₁ := Pivotal.coevaluation_rightMate X X' Y Y' (homMk T)
  rw [← h] at h₁
  have h₂ := homMk_eq_iff.2 (GraphDiagram.Isotopic.cup_slide hX hX' hY hY' T T'
    (homMk_eq_iff.1 h₁.symm))
  exact h.symm.trans (CenterInduction.eq_leftMate_of_coevaluation X X' Y Y' (homMk T) (homMk T')
    h₂.symm)

end GraphCat

/-- The closure of a graph does not depend on the place where it is cut. -/
theorem GraphDiagram.closure_comp_comm {X Y : Row S} (f : GraphDiagram S X Y)
    (g : GraphDiagram S Y X) : (f.comp g).closure.Isotopic (g.comp f).closure := by
  let _ := GraphCat.pairing (rfl : dualRow X = _)
  let _ := GraphCat.pairing (dualRow_dualRow X)
  let _ := GraphCat.pairing (rfl : dualRow Y = _)
  let _ := GraphCat.pairing (dualRow_dualRow Y)
  exact GraphCat.homMk_eq_iff.1 (Pivotal.leftTrace_cyclic _ _ _ _ (GraphCat.homMk f)
    (GraphCat.matesAgree rfl (dualRow_dualRow X) rfl (dualRow_dualRow Y) _) (GraphCat.homMk g))

end FurtherTheory.GraphHQFT

end
