/-
The cut of two strands of opposite directions as a diagram.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.RingCut
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Arcs
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# The cut of two strands

The planar cap of two strands of opposite directions in the lowest quarter of the cube under the
planar cup of the same two strands in the highest quarter is a diagram between their rows, with
the middle half empty. Its value is the evaluation of the twisted pairing followed by the
coevaluation, the value to which a Kirby ring cuts the strands.

## Main results

* `LatticeConjectures.Skein.exists_cutDiagram`: the diagram, with its figure and its value.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB TensorCat
open Autonomous Autonomous.WordCat

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The cut diagram**: the planar cap of a strand up and a strand down of one colour in the
lowest quarter of the cube and their planar cup in the highest quarter. -/
theorem exists_cutDiagram (hθ : IsRibbon θ) (a : C) :
    let X : FreeMonoidalCategory (C × Bool) :=
      (FreeMonoidalCategory.of (a, true)).tensor (FreeMonoidalCategory.of (a, false))
    ∃ D : Diagram (boundary X) (boundary X),
      D.figure =
        ((arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward false) a).map (squeeze false)).map
            (squeeze false) ⊔
          ((arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) a).map (squeeze true)).map
            (squeeze true) ∧
      ∀ hX : (boundary X).IsCentred, D.presentedVal hθ hX hX =
        (rowEval X).hom ≫ ((@ExactPairing.evaluation C _ _ (aᘁ : C) a (twistedPairing θ a)) ≫
          η_ a (aᘁ : C)) ≫ (rowEval X).inv := by
  intro X
  have hpts : ∀ d : Bool, (boundary X).pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), a, d == d),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), a, !d == d)} := by
    intro d
    rw [iUnion_const]
    ext z
    simp only [X, boundary]
    rw [Boundary.mem_tensor_pts_iff]
    cases d <;> simp [point]
  let capD : Diagram (boundary X)
      (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :=
    Diagram.centreArc false false a _ _ rfl (hpts false)
  let cupD : Diagram (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (boundary X) :=
    Diagram.centreArc true true a _ _ rfl (hpts true)
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.id (C := C) FreeMonoidalCategory.unit)
  obtain ⟨F, hF⟩ := Diagram.exists_isStack capD E
  obtain ⟨G, hG⟩ := Diagram.exists_isStack E cupD
  obtain ⟨H, hH⟩ := Diagram.exists_isStack F G
  have hE0 : E.figure = (∅, ∅) := hE.trans figure_id_unit
  refine ⟨H, ?_, fun hX => ?_⟩
  · have e : H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) :=
      Prod.ext hH.1 hH.2
    have eF : F.figure = capD.figure.map (squeeze false) ⊔ E.figure.map (squeeze true) :=
      Prod.ext hF.1 hF.2
    have eG : G.figure = E.figure.map (squeeze false) ⊔ cupD.figure.map (squeeze true) :=
      Prod.ext hG.1 hG.2
    have hbot : ∀ top, E.figure.map (squeeze top) = ⊥ := fun top =>
      Prod.ext (by simp [hE0, Figure.map]) (by simp [hE0, Figure.map])
    rw [e, eF, eG, hbot, hbot, sup_bot_eq, bot_sup_eq]
    have e1 : capD.figure = arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward false) a :=
      (figure_arcsDiagram false le_rfl (fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ)))
        (fun _ => (1, 0))
        _ _ _ _ (fun _ => a) (fun _ => false) (boundary X) (boundary FreeMonoidalCategory.unit) rfl
        (hpts false)).trans iSup_const
    have e2 : cupD.figure = arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) a :=
      (figure_arcsDiagram true le_rfl (fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ)))
        (fun _ => (1, 0))
        _ _ _ _ (fun _ => a) (fun _ => true) (boundary FreeMonoidalCategory.unit) (boundary X) rfl
        (hpts true)).trans iSup_const
    rw [← e1, ← e2]
  · have h1 : (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).IsCentred :=
      isCentred_boundary _
    have ecap : capD.presentedVal hθ hX h1 = _ :=
      Diagram.presentedVal_centreArc false false a (boundary X) _ rfl (hpts false) hθ hX h1
    have ecup : cupD.presentedVal hθ h1 hX = _ :=
      Diagram.presentedVal_centreArc true true a _ (boundary X) rfl (hpts true) hθ h1 hX
    have eid : E.presentedVal hθ h1 h1 = 𝟙 _ := by
      refine (hasValue_presentedVal hθ _ E hE).trans ?_
      rw [eval_id, Category.id_comp, Iso.hom_inv_id]
    rw [hH.presentedVal_eq hθ hX h1 hX, hF.presentedVal_eq hθ hX h1 h1,
      hG.presentedVal_eq hθ h1 h1 hX, eid, Category.comp_id, Category.id_comp, ecap, ecup,
      if_pos rfl, if_neg Bool.false_ne_true,
      evalObjIso_conj_boundary (fun vb vt =>
        (TangleB.RibbonCat.genClass (Gen.cap (S := TangleB.RibbonCat.sig) false)).cval hθ vb vt),
      evalObjIso_conj_boundary (fun vb vt =>
        (TangleB.RibbonCat.genClass (Gen.cup (S := TangleB.RibbonCat.sig) true)).cval hθ vb vt)]
    have ec : (TangleB.RibbonCat.genClass (Gen.cap (S := TangleB.RibbonCat.sig) false)).cval hθ
        (ends X) (ends (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) = _ :=
      TangleB.FramedHom.cval_cap hθ false a
    have eu : (TangleB.RibbonCat.genClass (Gen.cup (S := TangleB.RibbonCat.sig) true)).cval hθ
        (ends (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) (ends X) = _ :=
      TangleB.FramedHom.cval_cup hθ true a
    rw [ec, eu]
    have er : rowListIso X = whiskerLeftIso a (ρ_ (aᘁ : C)).symm := by
      ext
      change ((𝟙 a ⊗ₘ 𝟙 (aᘁ : C)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        𝟙 _ ≫ a ◁ ((ρ_ (aᘁ : C)).inv ≫ (aᘁ : C) ◁ 𝟙 (𝟙_ C)) = a ◁ (ρ_ (aᘁ : C)).inv
      simp
    have e0 : rowListIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) =
        Iso.refl (𝟙_ C) := by
      ext
      change 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp
    rw [er, e0]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    change a ◁ (ρ_ (aᘁ : C)).inv ≫ ((a ◁ (ρ_ (aᘁ : C)).hom ≫
        @ExactPairing.evaluation C _ _ (aᘁ : C) a (twistedPairing θ a)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      ((η_ a (aᘁ : C) ≫ a ◁ (ρ_ (aᘁ : C)).inv) ≫ a ◁ (ρ_ (aᘁ : C)).hom) ≫ (rowEval X).inv = _
    simp only [whiskerLeft_rightUnitor_inv, whiskerLeft_rightUnitor, Category.assoc,
      Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.id_comp,
      Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm

end LatticeConjectures.Skein
