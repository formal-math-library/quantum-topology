/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainTrace
import Canon.Lemmas.ShortProofs.SurgeryHQFT.KinkPresentation
import Canon.Lemmas.ShortProofs.SurgeryHQFT.KinkTrace
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Two drawings of the sphere

The sphere without graph is surgery on the empty link.  The closure of one negative crossing on two
strands is an unknot with blackboard framing `-1`, and surgery on it gives the sphere back.

## Main definitions

* `FurtherTheory.GraphHQFT.PlainPresentation.sphere`: the presentation by the empty link.
* `FurtherTheory.GraphHQFT.PlainPresentation.kink`: the presentation by the kink.

## Main results

* `FurtherTheory.GraphHQFT.endScalar_graphValue_sphere`, `endScalar_graphValue_kink`: their values
  for given colours of the link.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (mk_refl_eq_one spaceEmptyLink sphereTube sphereSurgery
  isSurgeryMap_sphereSurgery)
open FieldTheoryResults.SurgeryHQFT.KinkPresentation
open PivotalCategoryB (scalarDim scalarTrace)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The sphere without graph, with the constant map, is presented by the empty link. -/
def PlainPresentation.sphere :
    PlainPresentation φ (GGraph.ofXCobordism (SphereCobordism.xCobordism x)) where
  isUpright := ⟨fun r => r.elim0, fun c => c.elim0⟩
  components := 0
  link := spaceEmptyLink
  tube := sphereTube
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  map := ⟨_, rfl⟩
  viewed := .const _ x
  homotopy := .refl _
  viewed_high _ _ _ := rfl
  slots := 0
  word := []
  tracks e := e.elim (fun r => r.elim0) fun c => c.elim0
  page := []
  page_perm := .refl _
  degree e := e.elim (fun r => r.elim0) fun c => c.elim0
  degree_arc r := r.elim0
  label i := i.elim0
  row_eq := rfl
  wordRow_eq := rfl
  componentSlot c := c.elim0
  label_componentSlot c := c.elim0
  link_eq c := c.elim0
  framing_eq c := c.elim0
  slot r := r.elim0
  turns r := r.elim0
  slot_eq c := c.elim0
  slot_end c := c.elim0
  turns_pos r := r.elim0
  slot_ne r := r.elim0
  cover i := i.elim0
  coupon_eq c := c.elim0
  arc_eq r := r.elim0
  meridian i := i.elim0
  track_eq c := c.elim0

/-- The sphere without graph, presented by surgery on one component with framing `-1`, the closure
of one negative crossing on two strands. -/
def PlainPresentation.kink :
    PlainPresentation φ (GGraph.ofXCobordism (SphereCobordism.xCobordism x)) where
  isUpright := ⟨fun r => r.elim0, fun c => c.elim0⟩
  components := 1
  link := kinkLink
  tube := exists_surgeryMap.choose
  surgery := exists_surgeryMap.choose_spec.choose
  isSurgeryMap := exists_surgeryMap.choose_spec.choose_spec.2
  map := ⟨_, rfl⟩
  viewed := .const _ x
  homotopy := .refl _
  viewed_high _ _ _ := rfl
  slots := 2
  word := kinkWord
  tracks := Sum.rec (fun r => r.elim0) fun c => c.elim0
  page := [.inr (1, .inr 0), .inr (1, .inr 0)]
  page_perm := List.Perm.refl _
  degree := Sum.elim (fun r => r.elim0) fun _ => 1
  degree_arc r := r.elim0
  label _ := (1, .inr 0)
  row_eq := rfl
  wordRow_eq := by simp [wordRow, crossRow, pageLabels, strandDegree]
  componentSlot := ![0]
  label_componentSlot c := by rw [Subsingleton.elim c 0]
  link_eq := kinkLink_apply
  framing_eq c := by
    have h : ReshetikhinTuraev.linkingMatrix kinkWord = Matrix.of fun _ _ => -1 := by decide
    rw [Subsingleton.elim c 0, exists_surgeryMap.choose_spec.choose_spec.1, h]
    rfl
  slot r := r.elim0
  turns r := r.elim0
  slot_eq c := c.elim0
  slot_end c := c.elim0
  turns_pos r := r.elim0
  slot_ne r := r.elim0
  cover i := Or.inr ⟨0, by
    obtain ⟨c, hc, -⟩ := existsUnique_sameCycle i
    rwa [Subsingleton.elim c 0] at hc⟩
  coupon_eq c := c.elim0
  arc_eq r := r.elim0
  meridian i := ⟨Path.refl x, fun s => ⟨fun h => (RibbonGraph.support_empty _).subset h, rfl⟩,
    by simp [mk_refl_eq_one, strandDegree]⟩
  track_eq c := c.elim0

/-- The kink has framing `-1`. -/
theorem sphereLinkingNumber_kink (c : Fin (PlainPresentation.kink φ (x := x)).components) :
    ((PlainPresentation.kink φ (x := x)).tube.corePair c).sphereLinkingNumber 0 1 = -1 := by
  have h : ReshetikhinTuraev.linkingMatrix kinkWord = Matrix.of fun _ _ => -1 := by decide
  exact ((PlainPresentation.kink φ).framing_eq c).trans (congrFun (congrFun h _) _)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- In a graded category with a representative set the unit object has dimension one. -/
theorem scalarDim_unit_of_isRepresentativeSet {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) : scalarDim k (𝟙_ C) = 1 := by
  obtain ⟨i, h⟩ := hJ.unit_mem
  have hi := hJ.end_scalar 1 i
  rw [h] at hi
  rw [scalarDim, PivotalCategoryB.dim_unit, endScalar_id k (id_ne_zero_of_bijective_algebraMap hi)]

/-- The value of the empty drawing is the dimension of the unit object. -/
theorem endScalar_graphValue_sphere
    (V : Fin (PlainPresentation.sphere φ (x := x)).components → C) (hS hV) :
    endScalar k ((PlainPresentation.sphere φ).toSurgeryPresentation.graphValue
      (P := ColouredXGraph.ofXCobordism S φ (SphereCobordism.xCobordism x))
        (PlainPresentation.sphere φ).drawing V hS hV) = scalarDim k (𝟙_ C) := by
  refine ((PlainPresentation.sphere φ).endScalar_graphValue
    (P := ColouredXGraph.ofXCobordism S φ (SphereCobordism.xCobordism x)) hS hV).trans ?_
  change scalarTrace k (𝟙 (𝟙_ C) ≫ eqToHom rfl ≫ 𝟙 (𝟙_ C)) = _
  rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  rfl

/-- The value of the kink is the trace of the inverse self-braiding of its colour. -/
theorem endScalar_graphValue_kink
    (V : Fin (PlainPresentation.kink φ (x := x)).components → C) (hS hV)
    (h : S.grading.component 1 (V (0 : Fin 1))) :
    endScalar k ((PlainPresentation.kink φ).toSurgeryPresentation.graphValue
      (P := ColouredXGraph.ofXCobordism S φ (SphereCobordism.xCobordism x))
        (PlainPresentation.kink φ).drawing V hS hV) =
      scalarTrace k (S.trivialBraiding (V (0 : Fin 1)) h (V (0 : Fin 1))).inv :=
  ((PlainPresentation.kink φ).endScalar_graphValue
    (P := ColouredXGraph.ofXCobordism S φ (SphereCobordism.xCobordism x)) hS hV).trans
      (FieldTheoryResults.SurgeryHQFT.couponBraidTrace_negKink
        ((ColouredXGraph.ofXCobordism S φ _).plainColour (PlainPresentation.kink φ).tracks V)
        (PlainPresentation.kink φ).degree _ _ _ _ _ (Sum.inr (0 : Fin 1)) rfl h _)

end FurtherTheory.GraphHQFT

end
