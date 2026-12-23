import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedComposite
import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedExtension
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushNodes

/-!
# Composites of relative determinants of runs pull back to composites

Along a morphism of chains on discs the extensions of the relative determinants of the two parts
of a split run to the disc of their union pull back to extensions, and the pullback of their
composite is the composite of the pullbacks.

## Main results

* `LanglandsTheory.isRunComposite_of_isRunPushed`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet HopfAlgebra
open LanglandsTheory.RunMul

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

set_option maxHeartbeats 800000 in -- relative determinants on six discs of two chains
/-- **Composites pull back to composites.** -/
theorem isRunComposite_of_isRunPushed {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ : P.RunDet D₁} {a₂ : P.RunDet D₂} {a₃ : P.RunDet D₃}
    {b₁ : Q.RunDet E₁} {b₂ : Q.RunDet E₂} {b₃ : Q.RunDet E₃}
    (p₁ : ChainPoint.IsRunPushed f h₁ a₁ b₁) (p₂ : ChainPoint.IsRunPushed f h₂ a₂ b₂)
    (p₃ : ChainPoint.IsRunPushed f h₃ a₃ b₃) (hc : P.IsRunComposite h a₁ a₂ a₃) :
    Q.IsRunComposite h' b₁ b₂ b₃ := by
  rw [isRunComposite_iff_family hH] at hc ⊢
  rw [isRunPushed_iff_family hH] at p₁ p₂ p₃
  obtain ⟨η₁, η₂, x₁, x₂, hc⟩ := hc
  let _ := f.map.hom.toRingHom.toAlgebra
  have hmid : h.middle.around D₃.labels ≤ (h'.middle.around E₃.labels).lift f.operation :=
    middle_le_lift h₁ h₃ h h'
  have N₁ := isParamChange_pushSections hH f (L := D₁.labels) (L' := E₁.labels)
    (m := D₁.before) (m' := D₁.after) (n := E₁.before) (n' := E₁.after) (labels_eq_image h₁)
    D₁.agreesOff_before_after E₁.agreesOff_before_after h₁.before_le_lift h₁.after_le_lift
  have N₂ := isParamChange_pushSections hH f (L := D₂.labels) (L' := E₂.labels)
    (m := D₂.before) (m' := D₂.after) (n := E₂.before) (n' := E₂.after) (labels_eq_image h₂)
    D₂.agreesOff_before_after E₂.agreesOff_before_after h₂.before_le_lift h₂.after_le_lift
  have H₀₁ := isParamChange_pushSections hH f (L := D₃.labels) (L' := E₃.labels)
    (m := D₃.before) (m' := h.middle) (n := E₃.before) (n' := h'.middle) (labels_eq_image h₃)
    h.agreesOff_before_middle h'.agreesOff_before_middle h₃.before_le_lift hmid
  have H₁₂ := isParamChange_pushSections hH f (L := D₃.labels) (L' := E₃.labels)
    (m := h.middle) (m' := D₃.after) (n := h'.middle) (n' := E₃.after) (labels_eq_image h₃)
    h.agreesOff_middle_after h'.agreesOff_middle_after hmid h₃.after_le_lift
  have H₀₂ := isParamChange_pushSections hH f (L := D₃.labels) (L' := E₃.labels)
    (m := D₃.before) (m' := D₃.after) (n := E₃.before) (n' := E₃.after) (labels_eq_image h₃)
    D₃.agreesOff_before_after E₃.agreesOff_before_after h₃.before_le_lift h₃.after_le_lift
  have hη₁ := exists_pushed_extension (ω := ⟨_, isCompatible_family hH P a₁⟩)
    (ω' := ⟨_, isCompatible_family hH Q b₁⟩) N₁ H₀₁
    (isStageRestriction_sectionsRestrict hH P h.labels_left h.agreesOff_before_middle
      D₁.agreesOff_before_after h.before_le_left h.middle_le_left
      fun _ ha _ hj => mem_labels_left h ha hj)
    (isStageRestriction_sectionsRestrict hH Q h'.labels_left h'.agreesOff_before_middle
      E₁.agreesOff_before_after h'.before_le_left h'.middle_le_left
      fun _ ha _ hj => mem_labels_left h' ha hj)
    (sectionsRestrict_pushSections f _ _ _ _ _ _) (sectionsRestrict_pushSections f _ _ _ _ _ _)
    (sectionsRestrict_smul Q _ _) (sectionsRestrict_smul Q _ _) p₁ x₁
  obtain ⟨η₁', q₁, y₁⟩ := hη₁
  have hη₂ := exists_pushed_extension (ω := ⟨_, isCompatible_family hH P a₂⟩)
    (ω' := ⟨_, isCompatible_family hH Q b₂⟩) N₂ H₁₂
    (isStageRestriction_sectionsRestrict hH P h.labels_right h.agreesOff_middle_after
      D₂.agreesOff_before_after h.middle_le_right h.after_le_right
      fun _ ha _ hj => mem_labels_right h ha hj)
    (isStageRestriction_sectionsRestrict hH Q h'.labels_right h'.agreesOff_middle_after
      E₂.agreesOff_before_after h'.middle_le_right h'.after_le_right
      fun _ ha _ hj => mem_labels_right h' ha hj)
    (sectionsRestrict_pushSections f _ _ _ _ _ _) (sectionsRestrict_pushSections f _ _ _ _ _ _)
    (sectionsRestrict_smul Q _ _) (sectionsRestrict_smul Q _ _) p₂ x₂
  obtain ⟨η₂', q₂, y₂⟩ := hη₂
  refine ⟨η₁', η₂', y₁, y₂, ?_⟩
  have C := isComposable_agreeing hH P h.agreesOff_before_middle h.agreesOff_middle_after
    D₃.agreesOff_before_after
  have hs₁ := exists_isStage_agreeing hH P h.agreesOff_before_middle
  obtain ⟨e₁, hs₁⟩ := hs₁
  have hs₂ := exists_isStage_agreeing hH P h.agreesOff_middle_after
  obtain ⟨e₂, hs₂⟩ := hs₂
  have hs₃ := exists_isStage_agreeing hH P D₃.agreesOff_before_after
  obtain ⟨e₃, hs₃⟩ := hs₃
  have hT := C.exists_matched_stages ⟨(_, _), (hs₁ e₁ le_rfl).1⟩ ⟨(_, _), (hs₂ e₂ le_rfl).1⟩
    ⟨(_, _), (hs₃ e₃ le_rfl).1⟩
  obtain ⟨k, T₁, T₂, T₃, ⟨hT₁, hT₂, hT₃⟩, -, ea, eb, ec⟩ := hT
  have hex := (isComposable_agreeing hH Q h'.agreesOff_before_middle h'.agreesOff_middle_after
    E₃.agreesOff_before_after).exists_compositeMap
  obtain ⟨c, hc'⟩ := hex
  exact isComposite_of_isPushedBy (η₀₂ := ⟨_, isCompatible_family hH P a₃⟩)
    (η₀₂' := ⟨_, isCompatible_family hH Q b₃⟩) H₀₁ H₁₂ H₀₂ (s₀₁ := ⟨(T₁, k), hT₁⟩) (s₁₂ := ⟨(T₂, k), hT₂⟩)
    (s₀₂ := ⟨(T₃, k), hT₃⟩) rfl rfl ea eb ec q₁ q₂ p₃ hc ⟨c η₁' η₂', (hc' _ _ _).2 rfl⟩

end LanglandsTheory
