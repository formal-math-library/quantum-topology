import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionComposite

/-!
# Composites of the relative determinants of three runs associate

For a run split into three, the four bundles between the parts give four lattices on the disc of
the whole.  The relative determinants of the parts, carried there, do not depend on the disc
through which they pass, and their composites do not depend on the bracketing, as the isomorphisms
`γ₁₂₃` of relative determinants of lattices.

## Main results

* `LanglandsTheory.RunMul.isRunComposite_assoc`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.FactorisationOperation
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet HopfAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunMul

section Nodes

variable {ρ : FactorisationOperation.{w}} {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet ρ}
  (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂) (h : RootSet.IsSplit D₁₂ D₃ D)
  (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃) (h' : RootSet.IsSplit D₁ D₂₃ D)

include h in
/-- On the whole disc, the node after the first run restricts to that in the first two. -/
theorem middle_le_middle_left : h'.middle.around D.labels ≤ h₁₂.middle.around D₁₂.labels :=
  ⟨h.labels_left, fun _ hj => hj.elim, fun _ ha _ hj hn => absurd
    (or_congr (h.isBefore_left.mem_iff D₁₂.isBefore_before hj hn) Iff.rfl) ha⟩

include h₁₂ in
/-- The node after the first two runs holds that after the first and the second run. -/
theorem mem_middle_iff (a : Fin ρ.src.index.card) :
    a ∈ h.middle.inputs ↔ a ∈ h'.middle.inputs ∨ a ∈ D₂.carrier :=
  (or_congr_right (Set.ext_iff.1 h₁₂.union_eq a).symm).trans or_assoc.symm

include h₁₂ h' in
/-- On the whole disc, the node after the first two runs restricts to that in the last two. -/
theorem middle_le_middle_right : h.middle.around D.labels ≤ h₂₃.middle.around D₂₃.labels :=
  ⟨h'.labels_right, fun _ hj => hj.elim, fun a ha _ hj hn => absurd ((mem_middle_iff h₁₂ h h' a).trans
    (or_congr (h'.isBefore_right.mem_iff D₂₃.isBefore_before hj hn) Iff.rfl)) ha⟩

include h₁₂ in
/-- The nodes after the first and after the first two runs differ in the second run alone. -/
theorem mem_carrier_of_middle {a : Fin ρ.src.index.card}
    (ha : ¬ (a ∈ h'.middle.inputs ↔ a ∈ h.middle.inputs)) : a ∈ D₂.carrier :=
  by_contra fun h₂ => ha ⟨fun hm => (mem_middle_iff h₁₂ h h' a).2 (Or.inl hm),
    fun hm => ((mem_middle_iff h₁₂ h h' a).1 hm).resolve_right h₂⟩

include h₁₂ in
/-- The nodes after the first and after the first two runs agree off the labels of the whole. -/
theorem agreesOff_middles : ChainNode.AgreesOff h'.middle h.middle D.labels := fun a ha _ hj _ =>
  ⟨a, h.subset_left (h₁₂.subset_right (mem_carrier_of_middle h₁₂ h h' ha)), hj⟩

end Nodes

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Restricting sections twice is restricting them at once. -/
theorem sectionsRestrict_comp (A : ChainPoint.{u, w} X (hopfGroup k H))
    {L L' L'' : Set (Label A.operation)} {n n' n'' : ChainNode A.operation}
    (hL : L' ⊆ L) (hL' : L'' ⊆ L') (e : n.around L ≤ n'.around L')
    (e' : n'.around L' ≤ n''.around L'') (v : A.SectionsOn L n) :
    A.sectionsRestrict (hL'.trans hL) (e.trans e') v =
      A.sectionsRestrict hL' e' (A.sectionsRestrict hL e v) :=
  (DiscSections.pullback_pullback (f := A.discOnHom hL) (g := A.discOnHom hL')
    (h := A.discOnHom (hL'.trans hL)) (A.restrict e) (A.restrict e') (A.restrict (e.trans e'))
    (A.restrict_trans _ _) v).symm

include hH in
set_option linter.unusedSectionVars false in -- its traversal of this proof takes many minutes
/-- Composites of three runs associate at the stages of one rank. -/
private theorem isFamilyComposite_assoc (P : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D)
    {a₁ : rankedDetLine P.algebra (P.graphsSumIdeal D₁.labels) (P.agreeing D₁.agreesOff_before_after)}
    {a₂ : rankedDetLine P.algebra (P.graphsSumIdeal D₂.labels) (P.agreeing D₂.agreesOff_before_after)}
    {a₃ : rankedDetLine P.algebra (P.graphsSumIdeal D₃.labels) (P.agreeing D₃.agreesOff_before_after)}
    {a₁₂ : rankedDetLine P.algebra (P.graphsSumIdeal D₁₂.labels) (P.agreeing D₁₂.agreesOff_before_after)}
    {a₂₃ : rankedDetLine P.algebra (P.graphsSumIdeal D₂₃.labels) (P.agreeing D₂₃.agreesOff_before_after)}
    {a : rankedDetLine P.algebra (P.graphsSumIdeal D.labels) (P.agreeing D.agreesOff_before_after)}
    (hc₁₂ : P.IsFamilyComposite h₁₂ a₁.1 a₂.1 a₁₂.1) (hc : P.IsFamilyComposite h a₁₂.1 a₃.1 a.1)
    (hc₂₃ : P.IsFamilyComposite h₂₃ a₂.1 a₃.1 a₂₃.1) : P.IsFamilyComposite h' a₁.1 a₂₃.1 a.1 := by
  obtain ⟨η₁, η₂, x₁, x₂, hη⟩ := hc₁₂
  obtain ⟨θ₁₂, θ₃, y₁₂, y₃, hθ⟩ := hc
  obtain ⟨ζ₂, ζ₃, z₂, z₃, hζ⟩ := hc₂₃
  have A₁₂ := agreesOff_middles h₁₂ h h'
  have d₁ : ∀ a, ¬ (a ∈ D.before.inputs ↔ a ∈ h'.middle.inputs) →
      ∀ j, Reaches P.operation a j → j ∈ D₁.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h₀ => ha ⟨Or.inl, fun h'' => h''.resolve_right h₀⟩, hj⟩
  have d₂ : ∀ a, ¬ (a ∈ h'.middle.inputs ↔ a ∈ h.middle.inputs) →
      ∀ j, Reaches P.operation a j → j ∈ D₂.labels := fun a ha _ hj =>
    ⟨a, mem_carrier_of_middle h₁₂ h h' ha, hj⟩
  have d₁₂ : ∀ a, ¬ (a ∈ D.before.inputs ↔ a ∈ h.middle.inputs) →
      ∀ j, Reaches P.operation a j → j ∈ D₁₂.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h₀ => ha ⟨Or.inl, fun h'' => h''.resolve_right h₀⟩, hj⟩
  have d₃ : ∀ a, ¬ (a ∈ h.middle.inputs ↔ a ∈ D.after.inputs) →
      ∀ j, Reaches P.operation a j → j ∈ D₃.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h₀ => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
      fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h₀⟩, hj⟩
  have d₂₃ : ∀ a, ¬ (a ∈ h'.middle.inputs ↔ a ∈ D.after.inputs) →
      ∀ j, Reaches P.operation a j → j ∈ D₂₃.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h₀ => ha ⟨fun h'' => h''.imp id fun h₁ => h'.subset_left h₁,
      fun h'' => h''.imp id fun h₃ => (h'.mem_or_mem h₃).resolve_right h₀⟩, hj⟩
  have e₁₂ := middle_le_middle_left h₁₂ h h'
  have e₂₃ := middle_le_middle_right h₁₂ h h₂₃ h'
  -- from the disc of the first two runs
  have R₁ := isStageRestriction_sectionsRestrict hH P h.labels_left h'.agreesOff_before_middle
    h₁₂.agreesOff_before_middle h.before_le_left e₁₂ fun a ha j hj =>
    h₁₂.labels_left (d₁ a ha j hj)
  have R₂ := isStageRestriction_sectionsRestrict hH P h.labels_left A₁₂
    h₁₂.agreesOff_middle_after e₁₂ h.middle_le_left fun a ha j hj =>
    h₁₂.labels_right (d₂ a ha j hj)
  have R₁₂ := isStageRestriction_sectionsRestrict hH P h.labels_left h.agreesOff_before_middle
    D₁₂.agreesOff_before_after h.before_le_left h.middle_le_left d₁₂
  -- from the disc of the last two runs
  have S₂ := isStageRestriction_sectionsRestrict hH P h'.labels_right A₁₂
    h₂₃.agreesOff_before_middle h'.middle_le_right e₂₃ fun a ha j hj =>
    h₂₃.labels_left (d₂ a ha j hj)
  have S₃ := isStageRestriction_sectionsRestrict hH P h'.labels_right h.agreesOff_middle_after
    h₂₃.agreesOff_middle_after e₂₃ h'.after_le_right fun a ha j hj =>
    h₂₃.labels_right (d₃ a ha j hj)
  have S₂₃ := isStageRestriction_sectionsRestrict hH P h'.labels_right h'.agreesOff_middle_after
    D₂₃.agreesOff_before_after h'.middle_le_right h'.after_le_right d₂₃
  -- from the disc of the whole to those of the runs
  have T₁ := isStageRestriction_sectionsRestrict hH P h'.labels_left h'.agreesOff_before_middle
    D₁.agreesOff_before_after h'.before_le_left h'.middle_le_left d₁
  have T₂ := isStageRestriction_sectionsRestrict hH P (h₁₂.labels_right.trans h.labels_left) A₁₂
    D₂.agreesOff_before_after (e₁₂.trans h₁₂.middle_le_right)
    (le_trans (b := D₁₂.after) h.middle_le_left h₁₂.after_le_right) d₂
  have T₃ := isStageRestriction_sectionsRestrict hH P h.labels_right h.agreesOff_middle_after
    D₃.agreesOff_before_after h.middle_le_right h.after_le_right d₃
  have C := isComposable_agreeing hH P h'.agreesOff_before_middle A₁₂ h.agreesOff_before_middle
  have C' := isComposable_agreeing hH P A₁₂ h.agreesOff_middle_after h'.agreesOff_middle_after
  have E1 := R₁.existsUnique_isExtensionOf η₁
  obtain ⟨θ₁, hθ₁, -⟩ := E1
  have E2 := R₂.existsUnique_isExtensionOf η₂
  obtain ⟨θ₂, hθ₂, -⟩ := E2
  have E3 := S₂₃.existsUnique_isExtensionOf a₂₃
  obtain ⟨θ₂₃, hθ₂₃, -⟩ := E3
  -- the first run comes through the first two, the third through the last two
  have hθ₁' := isExtensionOf_trans
    (isStageRestriction_sectionsRestrict hH P h₁₂.labels_left h₁₂.agreesOff_before_middle
      D₁.agreesOff_before_after h₁₂.before_le_left h₁₂.middle_le_left fun a ha j hj =>
      ⟨a, by_contra fun h₀ => ha ⟨Or.inl, fun h'' => h''.resolve_right h₀⟩, hj⟩)
    R₁ T₁ (sectionsRestrict_comp P _ _ _ _)
    (sectionsRestrict_comp P _ _ _ _) x₁ hθ₁
  have R₂' := isStageRestriction_sectionsRestrict hH P h₁₂.labels_right
    h₁₂.agreesOff_middle_after D₂.agreesOff_before_after h₁₂.middle_le_right h₁₂.after_le_right
    fun a ha j hj => ⟨a, by_contra fun h₀ => ha ⟨fun h'' => h''.imp id fun h₁ => h₁₂.subset_left h₁,
      fun h'' => h''.imp id fun h₂ => (h₁₂.mem_or_mem h₂).resolve_right h₀⟩, hj⟩
  have hθ₂' := isExtensionOf_trans R₂' R₂ T₂
    (sectionsRestrict_comp P _ _ _ _)
    (sectionsRestrict_comp P _ _ _ _)
    x₂ hθ₂
  -- the second comes through either
  have E4 := S₂.existsUnique_isExtensionOf ζ₂
  obtain ⟨ξ₂, hξ₂, -⟩ := E4
  have hξ₂' := isExtensionOf_trans
    (isStageRestriction_sectionsRestrict hH P h₂₃.labels_left h₂₃.agreesOff_before_middle
      D₂.agreesOff_before_after h₂₃.before_le_left h₂₃.middle_le_left fun a ha j hj =>
      ⟨a, by_contra fun h₀ => ha ⟨Or.inl, fun h'' => h''.resolve_right h₀⟩, hj⟩)
    S₂ T₂ (sectionsRestrict_comp P _ _ _ _)
    (sectionsRestrict_comp P _ _ _ _) z₂ hξ₂
  have r₂ := (T₂.existsUnique_isExtensionOf a₂).unique hθ₂' hξ₂'
  subst r₂
  have E5 := S₃.existsUnique_isExtensionOf ζ₃
  obtain ⟨ξ₃, hξ₃, -⟩ := E5
  have hξ₃' := isExtensionOf_trans
    (isStageRestriction_sectionsRestrict hH P h₂₃.labels_right h₂₃.agreesOff_middle_after
      D₃.agreesOff_before_after h₂₃.middle_le_right h₂₃.after_le_right fun a ha j hj =>
      ⟨a, by_contra fun h₀ => ha ⟨fun h'' => h''.imp id fun h₁ => h₂₃.subset_left h₁,
        fun h'' => h''.imp id fun h₂ => (h₂₃.mem_or_mem h₂).resolve_right h₀⟩, hj⟩)
    S₃ T₃ (sectionsRestrict_comp P _ _ _ _)
    (sectionsRestrict_comp P _ _ _ _) z₃ hξ₃
  have r₃ := (T₃.existsUnique_isExtensionOf a₃).unique y₃ hξ₃'
  subst r₃
  -- the composites on the disc of the whole
  have E6 := C.exists_compositeMap
  obtain ⟨c, hc⟩ := E6
  have E7 := C'.exists_compositeMap
  obtain ⟨c', hc'⟩ := E7
  have hμ : θ₁₂ = c θ₁ θ₂ := (R₁₂.existsUnique_isExtensionOf a₁₂).unique y₁₂
    (isExtensionOf_composite
      (isComposable_agreeing hH P h₁₂.agreesOff_before_middle h₁₂.agreesOff_middle_after
        D₁₂.agreesOff_before_after)
      C R₁ R₂ R₁₂ hθ₁ hθ₂ hη ((hc _ _ _).2 rfl))
  have hν : θ₂₃ = c' θ₂ θ₃ := (S₂₃.existsUnique_isExtensionOf a₂₃).unique hθ₂₃
    (isExtensionOf_composite
      (isComposable_agreeing hH P h₂₃.agreesOff_before_middle h₂₃.agreesOff_middle_after
        D₂₃.agreesOff_before_after)
      C' S₂ S₃ S₂₃ hξ₂ hξ₃ hζ ((hc' _ _ _).2 rfl))
  have C₀₁₃ := isComposable_agreeing hH P h'.agreesOff_before_middle h'.agreesOff_middle_after
    D.agreesOff_before_after
  have E8 := C₀₁₃.exists_compositeMap
  obtain ⟨c₃, hc₃⟩ := E8
  have e : a = c₃ θ₁ θ₂₃ := composite_assoc C C₀₁₃
    (isComposable_agreeing hH P h.agreesOff_before_middle h.agreesOff_middle_after
      D.agreesOff_before_after)
    ((hc _ _ _).2 hμ) hθ ((hc' _ _ _).2 hν) ((hc₃ _ _ _).2 rfl)
  exact ⟨θ₁, θ₂₃, hθ₁', hθ₂₃, (hc₃ _ _ _).2 e⟩

set_option maxHeartbeats 400000 in
include hH in
/-- **Composites of three runs associate.** -/
theorem isRunComposite_assoc (P : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a}
    (hc₁₂ : P.IsRunComposite h₁₂ a₁ a₂ a₁₂) (hc : P.IsRunComposite h a₁₂ a₃ a)
    (hc₂₃ : P.IsRunComposite h₂₃ a₂ a₃ a₂₃) : P.IsRunComposite h' a₁ a₂₃ a := by
  rw [isRunComposite_iff_family hH] at *
  exact isFamilyComposite_assoc hH P (a₁ := ⟨_, isCompatible_family hH P a₁⟩)
    (a₂ := ⟨_, isCompatible_family hH P a₂⟩) (a₃ := ⟨_, isCompatible_family hH P a₃⟩)
    (a₁₂ := ⟨_, isCompatible_family hH P a₁₂⟩) (a₂₃ := ⟨_, isCompatible_family hH P a₂₃⟩)
    (a := ⟨_, isCompatible_family hH P a⟩) h₁₂ h h₂₃ h' hc₁₂ hc hc₂₃

end LanglandsTheory.RunMul

end
