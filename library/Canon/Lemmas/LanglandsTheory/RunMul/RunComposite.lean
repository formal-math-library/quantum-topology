import Canon.Lemmas.LanglandsTheory.RunMul.RestrictAgreeing
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushNodes
import Canon.Lemmas.LanglandsSpectral.HK.RunLattices
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Composable

/-!
# Composites of the relative determinants of a split run

For three nodes around some labels agreeing off them two by two the agreeing pairs of adjoint
sections compose.  So the relative determinants of the two parts of a split run, extended to the
disc of their union, have exactly one composite, bilinearly and bijectively.

## Main results

* `LanglandsTheory.RunMul.isComposable_agreeing`
* `LanglandsTheory.RunMul.exists_bijective_runCompositeMap`, `LanglandsTheory.RunMul.exists_runCompositeMap`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet HopfAlgebra
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunMul

/-- Composing after extending two elements is bilinear and bijective when there is one way to extend
and to compose. -/
theorem exists_tensorMap {R : Type u} [CommRing R] {E₁ E₂ E₁' E₂' E₃ : Type u} [AddCommMonoid E₁]
    [Module R E₁] [AddCommMonoid E₂] [Module R E₂] [AddCommMonoid E₁'] [Module R E₁']
    [AddCommMonoid E₂'] [Module R E₂'] [AddCommMonoid E₃] [Module R E₃]
    {p₁ : (E₁ ≃ₗ[R] E₁') → Prop} {p₂ : (E₂ ≃ₗ[R] E₂') → Prop} {q : (E₁' ⊗[R] E₂' ≃ₗ[R] E₃) → Prop}
    (h₁ : ∃ e, p₁ e) (h₂ : ∃ e, p₂ e) (h₃ : ∃ γ, q γ)
    (u₁ : ∀ {e e'}, p₁ e → p₁ e' → ∀ a, e a = e' a) (u₂ : ∀ {e e'}, p₂ e → p₂ e' → ∀ a, e a = e' a)
    (u₃ : ∀ {γ γ'}, q γ → q γ' → ∀ a b, γ (a ⊗ₜ b) = γ' (a ⊗ₜ b)) :
    ∃ c : E₁ ⊗[R] E₂ →ₗ[R] E₃, Function.Bijective c ∧ ∀ a₁ a₂ a₃,
      (∃ e₁ e₂ γ, p₁ e₁ ∧ p₂ e₂ ∧ q γ ∧ a₃ = γ (e₁ a₁ ⊗ₜ e₂ a₂)) ↔ a₃ = c (a₁ ⊗ₜ a₂) := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  obtain ⟨γ, hγ⟩ := h₃
  refine ⟨(TensorProduct.congr e₁ e₂ ≪≫ₗ γ).toLinearMap, (TensorProduct.congr e₁ e₂ ≪≫ₗ γ).bijective,
    fun a₁ a₂ a₃ => ⟨fun ⟨e₁', e₂', γ', h₁, h₂, h₃, h⟩ => ?_, fun h => ⟨e₁, e₂, γ, he₁, he₂, hγ, h⟩⟩⟩
  rw [h, u₁ h₁ he₁, u₂ h₂ he₂]
  exact u₃ h₃ hγ _ _

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Agree

variable [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))
  {L : Set (FactorisationOperation.Label A.operation)} {m₀ m₁ m₂ : ChainNode A.operation}
  (h₀₁ : ChainNode.AgreesOff m₀ m₁ L) (h₁₂ : ChainNode.AgreesOff m₁ m₂ L)
  (h₀₂ : ChainNode.AgreesOff m₀ m₂ L)

include h₁₂ h₀₂ in
/-- An agreeing pair of the first two nodes has equal restrictions off the points of the third. -/
theorem pullback_eq_of_mem_agreeing {p : A.SectionsOn L m₀ × A.SectionsOn L m₁}
    (hp : p ∈ A.agreeing h₀₁) :
    DiscSections.pullback
        (ChainNode.discHom A.disjoint (m₂.around_le_offPoints L) :
          A.discOn L ⟶ (m₂.offPoints L).disc A.points) (A.restrict h₀₂.around_le) p.1 =
      DiscSections.pullback
        (ChainNode.discHom A.disjoint (m₂.around_le_offPoints L) :
          A.discOn L ⟶ (m₂.offPoints L).disc A.points) (A.restrict h₁₂.around_le) p.2 := by
  have hle : m₁.offPoints L ≤ m₂.offPoints L := ⟨subset_rfl, fun _ hj _ => hj, h₁₂⟩
  exact ((DiscSections.pullback_pullback
      (f := (ChainNode.discHom A.disjoint (m₁.around_le_offPoints L) :
        A.discOn L ⟶ (m₁.offPoints L).disc A.points))
      (g := ChainNode.discHom A.disjoint hle) (A.restrict h₀₁.around_le) (A.restrict hle)
      (A.restrict h₀₂.around_le) (A.restrict_trans _ _) p.1).symm.trans (congrArg _ hp)).trans
    (DiscSections.pullback_pullback
      (f := (ChainNode.discHom A.disjoint (m₁.around_le_offPoints L) :
        A.discOn L ⟶ (m₁.offPoints L).disc A.points))
      (g := ChainNode.discHom A.disjoint hle) (A.restrict (m₁.around_le_offPoints L))
      (A.restrict hle) (A.restrict h₁₂.around_le) (A.restrict_trans _ _) p.2)

end Agree

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom]

include hH in
/-- **Agreeing sections of three nodes compose.** -/
theorem isComposable_agreeing (A : ChainPoint.{u, w} X (hopfGroup k H))
    {L : Set (FactorisationOperation.Label A.operation)} {m₀ m₁ m₂ : ChainNode A.operation}
    (h₀₁ : ChainNode.AgreesOff m₀ m₁ L) (h₁₂ : ChainNode.AgreesOff m₁ m₂ L)
    (h₀₂ : ChainNode.AgreesOff m₀ m₂ L) :
    IsComposable A.algebra (A.graphsSumIdeal L) (A.agreeing h₀₁) (A.agreeing h₁₂)
      (A.agreeing h₀₂) := by
  obtain ⟨e₀, he₀⟩ := exists_isStage_agreeing hH A h₀₁
  obtain ⟨e₁, he₁⟩ := exists_isStage_agreeing hH A h₀₂
  obtain ⟨e₂, he₂⟩ := exists_isStage_agreeing hH A h₁₂
  exact
    { comp := fun p hp q hq hpq => (pullback_eq_of_mem_agreeing A h₀₁ h₁₂ h₀₂ hp).trans
        ((congrArg _ hpq).trans hq)
      cancel := fun p hp w hw hpw => (pullback_eq_of_mem_agreeing A h₀₁ h₁₂ h₀₂ hp).symm.trans
        ((congrArg _ hpw).trans hw)
      eq_zero₀₁ := (eq_zero_of_mem_agreeing hH A h₀₁).1
      eq_zero₁₂ := (eq_zero_of_mem_agreeing hH A h₁₂).1
      eq_zero₀₂ := (eq_zero_of_mem_agreeing hH A h₀₂).1
      eq_zero₀₂' := (eq_zero_of_mem_agreeing hH A h₀₂).2
      exists_powerStage := ⟨max e₀ e₁,
        fun e => Module.finrank k (adjointComodule k H) * (e * (A.discOn L).points.card),
        fun e he => ⟨he₀ e ((le_max_left _ _).trans he), he₁ e ((le_max_right _ _).trans he)⟩⟩
      powerStage_le₀₁ := powerStage_le_of_isStage hH A h₀₁
      powerStage_le₀₂ := powerStage_le_of_isStage hH A h₀₂
      directed₀₁ := exists_stage_le_agreeing hH A h₀₁
      directed₁₂ := exists_stage_le_agreeing hH A h₁₂
      directed₀₂ := exists_stage_le_agreeing hH A h₀₂
      nonempty₁₂ := ⟨⟨(_, _), (he₂ e₂ le_rfl).1⟩⟩ }

section Disc

variable (P : ChainPoint.{u, w} X (hopfGroup k H)) {L L' : Set (FactorisationOperation.Label P.operation)}
  (hL : L' ⊆ L) {m m' n n' : ChainNode P.operation} (hm : ChainNode.AgreesOff m m' L)
  (hn : ChainNode.AgreesOff n n' L') (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n'.around L')
  (hdiff : ∀ a, ¬ (a ∈ m.inputs ↔ a ∈ m'.inputs) →
    ∀ j, FactorisationOperation.Reaches P.operation a j → j ∈ L')

include hH hdiff in
/-- **The relative determinant of two bundles identified off fewer points is canonically that on a
larger disc.** -/
theorem exists_isDiscExtension :
    ∃ e : P.detLine hn ≃ₗ[P.algebra] P.detLine hm, IsDiscExtension e hL hb ha :=
  RelativeDet.exists_isExtensionOf_of_restriction
    (ψ := (PuncturedDiscData.functionsFunctor.map (P.discOnHom hL)).hom.toRingHom)
    (isStageRestriction_sectionsRestrict hH P hL hm hn hb ha hdiff)
    (sectionsRestrict_smul P hL hb) (sectionsRestrict_smul P hL ha)
    (GraphUnion.exists_graphsUnionIdeal_pow_le P L) (exists_stage_le_lattice hH P hn)
    (GraphUnion.exists_graphsUnionIdeal_pow_le P L') (exists_stage_le_lattice hH P hm)

end Disc

section Run

variable (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
  (h : RootSet.IsSplit D₁ D₂ D₃)

include hH in
/-- **The relative determinants of the parts of a split run compose** to that of the union,
bilinearly and bijectively. -/
theorem exists_bijective_runCompositeMap :
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃, Function.Bijective c ∧
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂) :=
  exists_tensorMap
    (exists_isDiscExtension hH P h.labels_left h.agreesOff_before_middle D₁.agreesOff_before_after
      h.before_le_left h.middle_le_left (fun _ ha _ => mem_labels_left h ha))
    (exists_isDiscExtension hH P h.labels_right h.agreesOff_middle_after D₂.agreesOff_before_after
      h.middle_le_right h.after_le_right (fun _ ha _ => mem_labels_right h ha))
    (RelativeDet.exists_isComposite (isComposable_agreeing hH P h.agreesOff_before_middle
        h.agreesOff_middle_after D₃.agreesOff_before_after)
      (eq_zero_of_mem_agreeing hH P h.agreesOff_before_middle).2
      (eq_zero_of_mem_agreeing hH P h.agreesOff_middle_after).2
      (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
      (exists_stage_le_lattice hH P h.agreesOff_before_middle)
      (exists_stage_le_lattice hH P h.agreesOff_middle_after)
      (exists_stage_le_lattice hH P D₃.agreesOff_before_after))
    (RelativeDet.IsExtensionOf.unique (isStageRestriction_sectionsRestrict hH P h.labels_left
        h.agreesOff_before_middle D₁.agreesOff_before_after h.before_le_left h.middle_le_left
        (fun _ ha _ => mem_labels_left h ha)) (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
      (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
      (exists_stage_le_lattice hH P h.agreesOff_before_middle))
    (RelativeDet.IsExtensionOf.unique (isStageRestriction_sectionsRestrict hH P h.labels_right
        h.agreesOff_middle_after D₂.agreesOff_before_after h.middle_le_right h.after_le_right
        (fun _ ha _ => mem_labels_right h ha)) (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
      (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
      (exists_stage_le_lattice hH P h.agreesOff_middle_after))
    (RelativeDet.IsComposite.unique (isComposable_agreeing hH P h.agreesOff_before_middle
        h.agreesOff_middle_after D₃.agreesOff_before_after)
      (eq_zero_of_mem_agreeing hH P h.agreesOff_before_middle).2
      (eq_zero_of_mem_agreeing hH P h.agreesOff_middle_after).2
      (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
      (exists_stage_le_lattice hH P h.agreesOff_before_middle)
      (exists_stage_le_lattice hH P h.agreesOff_middle_after)
      (exists_stage_le_lattice hH P D₃.agreesOff_before_after))

end Run

include hH in
/-- The relative determinants of the parts of a split run compose to that of the union,
bilinearly. -/
theorem exists_runCompositeMap (P : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ : RootSet P.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂) :=
  (exists_bijective_runCompositeMap hH P h).imp fun _ hc => hc.2

end LanglandsTheory.RunMul

end
