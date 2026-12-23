import Canon.Lemmas.LanglandsTheory.DetRatio.RunSubruns
import Canon.Lemmas.LanglandsTheory.DetRatio.Split

/-!
# Ratios of maps of values on the curve compose along split runs

For a split run the maps of values on the curve restricted to the two parts are carried by the
maps of the disc square of the union to those of the parts, which restrict sections and reflect
partners.  So the ratios of the parts have that of the composite as composite.

## Main results

* `LanglandsTheory.isRunComposite_of_carries`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {D₁ D₂ D₃ : RootSet B.chain.operation} (hD : RootSet.IsSplit D₁ D₂ D₃)

include hD

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Off the labels of the later part its node of reference comes first. -/
theorem offPoints_lift_le_right :
    f.operation.lift (B.node (D₂.before.offPoints D₂.labels)) ≤
      f.operation.lift (B.node (D₃.before.offPoints D₃.labels)) :=
  (offPoints_lift_le f (n₀ := hD.middle) (n₀' := D₂.before) hD.labels_right D₂.labels_nonempty
    hD.middle_le_right).trans (f.operation.lift_mono
      (B.node_mono (offPoints_le (agreesOff_symm hD.agreesOff_before_middle)))
      (B.node_support_nonempty D₃.labels_nonempty))

variable {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

set_option maxHeartbeats 800000 in -- classes and sides of three discs
/-- **Ratios of restrictions of two maps of values have the ratio of the composite as
composite.** -/
theorem isRunComposite_of_carries (hH : IsReductive k H) (hcov : U₀.1 ⊔ U₁.1 = ⊤)
    (ev : DetEval L U₀ U₁) {a₀ : f.LineRatio L D₃.before hD.middle rfl rfl}
    {c₀ : f.LineRatio L hD.middle D₃.after rfl rfl}
    {a : f.LineRatio L D₁.before D₁.after rfl rfl} {c : f.LineRatio L D₂.before D₂.after rfl rfl}
    {b₁ : L.module (baseCutPoint f D₁.before rfl) →ₗ[B.chain.algebra]
      L.module (baseCutPoint f D₁.after rfl)}
    {b₂ : L.module (baseCutPoint f D₂.before rfl) →ₗ[B.chain.algebra]
      L.module (baseCutPoint f D₂.after rfl)}
    {b₃ : L.module (baseCutPoint f D₃.before rfl) →ₗ[B.chain.algebra]
      L.module (baseCutPoint f D₃.after rfl)}
    {ω₁ : B.chain.RunDet D₁} {ω₂ : B.chain.RunDet D₂} {ω₃ : B.chain.RunDet D₃}
    (ha : L.Carries (f.restrictCutMap hD.before_le_left D₁.labels_nonempty rfl rfl)
      (f.restrictCutMap hD.middle_le_left D₁.labels_nonempty rfl rfl) a₀ a)
    (hc : L.Carries (f.restrictCutMap hD.middle_le_right D₂.labels_nonempty rfl rfl)
      (f.restrictCutMap hD.after_le_right D₂.labels_nonempty rfl rfl) c₀ c)
    (hb₁ : L.Carries (toBaseCut f D₁.before rfl) (toBaseCut f D₁.after rfl) a b₁)
    (hb₂ : L.Carries (toBaseCut f D₂.before rfl) (toBaseCut f D₂.after rfl) c b₂)
    (hb₃ : L.Carries (toBaseCut f D₃.before rfl) (toBaseCut f D₃.after rfl) (c₀ ∘ₗ a₀) b₃)
    (h₁ : IsRunRatio hcov ev f D₁ b₁ ω₁) (h₂ : IsRunRatio hcov ev f D₂ b₂ ω₂)
    (h₃ : IsRunRatio hcov ev f D₃ b₃ ω₃) : B.chain.IsRunComposite hD ω₁ ω₂ ω₃ := by
  refine (existsUnique_carries_toBaseCut f L a₀).exists.elim fun p hp => ?_
  refine (existsUnique_carries_toBaseCut f L c₀).exists.elim fun q hq => ?_
  have hqp : L.Carries (toBaseCut f D₃.before rfl) (toBaseCut f D₃.after rfl) (c₀ ∘ₗ a₀)
      (q ∘ₗ p) := fun x => (congrArg q (hp x)).trans (hq (a₀ x))
  have e : b₃ = q ∘ₗ p :=
    (existsUnique_carries_toBaseCut f L (c₀ ∘ₗ a₀)).unique hb₃ hqp
  have r₀ := agreesOff_refl D₃.before D₃.labels
  have r₁ := agreesOff_refl D₁.before D₁.labels
  have r₂ := agreesOff_refl D₂.before D₂.labels
  have m₀ := agreesOff_symm hD.agreesOff_before_middle
  have m₁ := agreesOff_symm D₃.agreesOff_before_after
  have s₁ := agreesOff_symm D₁.agreesOff_before_after
  have s₂ := agreesOff_symm D₂.agreesOff_before_after
  exact isRunComposite_of_isRunRatio f hH hD hcov ev
    (subrunSideHom f (hL := D₃.labels_nonempty) (hL' := D₁.labels_nonempty) hD.labels_left r₀ r₁
      hD.before_le_left)
    (subrunSideHom f (hL := D₃.labels_nonempty) (hL' := D₁.labels_nonempty) hD.labels_left m₀ s₁
      hD.middle_le_left)
    (reflectsPartners_subrun f hD.labels_left r₀ r₁ hD.before_le_left m₀ s₁ hD.middle_le_left
      hD.before_le_left)
    (discSections_subrun f hD.labels_left r₀ r₁ hD.before_le_left)
    (discSections_subrun f hD.labels_left m₀ s₁ hD.middle_le_left)
    (subrunSideHom f (hL := D₃.labels_nonempty) (hL' := D₂.labels_nonempty) hD.labels_right m₀ r₂
      hD.middle_le_right)
    (subrunSideHom f (hL := D₃.labels_nonempty) (hL' := D₂.labels_nonempty) hD.labels_right m₁ s₂
      hD.after_le_right)
    (reflectsPartners_subrun_of_lift_le f hD.labels_right m₀ r₂ hD.middle_le_right m₁ s₂
      hD.after_le_right (offPoints_lift_le_right f hD))
    (discSections_subrun f hD.labels_right m₀ r₂ hD.middle_le_right)
    (discSections_subrun f hD.labels_right m₁ s₂ hD.after_le_right)
    (carries_subrunSideHom f hD.labels_left r₀ r₁ hD.before_le_left m₀ s₁ hD.middle_le_left hp
      hb₁ ha)
    (carries_subrunSideHom f hD.labels_right m₀ r₂ hD.middle_le_right m₁ s₂ hD.after_le_right hq
      hb₂ hc)
    h₁ h₂ (e ▸ h₃)

end LanglandsTheory

end
