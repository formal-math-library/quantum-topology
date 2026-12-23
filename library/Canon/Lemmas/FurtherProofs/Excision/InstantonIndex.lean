/-
The index of instantons over an excision cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismWindows
import Canon.Lemmas.FurtherProofs.Excision.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LateModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismIndex

/-!
# The index of instantons over an excision cobordism

The index and the regularity of the instantons of an excision cobordism are those of the linearised
problem over its orbifold.

## Main results

* `FarTopology.Excision.CobordismData.IsEquation.hasIndex_iff`: **the index.**
* `FarTopology.Excision.CobordismData.IsEquation.isRegular_iff`: **regular instantons.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} [LindelofSpace S.W] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}

local instance : BorelSpace S.W := ⟨rfl⟩

variable {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}
  {P : Family m.bundle Unit} (hP : IsEquation m P) (hδ : δ ≤ 1)
include hP

/-- The equation over the orbifold whose ends begin with the terms. -/
theorem IsEquation.late : IsEquation (m.late (sub_nonneg.2 hδ)) P where
  metric_eq := hP.metric_eq
  isTermOf := hP.isTermOf.late (sub_nonneg.2 hδ) fun _ _ ht B =>
    E.endTerm_eq_zero (ht.trans_eq (congrArg (1 + ·) (add_sub_cancel δ 1))) B
  isCylindrical := hP.isCylindrical.late (sub_nonneg.2 hδ)

variable (hQ : TwistedFloerData.IsTerm Q) (hQ' : TwistedFloerData.IsTerm Q')
  {C : {C // c.bundle.IsConnection C}} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}} (hα₁ : α₁.1 ∈ criticalForms a.metric a.perturbation α.spin)
  (hβ₁ : β₁.1 ∈ criticalForms b.metric b.perturbation β.spin)
  (h : E.IsInstanton (α.withForm α₁) (β.withForm β₁) (c.withForm C))
include hδ hQ hQ' hα₁ hβ₁ h

/-- The index and the regularity, with ends which begin with the terms. -/
private theorem IsEquation.index_and_regular :
    (∀ d, E.HasIndex (α.withForm α₁) (β.withForm β₁) (c.withForm C) d ↔
      (P.problem fun _ _ => ()).HasDimension ((), m.read (C.1 - m.form)) d) ∧
    ∀ L, (P.problem fun _ _ => ()).IsLinearization ((), m.read (C.1 - m.form)) L →
      (E.IsRegular (α.withForm α₁) (β.withForm β₁) (c.withForm C) ↔ Function.Surjective L) := by
  have h1 := hP.late hδ
  have h2 (e) : (sliceTerms (E := E) Q Q' e).IsRegular := match e with
    | .inl _ => isRegular hQ a.isGood
    | .inr _ => isRegular hQ' b.isGood
  have h3 (e) : (sliceTerms (E := E) Q Q' e).IsCritical
      ((E.slices α β e).read (E.endForm α β α₁ β₁ e)) := match e with
    | .inl _ => (isCritical_toForm_iff _ _ _ _ hQ α₁.2).2 hα₁
    | .inr _ => (isCritical_toForm_iff _ _ _ _ hQ' β₁.2).2 hβ₁
  have h4 := ((E.isInstanton_withForm_iff hα hβ C α₁ β₁).1 h).2
  exact ⟨fun d => hasIndex_withForm_iff (add_sub_cancel δ 1) h1 h2 h3 h4,
    fun L hL => isRegular_withForm_iff (add_sub_cancel δ 1) h1 h2 h3 h4 hL⟩

/-- **The index** over the cobordism and over the orbifold. -/
theorem IsEquation.hasIndex_iff {d : ℤ} :
    E.HasIndex (α.withForm α₁) (β.withForm β₁) (c.withForm C) d ↔
      (P.problem fun _ _ => ()).HasDimension ((), m.read (C.1 - m.form)) d :=
  (hP.index_and_regular hδ hQ hQ' hα₁ hβ₁ h).1 d

/-- **Regular instantons** over the cobordism and over the orbifold. -/
theorem IsEquation.isRegular_iff {L}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), m.read (C.1 - m.form)) L) :
    E.IsRegular (α.withForm α₁) (β.withForm β₁) (c.withForm C) ↔ Function.Surjective L :=
  (hP.index_and_regular hδ hQ hQ' hα₁ hβ₁ h).2 L hL

end FarTopology.Excision.CobordismData

end
