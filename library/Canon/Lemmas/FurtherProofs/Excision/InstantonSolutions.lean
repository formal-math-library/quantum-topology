/-
Instantons of an excision cobordism as solutions over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismWindows
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Excision.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FixedProblem
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComponentSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses

/-!
# Instantons of an excision cobordism over its orbifold

The instantons of an excision cobordism between critical points are the solutions of the equation
over its orbifold which have limits, up to gauge transformations.

## Main results

* `FarTopology.Excision.CobordismData.IsEquation.isSolution_read`: instantons are solutions.
* `FarTopology.Excision.CobordismData.IsEquation.exists_isInstanton_ofCritical`: solutions are
  instantons.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis (isOneForm_add isOneForm_gradient isOneForm_smul isOneForm_sub)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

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
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ} (hδ : 0 ≤ δ)

variable {P : Family m.bundle Unit} (hP : IsEquation m P) (hδ' : δ ≤ 1)
  {C : {C // c.bundle.IsConnection C}}

/-- Connections which tend to critical ones have limits. -/
private theorem read_mem_withLimits {hQ : TwistedFloerData.IsTerm Q}
    {hQ' : TwistedFloerData.IsTerm Q'} {B : {B // Q.IsCritical B}} {B' : {B // Q'.IsCritical B}}
    (h : (E.bifoldEnds hα hβ).TendsTo C.1 (E.endForm α β
      (ofCritical (a := a.webData) hQ B).1.form (ofCritical (a := b.webData) hQ' B').1.form) 1) :
    (∃ K, ∀ x, ‖m.read (C.1 - m.form) x‖ ≤ K) ∧
      m.read (C.1 - m.form) ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) := by
  let Y : ∀ e, {Y // (sliceTerms (E := E) Q Q' e).IsCritical Y}
    | .inl _ => B
    | .inr _ => B'
  have h1 : (fun e => (⟦Y e⟧ : (sliceTerms (E := E) Q Q' e).CriticalClass)) =
      sliceClasses ⟦B⟧ ⟦B'⟧ := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rw [← h1]
  refine m.read_mem_withLimits C.2 (α := E.endForm α β (ofCritical (a := a.webData) hQ B).1.form
    (ofCritical (a := b.webData) hQ' B').1.form) (fun e => ?_) (fun e => ?_) one_pos h
  · rcases e with e | e
    exacts [(ofCritical (a := a.webData) hQ B).1.isConnection,
      (ofCritical (a := b.webData) hQ' B').1.isConnection]
  · rcases e with e | e
    · exact (toForm_add_ofForm_sub a.metric a.bifold.isOriented E.convex_left α.isConnection
        B.2.1).symm
    · exact (toForm_add_ofForm_sub b.metric b.bifold.isOriented E.convex_right β.isConnection
        B'.2.1).symm

include hδ hP hδ'

/-- Solutions over the orbifold and over the cobordism. -/
private theorem isSolution_iff (h : ∃ K, ∀ x, ‖m.read (C.1 - m.form) x‖ ≤ K) :
    (P.problem fun _ _ => ()).IsSolution ((), m.read (C.1 - m.form)) ↔
      (E.bifoldEnds hα hβ).Solves (E.endTerm α β) C.1 := by
  rw [Family.isSolution_problem_iff _ fun x => by rw [hP.metric_eq]; rfl, and_iff_left h]
  exact m.isSolution_read_iff hδ hP.isTermOf (fun e t B ht =>
    E.endTerm_eq_zero (ht.trans (add_le_add_right hδ' 1)) B) (fun e t B hB => match e with
      | .inl _ | .inr _ => isOneForm_add (isOneForm_smul _ (isOneForm_gradient _ _ _ hB))
        (isOneForm_smul _ (isOneForm_gradient _ _ _ hB))) C.2

/-- **Instantons** are solutions with limits. -/
theorem IsEquation.isSolution_read {hQ : TwistedFloerData.IsTerm Q}
    {hQ' : TwistedFloerData.IsTerm Q'} {B : {B // Q.IsCritical B}} {B' : {B // Q'.IsCritical B}}
    (h : E.IsInstanton (ofCritical (a := a.webData) hQ B).1 (ofCritical (a := b.webData) hQ' B').1
      (c.withForm C)) : (P.problem fun _ _ => ()).IsSolution ((), m.read (C.1 - m.form)) ∧
        m.read (C.1 - m.form) ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) := by
  obtain ⟨h1, h2⟩ := (E.isInstanton_withForm_iff hα hβ C
    ⟨_, (ofCritical (a := a.webData) hQ B).1.isConnection⟩
    ⟨_, (ofCritical (a := b.webData) hQ' B').1.isConnection⟩).1 h
  have h3 := read_mem_withLimits (m := m) (hQ := hQ) (hQ' := hQ') h2
  exact ⟨(isSolution_iff hδ hP hδ' h3.1).2 h1, h3.2⟩

/-- **Solutions with limits** are instantons after a gauge transformation. -/
theorem IsEquation.exists_isInstanton_ofCritical (hQ : TwistedFloerData.IsTerm Q)
    (hQ' : TwistedFloerData.IsTerm Q') {A : Bifold E.atlas → FormSpace}
    (hA : (P.problem fun _ _ => ()).IsSolution ((), A)) {x : Q.CriticalClass}
    {y : Q'.CriticalClass} (hx : A ∈ m.ends.withLimits (sliceClasses x y)) :
    ∃ (C : {C // c.bundle.IsConnection C}) (B : {B // Q.IsCritical B})
      (B' : {B // Q'.IsCritical B}), ⟦B⟧ = x ∧ ⟦B'⟧ = y ∧
        m.bundle.IsGaugeEquivalent A (m.read (C.1 - m.form)) ∧
          E.IsInstanton (ofCritical (a := a.webData) hQ B).1 (ofCritical (a := b.webData) hQ' B').1
            (c.withForm C) := by
  have hA' := ((Family.isSolution_problem_iff _ fun x => by rw [hP.metric_eq]; rfl).1 hA).1
  obtain ⟨u, hu, C, hC, hCA, Y, γ, hY, hγ, hCγ⟩ := m.exists_tendsTo_components
    (fun e => match e with | .inl _ => hQ.isLocal | .inr _ => hQ'.isLocal)
    (fun e => match e with
      | .inl _ => isRegular hQ a.isGood
      | .inr _ => isRegular hQ' b.isGood) hA'.isConnection hx
    (fun e => ⟨_, (isSliceTermAfter hδ (Sum.rec (fun _ => hQ) fun _ => hQ')
      hP.isTermOf e).isSolutionAfter hA'⟩) one_pos
  have h1 (e) : (E.slices α β e).form + ofForm (E.slices α β e).metric
      (E.slices α β e).convex_domain (E.slices α β e).bundle (Y e).1 = γ e := by
    rw [(hγ e).2, ofForm_toForm _ _ (isOneForm_sub (hγ e).1 (E.slices α β e).isConnection),
      add_sub_cancel]
  have h2 : (E.bifoldEnds hα hβ).TendsTo C (E.endForm α β
      (ofCritical (a := a.webData) hQ (Y (.inl 0))).1.form
      (ofCritical (a := b.webData) hQ' (Y (.inr 0))).1.form) 1 := fun e => by
    have h3 := hCγ e
    rw [← h1] at h3
    rcases e with e | e <;> exact Subsingleton.elim e 0 ▸ h3
  have h3 := (read_mem_withLimits (m := m) (C := ⟨C, hC⟩) (hQ := hQ) (hQ' := hQ') h2).1
  have h4 := Family.isSolution_of_isGaugeEquivalent
    (m.bundle.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) hA
    ⟨m.isConnection_read (isOneForm_sub hC m.isConnection), h3⟩ ⟨u, hu, hCA.symm⟩
  exact ⟨⟨C, hC⟩, Y (.inl 0), Y (.inr 0), hY (.inl 0), hY (.inr 0), ⟨u, hu, hCA.symm⟩,
    (E.isInstanton_withForm_iff hα hβ ⟨C, hC⟩
      ⟨_, (ofCritical (a := a.webData) hQ (Y (.inl 0))).1.isConnection⟩
      ⟨_, (ofCritical (a := b.webData) hQ' (Y (.inr 0))).1.isConnection⟩).2
        ⟨(isSolution_iff hδ hP hδ' (C := ⟨C, hC⟩) h3).1 h4, h2⟩⟩

end FarTopology.Excision.CobordismData

end
