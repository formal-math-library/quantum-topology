/-
Solutions over the orbifold of a cobordism which are near critical connections at the ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComponentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses

/-!
# Solutions near critical connections

Let a solution over the orbifold of a cobordism be near two critical connections at the ends.  After
a gauge transformation it is an instanton between these connections.

## Main results

* `FarTopology.Excision.CobordismData.endTerm_eq_endGradient`: the equation far out.
* `FarTopology.Excision.CobordismData.isCritical_zero`: the critical connections at the ends.
* `FarTopology.Excision.CobordismData.exists_isInstanton_of_mem_near`: instantons.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis (isOneForm_add isOneForm_gradient isOneForm_smul)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

section Term

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} (η : EndTerm A w) (g : BifoldMetric A)
  (π : Perturbation A univ w) {P : BifoldBundle A} (L : SpinLift P (univ \ (K ∪ w))) {s : ℝ}

/-- The perturbation of the end is left far out. -/
private theorem term_eq_gradient (hs : 1 ≤ s) : η.term g π L s = π.gradient g L :=
  funext₃ fun B i x => funext fun μ => by
    have h0 (T : End3) : (0 : ℝ) • T = 0 := zero_smul ℝ T
    simp [EndTerm.term, η.far s hs, h0]

end Term

/-- The connection of a slice is a critical point of its term when it is one of the perturbation. -/
private theorem isCritical_zero_iff {N : BifoldSlice} {U w : Set N.Space}
    {π : Perturbation N.atlas U w} {L : SpinLift N.bundle (U \ (N.singular ∪ w))}
    {S : SliceTerm N.quaternions} (hS : N.IsTermOf S (π.gradient N.metric L)) :
    S.IsCritical 0 ↔ N.form ∈ criticalForms N.metric π L := by
  rw [← isCritical_toForm_iff N.metric N.isOriented N.convex_domain N.isConnection hS
    N.isConnection, sub_self, toForm_zero]

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}

/-- Far out on the ends the equation has the terms of the data only. -/
theorem endTerm_eq_endGradient {e : Fin 1 ⊕ Fin 1} {t : ℝ}
    (h : 3 ≤ Sum.elim (fun _ => -1) (fun _ => 1) e * t) :
    E.endTerm α β e t = E.endGradient α β e := by
  rcases e with i | i
  · exact term_eq_gradient _ _ _ _ (show 1 ≤ -t - 2 by linarith [show 3 ≤ -1 * t from h])
  · exact term_eq_gradient _ _ _ _ (show 1 ≤ t - 2 by linarith [show 3 ≤ 1 * t from h])

attribute [local instance] borel

local instance (X : TwistedLink) : BorelSpace X.Y := ⟨rfl⟩

variable {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  (hS : ∀ e, (E.slices α β e).IsTermOf (S e) (E.endGradient α β e))
include hS

/-- **The critical connections** at the two ends are those of the slices. -/
theorem isCritical_zero (hα : α.form ∈ criticalForms a.metric a.perturbation α.spin)
    (hβ : β.form ∈ criticalForms b.metric b.perturbation β.spin) : ∀ e, (S e).IsCritical 0
  | .inl i => (isCritical_zero_iff (N := E.slices α β (.inl i)) (hS (.inl i))).2 hα
  | .inr i => (isCritical_zero_iff (N := E.slices α β (.inr i)) (hS (.inr i))).2 hβ

variable {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {δ : ℝ}
  [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}

/-- **Solutions near the limits** are instantons after a gauge transformation. -/
theorem exists_isInstanton_of_mem_near (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {Q : FurtherProofs.Orbifold.Perturbation m.bundle} (hQ : m.IsTermOf Q.toFun (E.endTerm α β))
    {A : Bifold E.atlas → FormSpace} (hA : m.bundle.IsSolution Q.toFun A)
    {Y : ∀ e, {Y // (S e).IsCritical Y}} (hY : ∀ e, (Y e).1 = 0)
    (h : A ∈ m.ends.near Y) : ∃ u ∈ m.bundle.gaugeGroup, ∃ B : {B // c.bundle.IsConnection B},
      m.read (B.1 - m.form) = m.bundle.gaugeTransform u A ∧ E.IsInstanton α β (c.withForm B) := by
  have hSr (e) : (S e).IsRegular := by
    rcases e with i | i
    · exact isRegular (π := a.perturbation) (c := α) (hS (.inl i)) a.isGood
    · exact isRegular (π := b.perturbation) (c := β) (hS (.inr i)) b.isGood
  have hSl (e) : (S e).IsLocal := by
    rcases e with i | i
    · exact IsTermOf.isLocal (π := a.perturbation) (L := α.spin) (hS (.inl i))
    · exact IsTermOf.isLocal (π := b.perturbation) (L := β.spin) (hS (.inr i))
  have hc (e) : (E.slices α β e).bundle.IsConnection (E.endForm α β α.form β.form e) := by
    rcases e with i | i
    exacts [α.isConnection, β.isConnection]
  have hY' (e) : (Y e).1 = toForm (E.slices α β e).metric (E.slices α β e).convex_domain
      (E.endForm α β α.form β.form e - (E.slices α β e).form) := by
    rcases e with i | i
    · exact (hY _).trans ((congrArg _ (sub_self α.form)).trans (toForm_zero _ _)).symm
    · exact (hY _).trans ((congrArg _ (sub_self β.form)).trans (toForm_zero _ _)).symm
  have h1 (e) := hQ.isSliceTermAfter hδ hS zero_le_two (fun e t ht =>
    endTerm_eq_endGradient ((show (3 : ℝ) ≤ 1 + δ + 2 by linarith).trans ht.le)) e
  obtain ⟨u, hu, B, hB, hBu, h2⟩ := m.exists_tendsTo_of_mem_near_components hSl hSr hA.isConnection
    hc hY' h (fun e => ⟨_, (h1 e).isSolutionAfter hA⟩) one_pos
  refine ⟨u, hu, ⟨B, hB⟩, hBu, (E.isInstanton_withForm_iff hα hβ ⟨B, hB⟩ ⟨_, α.isConnection⟩
    ⟨_, β.isConnection⟩).2 ⟨?_, h2⟩⟩
  refine (m.isSolution_read_iff hδ hQ (fun e t B ht =>
    E.endTerm_eq_zero (ht.trans (add_le_add_right hδ' 1)) B) (fun e t B hB => ?_) hB).1
      (hBu ▸ Perturbation.isSolution_gaugeTransform hA hu)
  rcases e with i | i <;> exact isOneForm_add (isOneForm_smul _ (isOneForm_gradient _ _ _ hB))
    (isOneForm_smul _ (isOneForm_gradient _ _ _ hB))

end FarTopology.Excision.CobordismData
