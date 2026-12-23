/-
The official chain map of an excision cobordism as numbers of solutions over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.Entries
import Canon.Lemmas.FurtherProofs.Excision.ExistsFamily
import Canon.Lemmas.FurtherProofs.Excision.InstantonReadings
import Canon.Lemmas.FurtherProofs.Excision.SolutionCounts
import Canon.Lemmas.FurtherProofs.Excision.SolutionInstantons
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.UnitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.RealisedCounts

/-!
# The chain map of an excision cobordism

The official chain map of an excision cobordism counts instantons modulo isomorphisms in the
enlarged gauge group.  They are the solutions of an equation over an orbifold with ends, modulo the
automorphisms which are gauge transformations off the tori at the ends.  So the entries of the chain
map are numbers of solutions on a bordism between the slices.

## Main results

* `FarTopology.Excision.CobordismData.exists_isOrbitCount`: **the instantons of index zero.**
* `FarTopology.Excision.CobordismData.exists_hasEntries`: **the entries of the chain map.**
-/

open Set Function InstantonWeb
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
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ} {r : ι → ℕ} {r' : κ → ℕ}
  {cls : a.OrientedPoint → ∀ i, (D.symmetry i).Orbit} {σ : a.OrientedPoint → ℤ}
  {cls' : b.OrientedPoint → ∀ i, (D'.symmetry i).Orbit} {σ' : b.OrientedPoint → ℤ}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}

section

variable {w : m.bundle.TwoForm} {P : Family m.bundle Unit} {o : ∀ x, P.Signs (m.ends.withLimits x)}
  (hP : IsFamilyOf m D D' w P o) (hg : E.IsGood 1) (hδ : 0 < δ) (hδ' : δ < 1)
  {e : Q.CriticalClass → ℤˣ} {e' : Q'.CriticalClass → ℤˣ}
  (hσ : IsSignedBy TwistedFloerData.SamePoint cls σ)
  (hσ' : IsSignedBy TwistedFloerData.SamePoint cls' σ')
  {hQ : TwistedFloerData.IsTerm Q} {hQ' : TwistedFloerData.IsTerm Q'}
  (hcls : ∀ p B s, TwistedFloerData.IsFramed D hQ p B s → cls p = D.orbit B ∧ σ p = e ⟦B⟧ * s)
  (hcls' : ∀ q B s, TwistedFloerData.IsFramed D' hQ' q B s →
    cls' q = D'.orbit B ∧ σ' q = e' ⟦B⟧ * s)
  (hi : Injective r) (hi' : Injective r') (he : D.hasParts.ArePartSigns r e)
  (he' : D'.hasParts.ArePartSigns r' e')
  {V : m.bundle.Ends (Bordism.slice D.slice D'.slice) (Bordism.endSign ι κ)}
  (hV : IsDivided m D D' V) (hVs : ∃ R > 0, P.IsSlicedAfter V 0 R)
  (hVr : P.IsRegularOver V (fun _ _ => ()) univ 0)
  (hVG : (1, P.term ()) ∈ m.bundle.commutingData
    (V.symmetries (Bordism.groups D.symmetry D'.symmetry)))
  {Y : Bordism D.slice D'.slice} {j : OpenPartialHomeomorph Y.Space (Bifold E.atlas)}
  (hj : Y.IsRealisedBy V j) {θ : Y.OrientingForm D.symmetry D'.symmetry}
  (hθ : w.IsPartOf Y.frame j.symm θ.toFun)
include hP hg hδ hδ' hσ hσ' hcls hcls' hi hi' he he' hV hVs hVr hVG hj hθ

theorem exists_isOrbitCount_of_isFamilyOf [Nonempty b.OrientedPoint] :
    ∃ n, Y.IsOrbitCount r r' θ n ∧ ∃ target ε, IsCountedBy cls σ cls' σ' E.IsCounted target ε n := by
  classical
  obtain ⟨o', ho, ho', hs⟩ := hV.exists_isCoherent hP hi hi' he he'
  let τ (z : Unit × (Bifold E.atlas → FormSpace)) : ℤ := if h : ∃ x, z.2 ∈ V.withLimits x then
    (o' h.choose).sgn z ((P.problem fun _ _ => ()).linearization z) else 0
  have hτ (x) (A) (hA : A ∈ V.withLimits x) :
      τ ((), A) = (o' x).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)) := by
    have h : ∃ x, A ∈ V.withLimits x := ⟨x, hA⟩
    have h1 : h.choose = x := QuaternionBundle.Ends.eq_of_mem_withLimits h.choose_spec hA
    exact (dif_pos h).trans (by rw [h1])
  refine ⟨_, hj.isOrbitCount hi hi' hP.metric_eq hVs hVr hVG hθ ho ho' hτ, ?_⟩
  let G (p : a.OrientedPoint) (O : Set (MarkedConnection E.atlas univ S.curve))
      (z : Unit × (Bifold E.atlas → FormSpace)) : Prop :=
    ∃ c₁ : MarkedConnection E.atlas univ S.curve,
      E.leftEnd.IsAsymptotic c₁ p.connection (Iic (-2)) ∧
        O = {c' | E.leftEnd.IsAsymptotic c' p.connection (Iic (-2)) ∧
          ∃ τ, IsTwistedIso (dualClasses S.slices) c₁ c' τ} ∧ IsReadAs m c₁ z.2
  have hG : ∀ k, (Bordism.slice D.slice D'.slice k).IsSymmetryGroup
      (Bordism.groups D.symmetry D'.symmetry k) :=
    Sum.rec (fun i => (D.symmetry i).isSymmetryGroup) fun k => (D'.symmetry k).isSymmetryGroup
  have hsym {A B : Bifold E.atlas → FormSpace} (hA : m.bundle.theory.IsField A)
      (hB : m.bundle.theory.IsField B) := QuaternionBundle.isGaugeEquivalent_coarsen_iff
    (QuaternionBundle.innerAutomorphisms_le_symmetries (W := V)
      fun k => (hG k).innerAutomorphisms_le) hA hB
  refine exists_isCountedBy (r := G)
    (fun _ _ => hj.isCounted hP.metric_eq hVr hVG ho ho' hτ _) ?_ ?_ ?_ ?_
  · rintro s t t' z ⟨hz, x, hx, hzx⟩ z' ⟨hz', y, hy, hzy⟩ - hzz
    refine funext fun k => (hx (.inr k)).symm.trans (Eq.trans ?_ (hy (.inr k)))
    exact QuaternionBundle.Ends.orbit_eq_of_limitSetoid (fun k => (hG k).isUniformGroup)
      (.rel _ _ ⟨z.2, hzx, z'.2, hzy, (hsym hz.1 hz'.1).1 hzz⟩) _
  · rintro p O O' z z' ⟨c₁, h₁, rfl, hc₁⟩ ⟨c₂, h₂, rfl, hc₂⟩ hz hz'
    have h3 := hc₁.areSymmetric_iff hc₂ hz.1.2 hz'.1.2
    rw [← hV.symmetries_eq, ← hsym hz.1 hz'.1] at h3
    refine Iff.trans ⟨fun h => ?_, fun ⟨τ, h⟩ => ?_⟩ (h3.symm.trans (and_iff_right rfl).symm)
    · obtain ⟨B, -, ρ, hρ⟩ := hc₂
      exact ((Set.ext_iff.1 h c₂).2
        ⟨h₂, _, isTwistedIso_slices_trans S hρ (isTwistedIso_slices_symm S hρ)⟩).2
    · exact ext fun c' => and_congr_right fun _ =>
        ⟨fun ⟨ρ, hρ⟩ => ⟨_, isTwistedIso_slices_trans S (isTwistedIso_slices_symm S h) hρ⟩,
          fun ⟨ρ, hρ⟩ => ⟨_, isTwistedIso_slices_trans S h hρ⟩⟩
  · rintro p O q ε ⟨c₁, h, h0, rfl, hε⟩ -
    obtain ⟨A, B, B', hcA, hA, hAr, hx, hp, hq, hsgn⟩ :=
      exists_isReadAs hP hg hδ hδ' hσ hσ' hcls hcls' h h0
    have hAV := hV.mem_withOrbits_iff.2 ⟨B, B', hp.symm, hq.symm, hx⟩
    obtain ⟨y, -, hy⟩ := id hAV
    refine ⟨((), A), ⟨⟨hA.1, hA.2, hA.3⟩, hAV⟩, hAr, ⟨c₁, h.1, rfl, hcA⟩, ?_⟩
    rw [hτ y A hy, hs y B B' A hy hx hA hAr]
    exact (hsgn ε).1 hε
  · rintro p t ⟨⟨⟩, A⟩ ⟨hz, hzt⟩ hzr
    obtain ⟨B, B', hp, -, hx⟩ := hV.mem_withOrbits_iff.1 hzt
    obtain ⟨q, c₁, h, h0, hcA⟩ := exists_isInstanton hP hδ hδ'.le hσ hQ' hcls
      ⟨hz.1, hz.2, hz.3⟩ hzr hx hp.symm
    obtain ⟨A₁, B₁, B₁', -, hA₁, hr₁, hx₁, -, -, hsgn⟩ :=
      exists_isReadAs hP hg hδ hδ' hσ hσ' hcls hcls' h h0
    have h1 := Int.isUnit_iff_abs_eq.2
      ((o (sliceClasses ⟦B₁⟧ ⟦B₁'⟧)).abs_sgn_eq_one (z := ((), A₁)) hx₁ hA₁.1 hr₁)
    have h2 := ((hσ.isUnit p).mul (((e ⟦B₁⟧).isUnit.mul (e' ⟦B₁'⟧).isUnit).mul h1)).mul
      (hσ'.isUnit q)
    exact ⟨_, q, _, ⟨c₁, h, h0, rfl, (hsgn _).2 rfl⟩, h2, c₁, h.1, rfl, hcA⟩

end

section

variable (hg : E.IsGood 1) (hδ : 0 < δ) (hδ' : δ < 1) (hi : Injective r) (hi' : Injective r')
  (h : TwistedFloerData.IsReadBy D r cls σ) (h' : TwistedFloerData.IsReadBy D' r' cls' σ')
  (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ)
include hg hδ hδ' hi hi' h h'

/-- **The instantons of index zero** over an excision cobordism are counted by the solutions on a
bordism between the slices. -/
theorem exists_isOrbitCount [ha : Nonempty a.OrientedPoint] [hb : Nonempty b.OrientedPoint] :
    ∃ w : m.bundle.TwoForm, m.IsFormOf E.complexField sliceFields w ∧
      ∀ V, IsDivided m D D' V → ∀ (Y : Bordism D.slice D'.slice) (j), Y.IsRealisedBy V j →
        ∀ θ : Y.OrientingForm D.symmetry D'.symmetry, w.IsPartOf Y.frame j.symm θ.toFun →
          ∃ n, Y.IsOrbitCount r r' θ n ∧
            ∃ target ε, IsCountedBy cls σ cls' σ' E.IsCounted target ε n := by
  obtain ⟨hQ, e, he, hcls⟩ := h.exists_arePartSigns ha
  obtain ⟨hQ', e', he', hcls'⟩ := h'.exists_arePartSigns hb
  obtain ⟨w, P, o, hP, hV⟩ := exists_isFamilyOf hg hδ hδ' hQ hQ' m D D'
  refine ⟨w, hP.isFormOf, fun V hVD Y j hj θ hθ => ?_⟩
  obtain ⟨hs, hr, hG⟩ := hV V hVD
  exact exists_isOrbitCount_of_isFamilyOf hP hg hδ hδ' h.isSignedBy h'.isSignedBy hcls hcls' hi hi'
    he he' hVD hs hr hG hj hθ

/-- **The official chain map** of an excision has the numbers of solutions modulo automorphisms as
its entries. -/
theorem exists_hasEntries :
    ∃ w : m.bundle.TwoForm, m.IsFormOf E.complexField sliceFields w ∧
      ∀ V, IsDivided m D D' V → ∀ (Y : Bordism D.slice D'.slice) (j), Y.IsRealisedBy V j →
        ∀ θ : Y.OrientingForm D.symmetry D'.symmetry, w.IsPartOf Y.frame j.symm θ.toFun →
          ∃ n, Y.IsOrbitCount r r' θ n ∧ HasEntries TwistedFloerData.SamePoint
            TwistedFloerData.SamePoint cls σ cls' σ' E.IsCounted n := by
  by_cases hne : Nonempty a.OrientedPoint ∧ Nonempty b.OrientedPoint
  · have := hne.1
    have := hne.2
    obtain ⟨w, hw, hn⟩ := exists_isOrbitCount hg hδ hδ' hi hi' h h' m
    refine ⟨w, hw, fun V hV Y j hj θ hθ => ?_⟩
    obtain ⟨n, hn, _, _, hN⟩ := hn V hV Y j hj θ hθ
    exact ⟨n, hn, hN.hasEntries h.isSignedBy h'.isSignedBy⟩
  · obtain ⟨w, hw⟩ := m.exists_isFormOf (J := E.complexField) hasFields
    refine ⟨w, hw, fun V _ Y j _ θ _ => ?_⟩
    obtain ⟨n, hn⟩ := Y.exists_isOrbitCount θ hi hi'
    refine ⟨n, hn, fun _ _ p t => (hne ⟨⟨p⟩, ?_⟩).elim⟩
    exact ⟨(h'.isSignedBy.surjective t).choose⟩

end

end FarTopology.Excision.CobordismData
