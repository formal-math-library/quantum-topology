/-
Lemmas only: signed triples on carried stages join the windows of vertices over their pairs.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.CarriedTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedStage
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.GuardedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MiddlePair
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SamePair
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedUpperStep
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StageTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.OneFrame
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# Signed triples on carried stages

The surface of a vertex has a diffeomorphism to another Riemann surface.  A signed triple of systems
there, the first one lower and the two others upper, joins windows that the first one keeps at two
vertices over its pairs.

## Main definitions

* `FurtherProofs.ContactClass.IsSphereFreePair a b`: no sphere passes through a common tuple.
* `FurtherProofs.ContactClass.carriedTable`: the table of the three systems.

## Main results

* `FurtherProofs.ContactClass.exists_isOver_joinsWindows`: the vertices.
* `FurtherProofs.ContactClass.leadsTo_of_isSignedTriple`: signed triples lead from one pair to
  the other.
-/

open Set Function Topology Canon HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open FurtherTheory.FloerNaturality.OneSurface FurtherTheory.FloerNaturality.OneSurface.SystemTable
open FurtherProofs.FloerNaturality
open Manifold3 (circleSet)
open RefinedNotions (KeepsTuples KeepsWindows)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- No holomorphic sphere in the symmetric product passes through a common tuple of the systems `a`
and `b`. -/
def IsSphereFreePair {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Circle → S) : Prop :=
  ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ a) ∩ torus (range ∘ b) → ∀ z, u z = u 0

/-- Systems that are joined off a set are equivalent off its points. -/
theorem areEquivalentFamilies_of_systemsJoined {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} {W : Set S} {b c : Fin d → Circle → S}
    (h : SystemsJoined W b c) {w : S} (hw : w ∈ W) : AreEquivalentFamilies w b c :=
  Relation.ReflTransGen.mono (fun _ c' ⟨_, h', hs⟩ => hs.imp_right fun hs =>
    ⟨c', hs, h'.isSmoothCircleIsotopy rfl⟩) b c (h.mono (singleton_subset_iff.2 hw))

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X Flavour.hat s}
  {hg : 0 < n.diagram.genus} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {ψ : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  {hψ : IsOrientationPreservingOn ψ univ}
  {a b c : Fin (n.diagram.genus + 1 - 1) → Circle → S}
  {g : (carriedStage (n.stage hg) hψ).IsSystemPair a b}
  {g' : (carriedStage (n.stage hg) hψ).IsSystemPair a c}
  {hbc : Crosses b c} {h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅}

/-- **The table of the three systems** on the other surface. -/
abbrev carriedTable (hside : IsSide (n.stage hg).side)
    (g : (carriedStage (n.stage hg) hψ).IsSystemPair a b)
    (g' : (carriedStage (n.stage hg) hψ).IsSystemPair a c)
    (hbc : Crosses b c) (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (hab : IsSphereFreePair a b) (hac : IsSphereFreePair a c) : SystemTable X 3 :=
  let M := stageTriple g g' hbc h3
  { two_le := M.two_le
    genus := n.diagram.genus
    circles_pos := by omega
    lowerBody := closure (n.stage hg).side
    upperBody := (n.stage hg).sideᶜ
    Surface := S
    isOfType := M.isOfType
    inclusion := (carriedStage (n.stage hg) hψ).map
    curve := M.curve
    IsLower := (· = 0)
    basepoint := ψ n.diagram.basepoint
    inclusion_basepoint :=
      (congrArg n.diagram.inclusion (ψ.symm_apply_apply _)).trans n.inclusion_basepoint
    curve_isSmoothEmbedding := M.curve_isSmoothEmbedding
    curve_disjoint := M.curve_disjoint
    transverse := M.transverse
    no_triple_point := M.no_triple_point
    basepoint_notMem := M.w_notMem (0 : Fin 1)
    component := fun i p hp => (M.component i p hp).exists.elim fun _ h => h
    isDiagram := fun i j hi hj => by
      subst hi
      fin_cases j
      exacts [absurd rfl hj, g.stage.isComplexHeegaardDiagram hside,
        g'.stage.isComplexHeegaardDiagram hside]
    sphere_eq_const := fun i j hi hj => by
      subst hi
      fin_cases j
      exacts [absurd rfl hj, hab, hac] }

/-- **Signed triples join windows** that are kept, at two vertices over their pairs. -/
theorem exists_isOver_joinsWindows [Fact (1 ≤ (3 : ℝ≥0∞))] (hab : IsSphereFreePair a b)
    (hac : IsSphereFreePair a c) {Q Q' K C : Set S}
    (hguard : IsGuard X.orientation Flavour.hat s (carriedStage (n.stage hg) hψ) a b Q)
    (hadm : g'.stage.IsAdmissibleFor X.orientation Flavour.hat s) (hQ : Q ⊆ Q')
    {Δ : MultiAnalyticData (stageTriple g g' hbc h3)}
    (h : IsSignedTriple Δ (0 : Fin 1) (g.stage.spinSet s) (g'.stage.spinSet s) Q')
    {κ ι : Type*} [Preorder ι] {W : κ → Set S} {r : ι →o (Set κ)ᵒᵈ}
    (hR : ∀ i, KeepsTuples a (ψ n.diagram.basepoint) K C {x |
      ∀ j : (OrderDual.ofDual (r i) : Set κ), ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j})
    (hK : Disjoint K (circleSet b ∪ circleSet c)) (hC : C ⊆ Q') :
    ∃ m m' : FloerVertex X Flavour.hat s, g.stage.IsOver m.diagram ∧ g'.stage.IsOver m'.diagram ∧
      JoinsSets (A := carriedStage (n.stage hg) hψ) W r m m' := by
  have hside := (n.isOver_stage hg).isSide
  let T := carriedTable hside g g' hbc h3 hab hac
  have h0 : T.IsLower 0 := rfl
  have h1 : ¬T.IsLower 1 := show ¬(1 : Fin 3) = 0 by decide
  have h2 : ¬T.IsLower 2 := show ¬(2 : Fin 3) = 0 by decide
  have hw : (carriedStage (n.stage hg) hψ).map '' range (carriedStage (n.stage hg) hψ).diagram.w =
      {T.inclusion T.basepoint} :=
    (congrArg _ (range_const (ι := Fin 1) (c := T.basepoint))).trans image_singleton
  have o : g.stage.IsOver (record (T := T) Δ h0 h1) := ⟨rfl, rfl, rfl, rfl, hw⟩
  have o' : g'.stage.IsOver (record (T := T) Δ h0 h2) := ⟨rfl, rfl, rfl, rfl, hw⟩
  rw [T.inclusion_basepoint] at hw
  obtain ⟨θ, E, -, e, ht, -⟩ := id h.exists_corner
  have heq : AreEquivalentFamilies T.basepoint (T.curve 1) (T.curve 2) :=
    haveI := SmoothEmbedding.isManifold_real S
    areEquivalentFamilies_of_systemsJoined (systemsJoined_of_boundsIn
      (A := carriedStage (n.stage hg) hψ) hside g.upper g'.upper
      (.inr ⟨g.upper_bounds, g'.upper_bounds⟩)) ⟨(0 : Fin 1), rfl⟩
  have htri := isAdmissibleTriple_of_isGuard hw g g' hbc hguard (ht.isAdmissibleDiagram rfl) h.span
    (disjoint_left.2 fun q hq hqc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hqc
      exact ht.notMem q (hQ hq) 2 i hi)
    fun f hf q hq => ht.eq_zero_of_isPeriodicDomain rfl hf (hQ hq)
  obtain ⟨J, hJ, J', hJ', hR⟩ := exists_joinsWindows_of_isSignedTriple (T := T) (Δ := Δ) h0 h1 h2
    heq (o.isAdmissibleFor (hguard.isAdmissibleFor g hside)) (o'.isAdmissibleFor hadm)
    (by rw [T.inclusion_basepoint]; exact htri) h hR hK hC
  exact ⟨_, _, o, o', hR⟩

section Stage

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {κ ι : Type*} [Preorder ι] {K C : Set n.diagram.Surface}
  {W : κ → Set n.diagram.Surface} {r : ι →o (Set κ)ᵒᵈ}
  {α β γ : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}

/-- **Signed triples lead from one pair to the other.**  On another surface the carried systems make
a signed triple at points among which are a carried guard and the carried corners of the windows. -/
theorem leadsTo_of_isSignedTriple (hW : KeepsWindows α n.diagram.basepoint K C W r)
    (hβ : Disjoint K (circleSet β)) (hγ : Disjoint K (circleSet γ))
    (hψ : IsOrientationPreservingOn ψ univ)
    (hab : IsSphereFreePair (fun i => ψ ∘ α i) fun i => ψ ∘ β i)
    (hac : IsSphereFreePair (fun i => ψ ∘ α i) fun i => ψ ∘ γ i) {Q : Set n.diagram.Surface}
    (hguard : IsGuard X.orientation Flavour.hat s (n.stage hg) α β Q)
    (h : ∀ (g : (carriedStage (n.stage hg) hψ).IsSystemPair (fun i => ψ ∘ α i) fun i => ψ ∘ β i)
      (g' : (carriedStage (n.stage hg) hψ).IsSystemPair (fun i => ψ ∘ α i) fun i => ψ ∘ γ i),
      ∃ (hbc : Crosses (fun i => ψ ∘ β i) fun i => ψ ∘ γ i)
        (h3 : circleSet (fun i => ψ ∘ α i) ∩ circleSet (fun i => ψ ∘ β i) ∩
          circleSet (fun i => ψ ∘ γ i) = ∅)
        (Δ : MultiAnalyticData (stageTriple g g' hbc h3)) (Q' : Set S), ψ '' (Q ∪ C) ⊆ Q' ∧
          IsSignedTriple Δ (0 : Fin 1) (g.stage.spinSet s) (g'.stage.spinSet s) Q') :
    LeadsTo (n.stage hg) (JoinsSets (A := n.stage hg) (s := s) W r) α β α γ := by
  intro g g' m m' hm hm'
  have hside := (n.isOver_stage hg).isSide
  have k := isSystemPair_carried (hψ := hψ) g
  have k' := isSystemPair_carried (hψ := hψ) g'
  obtain ⟨hbc, h3, Δ, Q', hQ, ht⟩ := h k k'
  have hadm : k'.stage.IsAdmissibleFor X.orientation Flavour.hat s := by
    obtain ⟨Q₁, -, hQ₁⟩ := exists_isGuard g' (hm'.stage_isAdmissibleFor hside)
    exact (isGuard_carried hQ₁).isAdmissibleFor k' hside
  obtain ⟨m₁, m₂, o₁, o₂, hR⟩ := exists_isOver_joinsWindows hab hac (isGuard_carried hguard) hadm
    ((image_mono subset_union_left).trans hQ) ht (W := fun j => ψ '' W j) (r := r)
    (fun i => (hW.keepsTuples i).map (W := fun j : (OrderDual.ofDual (r i) : Set κ) => W j)
      g.lower.isSmoothEmbedding (isCurveFamily_of_isSystem g.lower) ψ hψ) (by
        rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
        exact disjoint_image_of_injective ψ.injective (disjoint_union_right.2 ⟨hβ, hγ⟩))
    ((image_mono subset_union_right).trans hQ)
  have hWψ : (fun j => (carriedStage (n.stage hg) hψ).map '' (ψ '' W j)) =
      fun j => (n.stage hg).map '' W j := funext fun j => carriedStage_map_image _
  unfold JoinsSets at hR
  rw [hWψ] at hR
  have same := fun {b} => leadsTo_self (s := s) (b := b) hside (fun _ => rfl) hW
  exact (same hβ g g m m₁ hm (isOver_of_carried g k o₁)).trans (hR.trans
    (same hγ g' g' m₂ m' (isOver_of_carried g' k' o₂) hm'))

end Stage

end FurtherProofs.ContactClass

end
