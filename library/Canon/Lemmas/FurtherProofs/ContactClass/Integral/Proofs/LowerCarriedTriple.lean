/-
Lemmas only: signed triples of lower systems on carried stages join the windows of vertices.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.GuardedLowerTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedLowerStep

/-!
# Signed triples of lower systems on carried stages

The surface of a vertex has a diffeomorphism to another Riemann surface.  A signed triple of systems
there, the first one upper and the two others lower, joins the windows of a frame at two vertices
over its pairs.

## Main definitions

* `FurtherProofs.ContactClass.carriedLowerTable`: the table of the three systems.

## Main results

* `FurtherProofs.ContactClass.exists_isOver_joinsWindows_lower`: the vertices.
* `FurtherProofs.ContactClass.leadsTo_of_isSignedTriple_lower`: signed triples lead from one pair
  to the other.
-/

open Set Function Topology Canon HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open FurtherTheory.FloerNaturality.OneSurface FurtherTheory.FloerNaturality.OneSurface.SystemTable
open FurtherProofs.FloerNaturality
open Complex (I)
open Manifold3 (circleSet)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X Flavour.hat s}
  {hg : 0 < n.diagram.genus} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {ψ : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  {hψ : IsOrientationPreservingOn ψ univ}
  {a a' b : Fin (n.diagram.genus + 1 - 1) → Circle → S}
  {g : (carriedStage (n.stage hg) hψ).IsSystemPair a b}
  {g' : (carriedStage (n.stage hg) hψ).IsSystemPair a' b}
  {haa' : Crosses a a'} {h3 : circleSet b ∩ circleSet a ∩ circleSet a' = ∅}

/-- **The table of the three systems** on the other surface, with two lower ones. -/
abbrev carriedLowerTable (hside : IsSide (n.stage hg).side)
    (g : (carriedStage (n.stage hg) hψ).IsSystemPair a b)
    (g' : (carriedStage (n.stage hg) hψ).IsSystemPair a' b)
    (haa' : Crosses a a') (h3 : circleSet b ∩ circleSet a ∩ circleSet a' = ∅)
    (hab : IsSphereFreePair a b) (hab' : IsSphereFreePair a' b) : SystemTable X 3 :=
  let M := lowerStageTriple g g' haa' h3
  { two_le := M.two_le
    genus := n.diagram.genus
    circles_pos := by omega
    lowerBody := closure (n.stage hg).side
    upperBody := (n.stage hg).sideᶜ
    Surface := S
    isOfType := M.isOfType
    inclusion := (carriedStage (n.stage hg) hψ).map
    curve := M.curve
    IsLower := (· ≠ 0)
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
      obtain rfl := not_not.1 hj
      fin_cases i
      exacts [absurd rfl hi, g.stage.isComplexHeegaardDiagram hside,
        g'.stage.isComplexHeegaardDiagram hside]
    sphere_eq_const := fun i j hi hj => by
      obtain rfl := not_not.1 hj
      fin_cases i
      exacts [absurd rfl hi, hab, hab'] }

/-- **Signed triples of lower systems join the windows** of two vertices over their pairs. -/
theorem exists_isOver_joinsWindows_lower [Fact (1 ≤ (3 : ℝ≥0∞))] (hab : IsSphereFreePair a b)
    (hab' : IsSphereFreePair a' b) {Q Q' Z : Set S}
    (hguard : IsGuard X.orientation Flavour.hat s (carriedStage (n.stage hg) hψ) a b Q)
    (hadm : g'.stage.IsAdmissibleFor X.orientation Flavour.hat s) (hQ : Q ⊆ Q')
    {Δ : MultiAnalyticData (lowerStageTriple g g' haa' h3)}
    (h : IsSignedTriple Δ (0 : Fin 1) (swapGenerator ⁻¹' g.stage.spinSet s)
      (swapGenerator ⁻¹' g'.stage.spinSet s) Q') {κ : Type*} {Ψ : κ → OpenPartialHomeomorph S ℂ}
    (hΨ : IsFramedTriple (lowerStageTriple g g' haa' h3) (0 : Fin 1) Q' Z Ψ) :
    ∃ m m' : FloerVertex X Flavour.hat s, g.stage.IsOver m.diagram ∧ g'.stage.IsOver m'.diagram ∧
      JoinsWindows (windows (fun j => (carriedStage (n.stage hg) hψ).map '' square (Ψ j)) m)
        (windows (fun j => (carriedStage (n.stage hg) hψ).map '' square (Ψ j)) m') := by
  have hside := (n.isOver_stage hg).isSide
  let T := carriedLowerTable hside g g' haa' h3 hab hab'
  have h0 : ¬T.IsLower 0 := not_not.2 rfl
  have h1 : T.IsLower 1 := show (1 : Fin 3) ≠ 0 by decide
  have h2 : T.IsLower 2 := show (2 : Fin 3) ≠ 0 by decide
  have hw : (carriedStage (n.stage hg) hψ).map '' range (carriedStage (n.stage hg) hψ).diagram.w =
      {T.inclusion T.basepoint} :=
    (congrArg _ (range_const (ι := Fin 1) (c := T.basepoint))).trans image_singleton
  have o : g.stage.IsOver (record (T := T) Δ h1 h0) := ⟨rfl, rfl, rfl, rfl, hw⟩
  have o' : g'.stage.IsOver (record (T := T) Δ h2 h0) := ⟨rfl, rfl, rfl, rfl, hw⟩
  rw [T.inclusion_basepoint] at hw
  obtain ⟨θ, E, -, e, ht, -⟩ := id h.exists_corner
  have heq : AreEquivalentFamilies T.basepoint (T.curve 2) (T.curve 1) :=
    haveI := SmoothEmbedding.isManifold_real S
    areEquivalentFamilies_of_systemsJoined (systemsJoined_of_boundsIn
      (A := carriedStage (n.stage hg) hψ) hside g'.lower g.lower
      (.inl ⟨g'.lower_bounds, g.lower_bounds⟩)) ⟨(0 : Fin 1), rfl⟩
  have htri := isAdmissibleForPairings_of_isGuard_lower (A := carriedStage (n.stage hg) hψ) hside hw
    g g' haa' hguard (ht.isAdmissibleDiagram rfl) h.span
    (disjoint_left.2 fun q hq hqc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hqc
      exact ht.notMem q (hQ hq) 2 i hi)
    fun f hf q hq => ht.eq_zero_of_isPeriodicDomain rfl hf (hQ hq)
  obtain ⟨J, hJ, J', hJ', hR⟩ := exists_joinsWindows_of_isSignedTriple_lower (T := T) (Δ := Δ) h0 h1
    h2 heq (o.isAdmissibleFor (hguard.isAdmissibleFor g hside)) (o'.isAdmissibleFor hadm)
    (by rw [T.inclusion_basepoint]; exact htri) h hΨ
  exact ⟨_, _, o, o', hR⟩

section Stage

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {κ : Type*} {Z : Set n.diagram.Surface}
  {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}
  {α α' β : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}

/-- **Signed triples of lower systems lead from one pair to the other.**  On another surface the
carried systems make a signed triple at points among which are a carried guard and the carried
corners of the windows. -/
theorem leadsTo_of_isSignedTriple_lower (hΨ : IsFrame Z Ψ) (hw : n.diagram.basepoint ∈ Z)
    (hβ : Follows Z Ψ I (circleSet β)) (hα : Disjoint (tether Z Ψ I) (circleSet α))
    (hα' : Disjoint (tether Z Ψ I) (circleSet α'))
    (hψ : IsOrientationPreservingOn ψ univ)
    (hab : IsSphereFreePair (fun i => ψ ∘ α i) fun i => ψ ∘ β i)
    (hab' : IsSphereFreePair (fun i => ψ ∘ α' i) fun i => ψ ∘ β i) {Q : Set n.diagram.Surface}
    (hguard : IsGuard X.orientation Flavour.hat s (n.stage hg) α β Q)
    (h : ∀ (g : (carriedStage (n.stage hg) hψ).IsSystemPair (fun i => ψ ∘ α i) fun i => ψ ∘ β i)
      (g' : (carriedStage (n.stage hg) hψ).IsSystemPair (fun i => ψ ∘ α' i) fun i => ψ ∘ β i),
      ∃ (haa' : Crosses (fun i => ψ ∘ α i) fun i => ψ ∘ α' i)
        (h3 : circleSet (fun i => ψ ∘ β i) ∩ circleSet (fun i => ψ ∘ α i) ∩
          circleSet (fun i => ψ ∘ α' i) = ∅)
        (Δ : MultiAnalyticData (lowerStageTriple g g' haa' h3)) (Q' : Set S),
        ψ '' (Q ∪ corners Ψ) ⊆ Q' ∧ IsSignedTriple Δ (0 : Fin 1)
          (swapGenerator ⁻¹' g.stage.spinSet s) (swapGenerator ⁻¹' g'.stage.spinSet s) Q') :
    LeadsTo (n.stage hg) (JoinsSquares (A := n.stage hg) (s := s) Ψ) α β α' β := by
  intro g g' m m' hm hm'
  have hside := (n.isOver_stage hg).isSide
  have k := isSystemPair_carried (hψ := hψ) g
  have k' := isSystemPair_carried (hψ := hψ) g'
  obtain ⟨haa', h3, Δ, Q', hQ, ht⟩ := h k k'
  have hadm : k'.stage.IsAdmissibleFor X.orientation Flavour.hat s := by
    obtain ⟨Q₁, -, hQ₁⟩ := exists_isGuard g' (hm'.stage_isAdmissibleFor hside)
    exact (isGuard_carried hQ₁).isAdmissibleFor k' hside
  have hF : IsFramedTriple (lowerStageTriple k k' haa' h3) (0 : Fin 1) Q' (ψ.toHomeomorph '' Z)
      (fun j => carriedWindow ψ.toHomeomorph (Ψ j)) := by
    refine ⟨hΨ.map hψ, ⟨_, hw, rfl⟩, ?_, ?_,
      fun j ε hε => hQ ⟨_, .inr ⟨j, ε, hε, rfl⟩, rfl⟩⟩
    · show Follows _ _ I (circleSet fun i => ψ ∘ β i)
      rw [Manifold3.circleSet_comp]
      exact hβ.map ψ.toHomeomorph
    · show Disjoint _ (circleSet (fun i => ψ ∘ α i) ∪ circleSet fun i => ψ ∘ α' i)
      rw [tether_map, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
      exact disjoint_image_of_injective ψ.injective (disjoint_union_right.2 ⟨hα, hα'⟩)
  obtain ⟨m₁, m₂, o₁, o₂, hR⟩ := exists_isOver_joinsWindows_lower hab hab' (isGuard_carried hguard)
    hadm ((image_mono subset_union_left).trans hQ) ht hF
  have hW : (fun j => (carriedStage (n.stage hg) hψ).map ''
      square (carriedWindow ψ.toHomeomorph (Ψ j))) = fun j => (n.stage hg).map '' square (Ψ j) :=
    funext fun j => (congrArg _ (square_carriedWindow _ _)).trans (carriedStage_map_image _)
  rw [hW] at hR
  have same := fun {a} => leadsTo_self_lower (s := s) (a := a) hside hΨ
    (range_subset_iff.2 fun _ => hw) hβ
  exact (same hα g g m m₁ hm (isOver_of_carried g k o₁)).trans (hR.trans
    (same hα' g' g' m₂ m' (isOver_of_carried g' k' o₂) hm'))

end Stage

end FurtherProofs.ContactClass

end
