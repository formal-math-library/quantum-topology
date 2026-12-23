/-
Lemmas only: unit cycles pass back along band slides of lower circles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Statement
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.CappedMatched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.CoreWavePairData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.GoodWave
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LowerMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.NumberedPairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Numbering
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.PairRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.PairThreshold
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlideCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlidePlaces
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Triples
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.TwoMaps
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Lower.WaveSlidPairData

/-!
# Band slides

For a narrow and low band sum a small wave between the slid circles and the circles has numbered
generators, and both halves through it have the data of a map and counts that match on the capped
pieces.  So going back along the slide is a step, and unit cycles pass along it.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.BandSlide`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isBandSlideInvariant_hasUnitCycle`: band slides.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Lower

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}

/-- The capped tuples of the right generators, on the pieces of their occupied arcs. -/
private theorem exists_rightTuples (H : AnalyticBorderedDiagram W) {ι : Type}
    (eL : ι → L.Generator) :
    ∃ r : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus,
      ∀ y, (r y).1 ∈ H.occupied y.1 ∧
        ∀ t, SymmetricProductSpace.mk t = (r y).2 → range t = right L H '' y.1.1 := by
  have : ∀ y : MatchedGenerator L H eL,
      ∃ q : Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus, q.1 ∈ H.occupied y.1 ∧
        ∀ t, SymmetricProductSpace.mk t = q.2 → range t = right L H '' y.1.1 := fun y => by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)
    obtain ⟨e, he⟩ := exists_cappedGenerator_equiv L H i
    refine ⟨(i, (e.symm ⟨y.1, by simp [hi]⟩).1), by simp [hi], fun t ht => ?_⟩
    rw [he _ t ht, e.apply_symm_apply]
  choose r hr using this
  exact ⟨r, hr⟩

variable {H : AnalyticBorderedDiagram W}
  {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The capped pieces of the two ends of a slide are admissible. -/
private theorem isAdmissible_ends {A : AlphaCurves H 1} {hx : A.Crosses (BetaCurves.self H)}
    (hwit : FloerAnalysis.Isotopy.IsCircleWitness (range (gluedBased L H).w) Q
      (gluedBased L H).lower (gluedBased L H).upper)
    (hwit' : FloerAnalysis.Isotopy.IsCircleWitness (range (gluedBased L H).w) Q
      (gluedBased L (Glue.alphaDiagram A hx)).lower (gluedBased L H).upper) :
    ((gluedBased L (Glue.alphaDiagram A hx)).IsAdmissible ∧
      ∀ i, (cappedBased L (Glue.alphaDiagram A hx) i).IsAdmissible) ∧
    (gluedBased L H).IsAdmissible ∧ ∀ i, (cappedBased L H i).IsAdmissible :=
  ⟨⟨isAdmissible_of_isCircleWitness hwit', fun i => isAdmissible_of_isCircleWitness
      (isCircleWitness_of_subfamilies hwit'
        (cappedBased L (Glue.alphaDiagram A hx) i).lower_disjoint (cappedBased L H i).upper_disjoint
        (by rintro _ ⟨k, rfl⟩; exact ⟨_, congrArg range (lower_pieceLower L _ i k)⟩)
        (by rintro _ ⟨k, rfl⟩; exact ⟨_, congrArg range (upper_pieceUpper L H (.inr k))⟩))⟩,
    isAdmissible_of_isCircleWitness hwit, fun i => isAdmissible_of_isCircleWitness
      (isCircleWitness_of_subfamilies hwit (cappedBased L H i).lower_disjoint
        (cappedBased L H i).upper_disjoint
        (by rintro _ ⟨k, rfl⟩; exact ⟨_, congrArg range (lower_pieceLower L H i k)⟩)
        (by rintro _ ⟨k, rfl⟩; exact ⟨_, congrArg range (upper_pieceUpper L H (.inr k))⟩))⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {eL : ι → L.Generator} {dA : Matrix ι ι (ZMod 2)}

/-- **Going back along a band slide is a step.** -/
theorem eventually_isStep_bandSlide (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    (hN : IsNiceBordered L) (heL : Injective eL) (hsh : IsShielded L eL)
    (hsplit : ∀ K : AnalyticBorderedDiagram W, (gluedBased L K).IsAdmissible →
      (∀ i, (cappedBased L K i).IsAdmissible) → HasSplitCounts L K eL dA) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx _ =>
      IsStep L (Glue.alphaDiagram A hx) H eL dA univ := by
  classical
  obtain ⟨ρ, hρ, κ, hκ, U, V, hUV, hplaces⟩ := exists_slidePlaces hS
  obtain ⟨Ur, hUr, hregions⟩ := eventually_pairRegions hS hN hρ hκ hUV heL
  obtain ⟨Ut, hUt, hthreshold⟩ := eventually_pairThreshold hS hρ hκ hsh
  obtain ⟨Uc, hUc, hcounts⟩ := eventually_slideCounts hS eL
  set Un : GluedSurface L H → Set (GluedSurface L H) := fun p => Uc p ∩ (Ur p ∩ Ut p)
  have hnum := eventually_waveNumbering hS eL heL (U := Un)
    (fun p hp => inter_mem (hUc p hp) (inter_mem (hUr p hp) (hUt p hp))) (add_comm H.genus L.genus)
  have hgood := eventually_exists_isGoodPiece hS
  filter_upwards [hplaces, eventually_isLowerPairData_waveSlid hS hN hρ hκ,
    eventually_isLowerPairData_coreWave hS hN hρ hκ, hregions, hthreshold, hcounts,
    eventually_lowerTriples hS] with ε e₁ e₂ e₃ e₄ e₅ e₆ e₇
  filter_upwards [e₁, e₂, e₃, e₄, e₅, e₆, e₇] with η k₁ k₂ k₃ k₄ k₅ k₆ k₇ A hx hsum hwit
  filter_upwards [k₁ A hx hsum hwit, k₂ A hx hsum hwit, k₃ A hx hsum hwit, k₄ A hx hsum hwit,
    k₅ A hx hsum hwit, k₆ A hx hsum hwit, k₇ A hx hsum hwit, hnum, hgood]
    with τ hpl hpd₁ hpd₂ hreg hthr hcnt htri hnum hgood
  obtain ⟨hplace₁, hplace₂⟩ := hpl
  obtain ⟨h₁, h₂, ⟨ha₁, hap₁⟩, ha₂, hap₂⟩ := htri
  obtain ⟨⟨had₀, had₀'⟩, had₂, had₂'⟩ := isAdmissible_ends hS.witness hwit
  obtain ⟨r₁, e₁, he₁, hr₁, hl₁⟩ := hnum h₁.fst h₁.crosses_fst
  have hW : IsWaveNumbering Un eL r₁ e₁ := ⟨he₁, hr₁, hl₁⟩
  obtain ⟨r₀, hr₀⟩ := exists_rightTuples (Glue.alphaDiagram A hx) eL
  obtain ⟨r₂, hr₂⟩ := exists_rightTuples H eL
  obtain ⟨hreg₁, hreg₂⟩ := hreg h₁.fst h₁.crosses_fst r₁ e₁
    (hW.mono fun p => inter_subset_right.trans inter_subset_left)
  obtain ⟨hthr₁, hthr₂⟩ := hthr h₁.fst h₁.crosses_fst r₁ e₁
    (hW.mono fun p => inter_subset_right.trans inter_subset_right)
  obtain ⟨E, iE, dE, σ, R, hR, hu₁, hu₂, hu₀⟩ := hcnt h₁ h₂ r₀ r₁ r₂ hr₀ hr₂ fun y =>
    ⟨(hr₁ y).1, (hr₁ y).2.1, by
      obtain ⟨-, -, t, ht, ht₁, ht₂⟩ := hr₁ y
      exact ⟨t, ht, fun k => (ht₁ k).2.imp fun q hq => ⟨hq.1, hq.2.1⟩,
        fun q hq => (ht₂ q hq).imp fun k hk => hk.1⟩⟩
  have hpair : ∀ {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
      (h : IsLowerTriple b b'), (∀ i, (h.piece i).IsAdmissible) →
      ∀ i, (h.pieceTarget i).IsAdmissible := fun h ha i =>
    (ha i).pair (i := 0) (j := 2) (by decide)
  intro _ _ _ _ _ _
  refine isStep_of_lowerMaps h₁ h₂ (fun k => G k (π, 0)) (fun k => G k (0, 0)) ⟨had₀, had₀'⟩ had₂
    (fun D hD O hO => hgood h₁.capped_fst (fun i => (h₁.capped_crosses i).2.1)
      (hpair h₁ fun i => (hap₁ i).1) D hD O hO)
    dA (hsplit _ had₀ had₀') (hsplit _ had₂ had₂') r₀ r₁ r₂ hr₀ e₁ he₁ ?_ ?_ σ R hR hu₁ hu₂ hu₀
  · intro e₀ he₀
    obtain ⟨-, -, hmem₀, -⟩ := numberedPairs (H := Glue.alphaDiagram A hx) heL hr₀ he₀
    refine exists_lowerMap (U₀ := U) (V₀ := V)
      (Kl := fun i => leftBandCore L H G i ρ κ) (Kr := fun i => rightBandCore L H G i ρ κ)
      { hpd₁ h₁ with
        places := hplace₁ h₁
        admissible := ha₁
        admissible_piece := fun i => (hap₁ i).1
        admissible_left := fun i => (hap₁ i).2
        source_mem := hmem₀
        target_mem := fun y => (hr₁ y).2.1
        idem := fun y y' hyy => ((rightIdem_eq_iff _ _).2 (hr₀ y).1).trans (hyy ▸
          ((rightIdem_eq_iff _ _).2 (hr₁ y').1).symm)
        target_glue := fun q => ?_
        injective := he₁
        regions := hreg₁ h₁ r₀ e₀ hr₀ he₀
        threshold := hthr₁ h₁ r₀ e₀ hr₀ he₀ }
    obtain ⟨gL, h₁', h₂', h₃', -, h₅'⟩ := hl₁ q
    exact ⟨_, ⟨⟨gL, h₁', rfl⟩, h₂'⟩, fun a ha => by
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
      exact (h₃' l).1, h₅'⟩
  · intro e₂ he₂
    obtain ⟨hinj₂, -, hmem₂, hglue₂⟩ := numberedPairs heL hr₂ he₂
    refine exists_lowerMap (U₀ := U) (V₀ := V)
      (Kl := fun i => leftBandCore L H G i ρ κ) (Kr := fun i => rightBandCore L H G i ρ κ)
      { hpd₂ h₂ with
        places := hplace₂ h₂
        admissible := ha₂
        admissible_piece := fun i => (hap₂ i).1
        admissible_left := fun i => (hap₂ i).2
        source_mem := fun y => (hr₁ y).2.1
        target_mem := hmem₂
        idem := fun y y' hyy => ((rightIdem_eq_iff _ _).2 (hr₁ y).1).trans (hyy ▸
          ((rightIdem_eq_iff _ _).2 (hr₂ y').1).symm)
        target_glue := fun q => ?_
        injective := hinj₂
        regions := hreg₂ h₂ r₂ e₂ hr₂ he₂
        threshold := hthr₂ h₂ r₂ e₂ hr₂ he₂ }
    obtain ⟨gL, h₁', h₂', h₃', -, h₅'⟩ := hglue₂ q
    exact ⟨_, ⟨⟨gL, h₁', rfl⟩, h₂'⟩, fun a ha => by
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
      exact h₃' l, h₅'⟩

/-- **Unit cycles pass back along band slides.** -/
theorem isBandSlideInvariant_hasUnitCycle (hN : IsNiceBordered L)
    (heL : Injective eL) (hsh : IsShielded L eL) (hA : dA * dA = 0)
    (hA' : IsIdemCompatible (chosenIdem L eL) (chosenIdem L eL) dA)
    (hsplit : ∀ K : AnalyticBorderedDiagram W, (gluedBased L K).IsAdmissible →
      (∀ i, (cappedBased L K i).IsAdmissible) → HasSplitCounts L K eL dA) :
    IsBandSlideInvariant L fun H => HasUnitCycle L H eL dA := by
  intro H Q G hQ hwit hG hβ hzero s j a hs hj ψ u₀ w₀ δ hψ hψK hwin hband
  filter_upwards [eventually_isStep_bandSlide
    ⟨hQ, hwit, hG, hβ, hzero, hs, ⟨a, hj⟩, hψ, hψK, hwin, hband⟩ hN heL hsh hsplit]
    with ε hε
  filter_upwards [hε] with η hη A hx hsum hw hu
  obtain ⟨τ, hstep⟩ := (hη A hx hsum hw).exists
  have := (gluedBased L (Glue.alphaDiagram A hx)).finite_generator
  have := finite_generators (H := Glue.alphaDiagram A hx)
  intro _ _ _
  exact HasUnitCycleWith.of_isStep hu hA hA' hstep

end FloerTheory.BorderedUniqueness.Lower

end FurtherProofs.ImmersedCurves
