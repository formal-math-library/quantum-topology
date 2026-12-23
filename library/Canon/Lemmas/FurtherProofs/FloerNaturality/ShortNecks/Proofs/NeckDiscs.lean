/-
The discs of short necks of index at most zero.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsArea
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.LowDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.SameAreaBound

/-!
# Discs of low index on short necks

A short neck whose path is not positive carries a disc of index at most zero that is not constant.
Its domain is that of a class of the diagram with a constant added, so the disc meets the divisors
of the points of the neck boundedly often and has bounded area.

## Main definitions

* `FurtherProofs.FloerNaturality.ShortNeck.LowDisc`: discs of index at most zero on a short neck.

## Main results

* `FurtherProofs.FloerNaturality.ShortNeck.LowDisc.exists_domain`: the domain.
* `FurtherProofs.FloerNaturality.ncard_stripForm_le`: the crossings of a disc in an open set.
* `FurtherProofs.FloerNaturality.ShortNeck.LowDisc.isNeckStrip`: its strip.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}

/-- The disc of a neck is in one region of the diagram. -/
theorem NeckPlace.source_subset (N : NeckPlace D) {q₀ : D.Surface}
    (hq₀ : q₀ ∈ (N.coord.coord 0).source) : (N.coord.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q₀ := by
  refine IsPreconnected.subset_connectedComponentIn ?_ hq₀ fun q hq =>
    mem_offCurves_of_mem_coord (hc := N.target) (hdis := N.disjoint) hq
  rw [← (N.coord.coord 0).symm_image_target_eq_source, N.target]
  exact (convex_ball _ _).isPreconnected.image _ (N.target ▸ (N.coord.coord 0).continuousOn_symm)

/-- **Crossings in an open set.**  A disc for a path that is the complex structure where a point is
in `W` meets the divisor of a point of `W` at most as often as its domain says. -/
theorem ncard_stripForm_le {Q : D.target.Path D.d} {W : Set D.Surface} (hW : IsOpen W)
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points y, a ∈ W) → ∀ v : Fin D.d → ℂ, Q s y v = Complex.I • v)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Q (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x y φ) {h : D.Surface → ℤ} (hh : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ h)
    {p : D.Surface} (hp : p ∈ W) (hoff : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    {z ∈ Pinch.openStrip | p ∈ points (stripForm u z)}.Finite ∧
      ({z ∈ Pinch.openStrip | p ∈ points (stripForm u z)}.ncard : ℤ) ≤ h p := by
  obtain ⟨-, hu', hcls, -⟩ := id hu
  have hoff' := notMem_of_mem_offCurves hoff
  exact Bubble.finite_and_ncard_preimage_le (S := D.Surface)
    (V := {y : SymmetricProductSpace D.Surface D.d | ∃ a ∈ points y, a ∈ W})
    (Bubble.isOpen_setOf_exists_mem (S := D.Surface) hW) hoff'.1 hoff'.2
    (fun t ⟨j, hj⟩ => ⟨p, mem_points_mk.2 ⟨j, hj⟩, hp⟩) ((hh p hoff _).2 rfl) hu' hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (S := D.Surface) hQ hu)

/-- The points of the band are off the circles. -/
theorem ShortNeck.mem_offCurves (M : ShortNeck N A J U K b P) {p : M.marking.Carrier}
    (hp : p ∈ M.marking.map '' neckBand M.small N.coord b 1) :
    p ∈ offCurves (range ∘ M.diagram.lower) (range ∘ M.diagram.upper) := by
  obtain ⟨_, ⟨q, ⟨hq, hq', -⟩, rfl⟩, rfl⟩ := hp
  rw [offCurves_marked (D := N.model M.shrunk) M.marking]
  refine mem_image_of_mem _ ?_
  show oldMap M.small q ∈ modelOff D M.small
  have hc := M.shrunk.target
  have hdis := disjoint_source_of_shrunk M.shrunk N.disjoint
  by_cases h : q ∈ (M.small.coord 0).source
  · exact neckSet_subset_offCurves (hc := hc) (hdis := hdis) (oldMap_mem_neckSet hq h)
  · exact (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis)
      (mem_oldPiece_source _ hc h)).2 (mem_offCurves_of_mem_coord (hc := N.target)
        (hdis := N.disjoint) hq')

/-- The discs of index at most zero on a short neck, over the generators `x` and `y`. -/
abbrev ShortNeck.LowDisc (M : ShortNeck N A J U K b P) (x y : D.Generator) : Type :=
  FloerNaturality.LowDisc (D := M.diagram) M.path (M.generator x) (M.generator y)

namespace ShortNeck.LowDisc

variable {M : ShortNeck N A J U K b P} {x y : D.Generator} (X : M.LowDisc x y)

/-- **The domain** of a low disc is that of a class of the diagram with a constant added, which adds
to the index.  It is not negative and at most `B`, and the disc is constant if it is zero. -/
theorem exists_domain (hk : D.k = 1) {S : Set D.Generator} {B : ℕ} (hB : HasLowDomainBound D S B)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ (g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hg : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 g)
      (f : D.Surface → ℤ) (μ m : ℤ) (h : M.marking.Carrier → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) f ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) μ ∧
      X.index = μ + 2 * m ∧
      IsDomain (range ∘ M.diagram.lower) (range ∘ M.diagram.upper) X.whitneyClass h ∧
      IsModelDomain D M.small (fun p => f p + m) (h ∘ M.marking.map) ∧
      (∀ q ∈ offCurves (range ∘ M.diagram.lower) (range ∘ M.diagram.upper), 0 ≤ h q ∧ h q ≤ B) ∧
      ((∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p + m = 0) →
        ∀ z, X.disc z = (M.generator x).1) := by
  obtain ⟨h, hh, hh0, hconst⟩ := X.exists_domain_nonneg M.isShortNeck.isPath
  have hμ := X.isMaslovIndex_read
  have hdom := X.isDomain_read hh
  obtain ⟨φ, f, μ, m, hf, hμ₀, hsum, hmod⟩ := exists_class_add hμ hdom
  obtain ⟨⟨g, hg⟩, rfl⟩ := Quot.exists_rep φ
  have hoff : offCurves (range ∘ M.diagram.lower) (range ∘ M.diagram.upper) = M.marking.map ''
    offCurves (range ∘ (N.model M.shrunk).lower) (range ∘ (N.model M.shrunk).upper) :=
      offCurves_marked (D := N.model M.shrunk) M.marking
  refine ⟨g, hg, f, μ, m, h, hf, hμ₀, by rw [hsum, hk, Nat.cast_one, mul_one], hh, hmod,
    fun q hq => ⟨hh0 q hq, ?_⟩, fun h0 => hconst fun q hq => ?_⟩
  · have hle := (hB.model hx hy hμ (X.index_le.trans zero_le_one) hdom fun q hq =>
      hh0 _ (hoff.symm.subset (mem_image_of_mem _ hq))).1
    obtain ⟨q, hq', rfl⟩ := hoff.subset hq
    exact hle q hq'
  · obtain ⟨p, hp, he⟩ := exists_old_eq hq
    exact (he _ _ hmod).trans (h0 p hp)

/-- **The strip of a low disc** is a strip on the neck, which meets the divisors of the points of
the band at most as often as the domain outside says. -/
theorem isNeckStrip {φ : Degeneration.Cls D.lower D.upper x y} {f : D.Surface → ℤ} {m : ℤ}
    {h : M.marking.Carrier → ℤ} {k B : ℕ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hh : IsDomain (range ∘ M.diagram.lower) (range ∘ M.diagram.upper) X.whitneyClass h)
    (hmod : IsModelDomain D M.small (fun p => f p + m) (h ∘ M.marking.map))
    (hB : ∀ q ∈ offCurves (range ∘ M.diagram.lower) (range ∘ M.diagram.upper), h q ≤ B)
    {q₀ : D.Surface} (hq₀ : q₀ ∈ (N.coord.coord 0).source) (hk : f q₀ + m = k) :
    IsNeckStrip M torusLower torusUpper x y (AngleTorus.mk 1 1) (AngleTorus.mk 1 1) k B
      (stripForm X.disc) := by
  obtain ⟨-, hW, -, -⟩ := id X.mem
  obtain ⟨hv, ⟨E, hE, -, hnd⟩, -⟩ := Stab.exists_strip_facts (D := M.diagram)
    (markedData (D := N.model M.shrunk) M.marking M.data) M.isShortNeck.isPath X.mem
  have hmem : AngleTorus.mk 1 1 ∈ range torusUpper ∩ range torusLower :=
    torusUpper_inter_torusLower ▸ mem_singleton _
  refine ⟨fun s => (mk_notMem_torusCoord_source s).1, fun s => (mk_notMem_torusCoord_source s).2,
    hv, ⟨E, hE, hnd⟩, ?_, fun p hp => ?_, hmem, hmem, ?_, ?_⟩
  · exact lintegral_areaDensity_strip_le (D := M.diagram)
      (markedData (D := N.model M.shrunk) M.marking M.data) M.isShortNeck.isPath
      (hasAreaBound_of_diffeomorph M.data.isInvariantI_metric
        (markedData (D := N.model M.shrunk) M.marking M.data).isInvariantI_metric M.marking.map
        (metric_markedData (D := N.model M.shrunk) M.marking M.data) M.isShortNeck.hasAreaBound)
      X.mem fun p hp n hn => (hh p hp n).1 hn ▸ hB p hp
  · obtain ⟨hfin, hle⟩ := ncard_stripForm_le (D := M.diagram)
      (M.marking.map.toHomeomorph.isOpenMap _ (isOpen_neckBand _ _))
      (fun s hs y hy v => M.isShortNeck.eq_I s hs y hy v) X.mem hh hp (M.mem_offCurves hp)
    refine ⟨hfin, Nat.cast_le.1 (hle.trans_eq ?_)⟩
    obtain ⟨-, ⟨a, ⟨ha, has, -⟩, rfl⟩, rfl⟩ := hp
    rw [← hk, ← hf.eq_of_mem_connectedComponentIn
      (fun i => (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed)
      (fun i => (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed)
      (mem_offCurves_of_mem_coord (hc := N.target) (hdis := N.disjoint) hq₀)
      (N.source_subset hq₀ has)]
    exact hmod.old a ha (mem_offCurves_of_mem_coord (hc := N.target) (hdis := N.disjoint) has)
  · rw [← M.coe_generator]
    exact GLUB.tendsto_stripForm_atBot hW
  · rw [← M.coe_generator]
    exact GLUB.tendsto_stripForm_atTop hW

end ShortNeck.LowDisc

end FurtherProofs.FloerNaturality
