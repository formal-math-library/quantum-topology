/-
The values of the discs over the bigon at a point of the strip.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Dots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ValueCurves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ValueSets

/-!
# Values of the discs over the bigon

In the product with a pair of planes consider the discs whose part in the planes is the bigon in the
second one.  Their values at a point of the strip are a compact set.  If the degree falls by at most
two along them, these values lie on countably many curves of class `C¹`, as the time of the bigon is
a regular condition.  The same holds for discs with a dot, whose degree may fall by one more.

## Main results

* `SeidelSmith.IsConfinedPair.isCompact_sectionValues`: the values are compact.
* `SeidelSmith.IsConfinedPair.exists_sectionCurves`: the values lie on curves.
* `SeidelSmith.IsConfinedPair.isCompact_dottedSectionValues`,
  `SeidelSmith.IsConfinedPair.exists_dottedCurves`: the same for discs with a dot.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace SeidelSmith

section Time

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One condition that changes along the translates of a regular disc is cut out transversally. -/
theorem isRegularAt_of_translate (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hreg : IsRegularOfIndex p Tα Tβ J x y u n)
    {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm u)) {e : Fin 1 → ℝ}
    (he : HasDerivAt (fun t : ℝ => g.value (stripForm (translate t u))) e 0) (h0 : e 0 ≠ 0) :
    g.IsRegularAt p Tα Tβ J x y u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, v, hξ, hv, hve⟩ :=
    MeanCondition.exists_velocity hp hp' hT hJ hu
  replace hve := hve hg
  obtain ⟨Λ, -, hΛ⟩ := MeanCondition.exists_slopeForm hp hp' hc hξ hg
  rw [← hΛ v] at hve
  replace hve := hve.unique he
  refine g.isRegularAt_of_chart hT hJ hp hp' hu hc hξ fun ⟨f, z⟩ => ?_
  obtain ⟨η, rfl⟩ := (hreg Φ Ψ V W ρ R hc ξ hξ).1 f
  refine ⟨η + ((z 0 - Λ η 0) / e 0) • v, Prod.ext (by simp [hv]) ?_⟩
  simp only [← hΛ]
  funext i
  rw [map_add, map_smul, hve, Subsingleton.elim i 0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ h0, add_sub_cancel]

end Time

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- **The time of the bigon** is a condition that is cut out transversally at a regular disc. -/
theorem IsOverBigon.exists_isRegularAt {d n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set (X × PlanePair)}
    {J : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {x y : X × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, X × PlanePair)} {θ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hθ : IsOverBigon θ u) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d + (1 + 1)) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hreg : IsRegularOfIndex p Tα Tβ J x y u n) :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) 1, g.IsDefinedAt (stripForm u) ∧
      (∀ v : C(closedBall (0 : ℂ) 1, X × PlanePair), g.value (stripForm v) = ![bigonTime v]) ∧
        g.IsRegularAt p Tα Tβ J x y u := by
  obtain ⟨g, -, -, hg, hv⟩ := exists_value_eq_bigonTime (d := d)
    (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
  refine ⟨g, hg, hv, isRegularAt_of_translate hp hp' hT hJ hu hreg hg (e := ![1]) ?_ (by simp)⟩
  simp only [hv, (hθ.translate _).bigonTime_eq]
  exact hasDerivAt_pi.2 fun i => by simpa using (hasDerivAt_id' (0 : ℝ)).const_add θ

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ K : Set (X × PlanePair)}
  {J : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] {e : X × PlanePair → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ} {deg : X × PlanePair → ℤ} {N : ℤ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : ℝ × ℝ}
  (h : IsConfinedPair Tα Tβ J e θ gα gβ K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : HasRegularDiscs p Tα Tβ J deg)
include h hp hp' hreg

omit h hp hp' hreg in
/-- Lying over the bigon is a closed condition. -/
theorem isClosed_overBigon : IsClosed {q : (ℝ × ℝ) × (X × PlanePair) |
    q.1 ∈ HeegaardFloer.strip ∧ q.2.2 = (rightCorner, stripForm planeBigon q.1)} :=
  (ContinuousOn.prodMk (by fun_prop) (continuousOn_const.prodMk
    ((StripDisc.continuousOn_stripForm planeBigon).comp continuousOn_fst fun q hq => hq))
      : ContinuousOn (fun q : (ℝ × ℝ) × (X × PlanePair) =>
        (q.2.2, (rightCorner, stripForm planeBigon q.1))) _).preimage_isClosed_of_isClosed
          ((isClosed_Icc.prod isClosed_univ).preimage continuous_fst) isClosed_diagonal

/-- **The values of the discs over the bigon**, at a point of the closed strip, are a compact
set. -/
theorem IsConfinedPair.isCompact_sectionValues (hb : b ∈ HeegaardFloer.strip) :
    IsCompact {m | ∃ x y u, IsDiscBetween Tα Tβ J x y u ∧ deg x - deg y ≤ N ∧
      (∀ z ∈ HeegaardFloer.strip, (stripForm u z).2 = (rightCorner, stripForm planeBigon z)) ∧
        (stripForm u b).1 = m} := by
  convert (h.isCompact_values (N := N) hp hp' hreg isClosed_overBigon hb).image
    continuous_fst using 1
  ext m
  constructor
  · rintro ⟨x, y, u, hu, hN, hz, rfl⟩
    exact ⟨_, ⟨x, y, u, hu, hN, fun z hz' => ⟨hz', hz z hz'⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, u, hu, hN, hz, rfl⟩, rfl⟩
    exact ⟨x, y, u, hu, hN, fun z hz' => (hz z hz').2, rfl⟩

/-- **The values of the discs over the bigon with a dot** on the middle line are a compact set
together with those of the discs without a dot along which the degree falls by two less. -/
theorem IsConfinedPair.isCompact_dottedSectionValues (hb : b ∈ HeegaardFloer.strip)
    {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ} (hcl : IsClosed (H.fibre c))
    (hc : H.IsRegularValue p Tα Tβ J c) :
    IsCompact {m | ∃ x y u, IsDiscBetween Tα Tβ J x y u ∧
      (∀ z ∈ HeegaardFloer.strip, (stripForm u z).2 = (rightCorner, stripForm planeBigon z)) ∧
        (stripForm u b).1 = m ∧ (deg x - deg y ≤ N ∧ (∃ s, stripForm u (1 / 2, s) ∈ H.fibre c) ∨
          deg x - deg y ≤ N - 2)} := by
  convert (h.isCompact_dottedValues (N := N) hp hp' hreg isClosed_overBigon hb H hcl hc).image
    continuous_fst using 1
  ext m
  constructor
  · rintro ⟨x, y, u, hu, hz, rfl, hN⟩
    exact ⟨_, ⟨x, y, u, hu, fun z hz' => ⟨hz', hz z hz'⟩, rfl, hN⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, u, hu, hz, rfl, hN⟩, rfl⟩
    exact ⟨x, y, u, hu, fun z hz' => (hz z hz').2, rfl, hN⟩

/-- The values of discs over translates of the bigon that are cut out by `k` conditions, at a point
that moves with the bigon. -/
private theorem IsConfinedPair.exists_bigonCurves [T2Space X] [SecondCountableTopology X] {k : ℕ}
    {S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hS : ∀ u ∈ S, (∃ s : ℝ, ∀ z ∈ HeegaardFloer.strip,
      (stripForm u z).2 = (rightCorner, stripForm planeBigon (z.1, z.2 + s))) ∧
        ∃ x y, IsDiscBetween Tα Tβ J x y u ∧ deg x - deg y ≤ k + 1 ∧
          ∃ c : MeanCondition (d + (1 + 1)) (X × PlanePair) k, c.IsDefinedAt (stripForm u) ∧
            c.IsRegularAt p Tα Tβ J x y u ∧
              ∀ᶠ v in 𝓝[S] u, c.value (stripForm v) = c.value (stripForm u))
    (hb : b.1 ∈ Icc (0 : ℝ) 1) {f : X × PlanePair → W'}
    (hf : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, W') ∞ f) :
    ∃ γ : ℕ → ℝ → W', (∀ j, ContDiff ℝ 1 (γ j)) ∧ ∀ u ∈ S,
      f (stripForm u (b.1, b.2 - bigonTime u)) ∈ ⋃ j, range (γ j) := by
  have : T2Space (X × PlanePair) := h.isClosedEmbedding.isEmbedding.t2Space
  refine (h.exists_valueCurves (S := S) (k := k) (T := fun u => -bigonTime u) (b := b) hp hp'
    (hreg.hasFredholmDiscs hp hp') (fun u hu x y hxy => ?_) hb hf).imp fun γ hγ =>
      ⟨hγ.1, fun u hu => ?_⟩
  · obtain ⟨⟨s, hs⟩, x', y', hu', hN, c, hc, hcr, hcv⟩ := hS u hu
    obtain rfl : x' = x := (hu'.isWhitneyDisk.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans
      (hxy.isWhitneyDisk.1 _ rfl)
    obtain rfl : y' = y := (hu'.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans
      (hxy.isWhitneyDisk.2.1 _ rfl)
    obtain ⟨n, hn, hd⟩ := hreg x' y' u hxy
    obtain ⟨g, hg, hgv, -⟩ :=
      IsOverBigon.exists_isRegularAt hs hp hp' h.straight h.tamedPath hxy hn
    refine ⟨⟨n, by omega, hn⟩, c, g.map (-.id ℝ _), hc, hcr, hg, ?_⟩
    filter_upwards [nhdsWithin_mono u inter_subset_left hcv, mem_nhdsWithin_of_mem_nhds
      (MeanCondition.eventually_isDefinedAt hg)] with v hv hv2
    rw [g.value_map _ hv2, hgv]
    exact ⟨hv, rfl⟩
  · obtain ⟨-, x, y, hxy, -⟩ := hS u hu
    exact hγ.2 u hu x y hxy

/-- **The values of the discs over the bigon** along which the degree falls by at most two lie on
countably many curves of class `C¹`. -/
theorem IsConfinedPair.exists_sectionCurves [SecondCountableTopology X] (hb : b.1 ∈ Icc (0 : ℝ) 1)
    {f : X × PlanePair → W'} (hf : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, W') ∞ f) :
    ∃ γ : ℕ → ℝ → W', (∀ j, ContDiff ℝ 1 (γ j)) ∧ ∀ x y u, IsDiscBetween Tα Tβ J x y u →
      deg x - deg y ≤ 2 → (∀ z ∈ HeegaardFloer.strip,
        (stripForm u z).2 = (rightCorner, stripForm planeBigon z)) →
          f (stripForm u b) ∈ ⋃ j, range (γ j) := by
  have : T2Space (X × PlanePair) := h.isClosedEmbedding.isEmbedding.t2Space
  have : T2Space X := (isEmbedding_prodMkLeft (rightCorner, rightCorner)).t2Space
  set S := {u | (∃ x y, IsDiscBetween Tα Tβ J x y u ∧ deg x - deg y ≤ 2) ∧
    ∀ z ∈ HeegaardFloer.strip, (stripForm u z).2 = (rightCorner, stripForm planeBigon z)} with hS
  have h0 : ∀ u ∈ S, bigonTime u = 0 := fun u hu =>
    IsOverBigon.bigonTime_eq fun z hz => by simpa using hu.2 z hz
  refine (h.exists_bigonCurves (S := S) (k := 1) (b := b) hp hp' hreg
    (fun u hu => ⟨⟨0, by simpa using hu.2⟩, ?_⟩) hb hf).imp fun γ hγ =>
      ⟨hγ.1, fun x y u hu hN hs => ?_⟩
  · obtain ⟨⟨x, y, hxy, hN⟩, hs⟩ := id hu
    obtain ⟨n, hn, -⟩ := hreg x y u hxy
    obtain ⟨g, hg, hgv, hgr⟩ := IsOverBigon.exists_isRegularAt (θ := 0)
      (fun z hz => by simpa using hs z hz) hp hp' h.straight h.tamedPath hxy hn
    refine ⟨x, y, hxy, hN, g, hg, hgr, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [hgv, hgv, h0 v hv, h0 u hu]
  · have h1 : u ∈ S := ⟨⟨x, y, hu, hN⟩, hs⟩
    simpa [h0 u h1] using hγ.2 u h1

/-- **The values of the discs over the bigon with a dot** on the middle line, along which the degree
falls by at most three, lie on countably many curves of class `C¹` together with those of the discs
without a dot along which it falls by at most two. -/
theorem IsConfinedPair.exists_dottedCurves [SecondCountableTopology X] (hb : b.1 ∈ Icc (0 : ℝ) 1)
    {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}
    (hc : H.IsRegularValue p Tα Tβ J c) {f : X × PlanePair → W'}
    (hf : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, W') ∞ f) :
    ∃ γ : ℕ → ℝ → W', (∀ j, ContDiff ℝ 1 (γ j)) ∧ ∀ x y u, IsDiscBetween Tα Tβ J x y u →
      (∀ z ∈ HeegaardFloer.strip, (stripForm u z).2 = (rightCorner, stripForm planeBigon z)) →
        (deg x - deg y ≤ 3 ∧ (∃ s, stripForm u (1 / 2, s) ∈ H.fibre c) ∨ deg x - deg y ≤ 2) →
          f (stripForm u b) ∈ ⋃ j, range (γ j) := by
  have : T2Space (X × PlanePair) := h.isClosedEmbedding.isEmbedding.t2Space
  have : T2Space X := (isEmbedding_prodMkLeft (rightCorner, rightCorner)).t2Space
  obtain ⟨σ, hσ, hσu⟩ := h.exists_sectionCurves hp hp' hreg hb hf
  obtain ⟨γ, hγ, hγu⟩ : ∃ γ : ℕ → ℝ → W', (∀ j, ContDiff ℝ 1 (γ j)) ∧
      ∀ u ∈ {u | (∃ x y, IsDiscBetween Tα Tβ J x y u ∧ deg x - deg y ≤ 3) ∧
        (∃ s : ℝ, ∀ z ∈ HeegaardFloer.strip,
          (stripForm u z).2 = (rightCorner, stripForm planeBigon (z.1, z.2 + s))) ∧
            stripForm u PointCondition.centre ∈ H.fibre c},
        f (stripForm u (b.1, b.2 - bigonTime u)) ∈ ⋃ j, range (γ j) := by
    refine h.exists_bigonCurves (k := 2) hp hp' hreg (fun u hu => ⟨hu.2.1, ?_⟩) hb hf
    obtain ⟨⟨x, y, hxy, hN⟩, -, huc⟩ := hu
    have hr := hc x y u hxy huc
    obtain ⟨Φ, Ψ, V, O, ρ, R, hΦ, ξ, hξ⟩ := h.straight.exists_sectionChart h.tamedPath p
      hxy.left_mem hxy.right_mem hxy.isWhitneyDisk hxy.isHolomorphicDisk
    refine ⟨x, y, hxy, hN, H.mean, hr.isDefinedAt_mean hΦ hξ huc.1, hr.mean huc.1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [PointCondition.value_mean, PointCondition.value_mean, hv.2.2.2, huc.2]
  refine ⟨fun j => (Equiv.natSumNatEquivNat.symm j).elim γ σ, fun j =>
    Sum.rec (motive := fun j => ContDiff ℝ 1 (Sum.elim γ σ j)) hγ hσ _, fun x y u hu hs hN => ?_⟩
  rw [Equiv.natSumNatEquivNat.symm.surjective.iUnion_comp fun j => range (j.elim γ σ),
    iUnion_sum]
  obtain ⟨hN, s, hsc⟩ | hN := hN
  · left
    have h1 := IsOverBigon.translate (θ₀ := 0) (fun z hz => by simpa using hs z hz) s
    have h2 := hγu (translate s u) ⟨⟨x, y, hu.translate h.tamedPath.1 s, hN⟩, ⟨_, h1⟩, by
      rw [NICE.stripForm_translate s u PointCondition.centre_mem_strip]
      simpa [PointCondition.centre] using hsc⟩
    rw [h1.bigonTime_eq, NICE.stripForm_translate s u (q := (b.1, b.2 - (0 + s)))
      ⟨hb, mem_univ _⟩] at h2
    simpa using h2
  · exact Or.inr (hσu x y u hu hN hs)

end SeidelSmith
