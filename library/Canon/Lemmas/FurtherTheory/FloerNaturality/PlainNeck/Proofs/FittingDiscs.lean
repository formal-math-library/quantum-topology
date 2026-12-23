/-
The discs of low index of a diagram are split tuples of every long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.FixedSurface
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.TwistedDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckSource

/-!
# The discs of the diagram fit

Let the discs of index at most one of a path between the generators of a set be regular, and let
them meet the centre of the neck only in the crossing tuples.  Then there is one radius for all of
them, though their classes may be infinitely many: where a disc has no point near the centre the
radius is a distance from it, and elsewhere the disc is near a crossing tuple.

## Main results

* `FurtherTheory.FloerNaturality.SeesCrossings.mem_crossings`: values with a point at the centre.
* `FurtherTheory.FloerNaturality.eventually_isFit_discs`: the radius.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Degeneration

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {G : Set D.Generator}

/-- The values of a disc of low index with a point at the centre are crossing tuples. -/
theorem SeesCrossings.mem_crossings (hcr : SeesCrossings S G) {x y : D.Generator} (hx : x ∈ G)
    (hy : y ∈ G) {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ1 : μ ≤ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) {z : closedBall (0 : ℂ) 1} (hz : S.coord.point 0 ∈ points (u z)) :
    u z ∈ S.crossings := by
  have hW := hu.2.choose
  have hoff : ∀ (g : D.Generator), S.coord.point 0 ∉ points g.1 := fun g h =>
    notMem_source_of_generator S g h (S.coord.point_mem 0)
  rcases eq_or_exists_stripForm_eq hW z with h | h | ⟨ζ, hζ, h⟩
  · exact absurd (h ▸ hz) (hoff x)
  · exact absurd (h ▸ hz) (hoff y)
  · rw [← h] at hz ⊢
    exact hcr x hx y hy φ μ hμ hμ1 u hu ⟨z, ⟨-Complex.I, by simp⟩, fun he =>
      hoff x (by rw [← hW.1 ⟨-Complex.I, by simp⟩ rfl, ← he, ← h]; exact hz)⟩ ζ hζ hz

/-- **The discs of index at most one fit**, with one radius, when they are regular between the
generators of `G`. -/
theorem eventually_isFit_discs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hk : D.k = 1) (hG : ∀ x ∈ G, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ G)
    (hreg : IsLowRegular p G J) (hord : HasDomainOrder D G) (hcr : SeesCrossings S G)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ x : D.Generator, S.IsFit O t x.1) ∧
      ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
        ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ, ∀ z, S.IsFit O t (v z) := by
  have := D.finite_generator
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hgen : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : D.Generator, S.IsFit O t x.1 :=
    (S.eventually_isFit_of_isCompact hO hξ (finite_range fun x : D.Generator => x.1).isCompact
      (by
        rintro - ⟨x, rfl⟩ h
        exact absurd (S.coord.point_mem 0) (notMem_source_of_generator S x h))).mono
      fun t ht x => ht _ ⟨x, rfl⟩
  refine hgen.and ?_
  suffices h : ∀ x y : G, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (φ : Cls D.lower D.upper x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1.1 y.1.1 φ, ∀ z, S.IsFit O t (v z) from
    (eventually_all.2 fun x => eventually_all.2 (h x)).mono fun t ht x hx y hy =>
      ht ⟨x, hx⟩ ⟨y, hy⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  by_contra hnot
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hnot).and_eventually hgen)
  have hbad' := fun n => (hbad n).1
  push Not at hbad'
  choose φ μ hμ hμ1 u hu z hz using hbad'
  -- a constant disc has the value of a generator
  have hne : ∀ n, ∃ z z', u n z ≠ u n z' := fun n => by
    by_contra! hconst
    refine hz n ?_
    rw [hconst (z n) ⟨-Complex.I, by simp⟩, (hu n).2.choose.1 ⟨-Complex.I, by simp⟩ rfl]
    exact (hbad n).2 x
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, -, hv, hlim⟩ := (isNearbyPaths_of_isPath
    (l := (⊤ : Filter ℕ)) (F := fun _ => J) S.good.1 tendsto_const_nhds
    (Eventually.of_forall fun _ => S.good.1)).exists_tendsto_translate A.isTrivialisedFamily_refl
      (empty_subset _) S.good.1 hk hp hp' hG hreg hord hx (i := fun n => n) tendsto_top hμ hμ1 hu
      hne
  -- near the limit all tuples fit
  have hfit : {q : ℝ × SymmetricProductSpace D.Surface D.d | S.IsFit O q.1 q.2} ∈
      𝓝[>] (0 : ℝ) ×ˢ 𝓝ˢ (range v₀) :=
    (isCompact_range v₀.continuous).mem_prod_nhdsSet_of_forall (by
      rintro - ⟨ζ, rfl⟩
      exact S.eventually_isFit hO hξ (hcr.mem_crossings hx hy (hψ 0 ▸ hμ (σ 0)) (hμ1 _) hv₀))
  obtain ⟨T, hT, U, hU, hTU⟩ := Filter.mem_prod_iff.1 hfit
  obtain ⟨V, hV, hvV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨n, hn, hnT⟩ := ((hlim.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hV
    fun ζ _ => hvV ⟨ζ, rfl⟩)).and ((ht.comp hσ.tendsto_atTop).eventually hT)).exists
  obtain ⟨c, hc, h⟩ := (hv n).symm.exists_eq_comp_diskTranslation
  refine hz (σ n) (hTU (mk_mem_prod hnT (hVU ?_)))
  rw [h]
  exact hn (mem_univ (diskTranslation c hc (z (σ n))))

end FurtherTheory.FloerNaturality

end
