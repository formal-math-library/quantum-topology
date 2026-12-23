/-
Continuation maps do not depend on the marked points, the open set and the metric.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.ContinuationMap
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.LowStripFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.SegmentTriangles

/-!
# Continuation maps and the data

A family over the strip that is nearly symmetric for one metric between two Hermitian metrics is so
for the metrics near it, when it is constant near the ends of the strip: only a compact part of the
strip is left.  Two data of a diagram are joined by data with the marked points and the open sets of
both, and with the metrics between the two.  So, if for each data the families over the strip
between two paths have one map in homology, it is the same for the two data.

## Main results

* `FurtherProofs.FloerNaturality.eventually_isStripFamily_segment`: families stay families.
* `FurtherProofs.FloerNaturality.segmentData`: the data between two data.
* `FurtherProofs.FloerNaturality.eq_of_isLowStripFamily`: independence of the data.
-/

open scoped Manifold ContDiff ENNReal Polynomial Topology
open Bundle Set Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B B' : Set S} {V V' : Set (SymmetricProductSpace S d)}
  {g g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **A family over the strip is one for all nearby metrics** of a segment. -/
theorem eventually_isStripFamily_segment [CompactSpace S] (hg : IsInvariantI g)
    (hg' : IsInvariantI g') {u₀ : Icc (0 : ℝ) 1}
    (h : IsStripFamily a b B V (segmentMetric g g' u₀) U J J' T K) :
    ∀ᶠ u in 𝓝 u₀, IsStripFamily a b B V (segmentMetric g g' u) U J J' T K := by
  obtain ⟨hK, hst⟩ := h
  obtain ⟨hf, hd, hVo, hdiag, hb, hT, -⟩ := (hst 0 (left_mem_Icc.2 zero_le_one) 0).1.1.1
  have hR : |T| < |T| + 1 := lt_add_one _
  filter_upwards [eventually_forall_isNearlySymmetricPathFor_segment hVo hdiag hg hg'
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(|T| + 1)) (|T| + 1)))
    (J := fun l => K l.1 l.2)
    (hK.2.continuousOn.mono (prod_mono (prod_mono subset_rfl (subset_univ _)) subset_rfl))
    fun l hl => (hst l.1 hl.1 l.2).1.1.2] with u hu
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-(|T| + 1)) (|T| + 1),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V (segmentMetric g g' u) fun _ => K s t :=
    fun s hs t ht => hu (s, t) ⟨hs, ht⟩
  refine ⟨hK, fun s hs t => ⟨⟨⟨⟨hf, hd, hVo, hdiag, hb, hT, isInvariantI_segmentMetric hg hg' u⟩,
    ?_⟩, (hst s hs t).1.2⟩, (hst s hs t).2⟩⟩
  have hT1 := neg_abs_le T
  have hT2 := le_abs_self T
  rcases lt_or_ge t (-(|T| + 1)) with ht | ht
  · rw [(hst s hs t).2.1 (by linarith), ← (hst s hs (-(|T| + 1))).2.1 (by linarith)]
    exact hnear s hs _ ⟨le_rfl, by linarith [abs_nonneg T]⟩
  rcases le_or_gt t (|T| + 1) with ht' | ht'
  · exact hnear s hs t ⟨ht, ht'⟩
  · rw [(hst s hs t).2.2 (by linarith), ← (hst s hs (|T| + 1)).2.2 (by linarith)]
    exact hnear s hs _ ⟨by linarith [abs_nonneg T], le_rfl⟩

/-- A family over the strip is one for fewer marked points and a smaller open set. -/
theorem isStripFamily_of_subset (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hV : V ⊆ V') (hg : g' = g) (hK : IsStripFamily a b B' V' g' U J J' T K) :
    IsStripFamily a b B V g U J J' T K := by
  subst hg
  exact ⟨hK.1, fun s hs t => ⟨⟨⟨h, FarFloer.Sutured.isNearlySymmetricPathFor_mono h.2.2.2.1 hV
    (hK.2 s hs t).1.1.2⟩, (hK.2 s hs t).1.2⟩, (hK.2 s hs t).2⟩⟩

end Surface

variable {D : PointedDiagram}

/-- The data between two data of a diagram: the marked points and the open sets of both, and the
metric at the parameter `u` of the segment between the two metrics. -/
def segmentData (A A' : AnalyticData D) (u : Icc (0 : ℝ) 1) : AnalyticData D where
  marked := A.marked ∪ A'.marked
  nearDiagonal := A.nearDiagonal ∪ A'.nearDiagonal
  metric := segmentMetric A.metric A'.metric u
  isData := isNearlySymmetricData_union A.isData A'.isData
    (isInvariantI_segmentMetric A.metric_mul_I A'.metric_mul_I u)
  meetsEveryRegion x hx := (A.meetsEveryRegion x hx).imp fun _ hz => ⟨Or.inl hz.1, hz.2⟩
  disjoint_closure := by
    rw [closure_union]
    exact disjoint_union_left.2 ⟨A.disjoint_closure, A'.disjoint_closure⟩
  w_mem m := Or.inl (A.w_mem m)

variable {A A' : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T T' : ℝ} {K K' : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The ends of a family over the strip are paths of its data. -/
theorem IsLowStripFamily.isPath (h : IsLowStripFamily A S J J' T K) : A.IsPath J ∧ A.IsPath J' := by
  obtain ⟨N, R, hN, hpath, -⟩ := exists_isPathJoining_of_isStripFamily A h.isStripFamily
  exact ⟨hN.eq_bot (-R) le_rfl ▸ hpath (-R), hN.eq_top R le_rfl ▸ hpath R⟩

/-- **Continuation maps do not depend on the data.**  Let two paths be regular in low index on a set
of generators, and let the families between them have one map in homology for each data.  Then two
families for different data have one map. -/
theorem eq_of_isLowStripFamily (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : FlavourLevels.IsClassClosed D S) (f : Flavour)
    (hanti : FlavourLevels.HasDomainAntichain D S)
    (hstrong : (-1 : ℤ) ∈ f.levels → FlavourLevels.HasStrongDomainAntichain D S)
    (hr : IsLowRegular p S J) (hr' : IsLowRegular p S J')
    (huniq : ∀ (A : AnalyticData D) (T T' : ℝ)
      (K K' : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (g g' : levelHomology (FlavourLevels.setCount D m J S) f.levels →ₗ[(ZMod 2)[X]]
        levelHomology (FlavourLevels.setCount D m J' S) f.levels),
      IsLowStripFamily A S J J' T K → IsLowStripFamily A S J J' T' K' →
      FloerAnalysis.InducesOnHomology (levelMap (stripCount D m K S) f.levels) g →
      FloerAnalysis.InducesOnHomology (levelMap (stripCount D m K' S) f.levels) g' → g = g')
    (h : IsLowStripFamily A S J J' T K) (h' : IsLowStripFamily A' S J J' T' K')
    {g g' : levelHomology (FlavourLevels.setCount D m J S) f.levels →ₗ[(ZMod 2)[X]]
      levelHomology (FlavourLevels.setCount D m J' S) f.levels}
    (hg : FloerAnalysis.InducesOnHomology (levelMap (stripCount D m K S) f.levels) g)
    (hg' : FloerAnalysis.InducesOnHomology (levelMap (stripCount D m K' S) f.levels) g') :
    g = g' := by
  let P : Icc (0 : ℝ) 1 → (levelHomology (FlavourLevels.setCount D m J S) f.levels →ₗ[(ZMod 2)[X]]
      levelHomology (FlavourLevels.setCount D m J' S) f.levels) → Prop := fun u c =>
    ∃ T K, IsLowStripFamily (segmentData A A' u) S J J' T K ∧
      FloerAnalysis.InducesOnHomology (levelMap (stripCount D m K S) f.levels) c
  have hex : ∀ u, ∃ c, P u c := fun u => by
    obtain ⟨K, hK, htr, -⟩ := exists_isStripFamily hk hp hp' hS hr hr'
      (A := segmentData A A' u) (isNearlySymmetricPathFor_union_segment h.isPath.1 h'.isPath.1 u)
      (isNearlySymmetricPathFor_union_segment h.isPath.2 h'.isPath.2 u)
    have hlow : IsLowStripFamily (segmentData A A' u) S J J' 1 K :=
      ⟨hK, fun x _ y _ φ => htr x.1 x.2 y.1 y.2 φ⟩
    obtain ⟨c, hc, -⟩ := exists_bijective_of_isStripFamily hk m hp hp' hS f hanti hstrong hr hr' hK
      hlow.transverse
    exact ⟨c, 1, K, hlow, hc⟩
  obtain ⟨c₀, T₀, K₀, h₀, hc₀⟩ := hex ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨c₁, T₁, K₁, h₁, hc₁⟩ := hex ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hseg : c₀ = c₁ := by
    refine eq_of_segment (P := P) hex ?_ ?_ ⟨T₀, K₀, h₀, hc₀⟩ ⟨T₁, K₁, h₁, hc₁⟩
    · rintro u c c' ⟨T, K, hK, hc⟩ ⟨T', K', hK', hc'⟩
      exact huniq _ _ _ _ _ _ _ hK hK' hc hc'
    · rintro u c ⟨T, K, hK, hc⟩
      exact (eventually_isStripFamily_segment A.metric_mul_I A'.metric_mul_I hK.isStripFamily).mono
        fun u' hu' => ⟨T, K, ⟨hu', hK.transverse⟩, hc⟩
  have e₀ : IsLowStripFamily A S J J' T₀ K₀ :=
    ⟨isStripFamily_of_subset A.isData subset_union_left (segmentMetric_zero _ _) h₀.isStripFamily,
      h₀.transverse⟩
  have e₁ : IsLowStripFamily A' S J J' T₁ K₁ :=
    ⟨isStripFamily_of_subset A'.isData subset_union_right (segmentMetric_one _ _) h₁.isStripFamily,
      h₁.transverse⟩
  exact (huniq _ _ _ _ _ _ _ h e₀ hg hc₀).trans
    (hseg.trans (huniq _ _ _ _ _ _ _ e₁ h' hc₁ hg'))

end FurtherProofs.FloerNaturality

end
