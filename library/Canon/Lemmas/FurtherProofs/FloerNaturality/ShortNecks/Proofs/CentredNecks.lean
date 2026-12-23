/-
Short necks of triples at every point off a finite set.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MetricChange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialJoined
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNecksOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TripleNeck
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinNecks

/-!
# Necks at every point off a finite set

Let a triple of families have one basepoint and bounded domains of low index.  For two regular paths
all centres of discs in which the structures are the complex structure, off a finite set, are
centres of smaller discs at which there are long necks with a thin triple, whose polygons of low
index are pairs.  For all small sizes `b` they are short necks for the second and third and for the
first and third family, and changes of the lower circles commute with the inclusion.

## Main results

* `FurtherProofs.FloerNaturality.exists_finite_splitNecks`: the necks.
* `FurtherProofs.FloerNaturality.exists_finite_lowerNecks`: the changes of the lower circles.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)}
  {Δ : MultiAnalyticData D} {P Q : D.PathOn}

/-- **Necks off a finite set**, also for data with another metric where the structures are the
complex structure. -/
theorem exists_finite_splitNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hP : Δ.IsRegularPath 3 1 2 (by decide) P) (hQ : Δ.IsRegularPath 3 0 2 (by decide) Q) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ N : MultiPlace D,
      (N.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)) →
      N.coord.point 0 ∉ F → ∃ (T : MarkedCircles) (N₁ : MultiPlace D)
        (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn), T.IsThinTriple ∧
        (∃ r ∈ Ioc (0 : ℝ) 1, IsShrunkCoordinate N₁.coord N.coord r) ∧ J 1 2 = P ∧ J 0 2 = Q ∧
        ∀ Δ₂, IsSameOff Δ Δ₂ → ∃ S : TripleSetup Δ₂ J K V T, N₁.coord = S.coord ∧
          S.HasSplitNecks := by
  obtain ⟨J, K, F, hJP, hJQ, hF, h⟩ := exists_finite_thinNecks Δ hk hn hn' hP hQ
  refine ⟨F, hF, fun N hN hNF => ?_⟩
  obtain ⟨T, S, r, hT, hr, -, hS⟩ := h N.coord ⟨N.target, N.disjoint, hN⟩ hNF
  exact ⟨T, ⟨S.coord, S.target, S.disjoint⟩, J, K, hT, ⟨r, ⟨hr.pos, hr.le_one⟩, hr⟩, hJP, hJQ,
    fun Δ₂ hΔ => ⟨hΔ.tripleSetup S, rfl, hS _⟩⟩

/-- **Changes of the lower circles near necks off a finite set** commute with the inclusion. -/
theorem exists_finite_lowerNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m : Fin D.k}
    {f : Flavour} (hVm : V 0 1 = torsionGenerators D m 0 1)
    (H : IsProductSetting D m .minus f f (torsionGenerators D m 0 1) (V 1 2) (V 0 2))
    (htop : ∀ R, Δ.IsRegularPath 3 0 1 (by decide) R → ∃ θ,
      IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) R θ)
    (hP : Δ.IsRegularPath 3 1 2 (by decide) P) (hQ : Δ.IsRegularPath 3 0 2 (by decide) Q) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ N : MultiPlace D,
      (N.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)) →
      N.coord.point 0 ∉ F → ∃ (T : MarkedCircles) (N₁ : MultiPlace D), T.IsThinTriple ∧
        (∃ r ∈ Ioc (0 : ℝ) 1, IsShrunkCoordinate N₁.coord N.coord r) ∧
        ∀ Δ₂ : MultiAnalyticData D, IsSameOff Δ Δ₂ →
        ∀ (σ₁ σ₀ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
          (hσ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₁ y = y)
          (hσ₀ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₀ y = y),
          σ₁ '' range torusLower = range (T.circle 1) →
          σ₁ '' range torusUpper = range (T.circle 2) →
          σ₀ '' range torusLower = range (T.circle 0) →
          σ₀ '' range torusUpper = range (T.circle 2) →
          ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ l ≤ b,
            ∃ (c : BoundaryCoordinates D.Surface 1) (hc : IsShrunkCoordinate c N₁.coord l)
              (Δ' : MultiAnalyticData (N₁.model hc T.isTorusSystem))
              (P' Q' : (N₁.model hc T.isTorusSystem).PathOn),
              (∃ A', IsShortNeck (N₁.pair (show (1 : Fin 3) ≠ 2 by decide)) hc
                (Δ₂.pairData 1 2 (by decide)) P U K b (pulledStructure σ₁)
                (torusMarking (D := D.pair 1 2 (by decide)) hc.target hσ₁) A' P') ∧
              (∃ A', IsShortNeck (N₁.pair (show (0 : Fin 3) ≠ 2 by decide)) hc
                (Δ₂.pairData 0 2 (by decide)) Q U K b (pulledStructure σ₀)
                (torusMarking (D := D.pair 0 2 (by decide)) hc.target hσ₀) A' Q') ∧
              (Δ'.pairData 1 2 (by decide)).IsPath P' ∧ (Δ'.pairData 0 2 (by decide)).IsPath Q' ∧
              ∀ {S₂' : Set ((N₁.model hc T.isTorusSystem).Generator 1 2)}
                {S₃' : Set ((N₁.model hc T.isTorusSystem).Generator 0 2)}
                (h₂ : AreAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem
                  (V 1 2) S₂')
                (h₃ : AreAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem
                  (V 0 2) S₃') {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
                (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)),
                IsProductSetting (N₁.model hc T.isTorusSystem) m .minus f f
                  (torsionGenerators (N₁.model hc T.isTorusSystem) m 0 1) S₂' S₃' →
                ∀ᶠ R in nearPaths Δ' (i := 1) (j := 2) (by decide) P' ×ˢ
                    nearPaths Δ' (i := 0) (j := 2) (by decide) Q',
                  Δ'.IsRegularPath 3 1 2 (by decide) R.1 → Δ'.IsRegularPath 3 0 2 (by decide) R.2 →
                  ∀ φ φ', IsLowerMap Δ m f H.ne.1 P Q φ → IsLowerMap Δ' m f H.ne.1 R.1 R.2 φ' →
                    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (V 1 2) f.levels)
                      (pathDifferential m f (V 1 2) P) (lowerLevel (ZMod 2) S₃' f.levels)
                      (pathDifferential (D := N₁.model hc T.isTorusSystem) m f S₃' R.2)
                      (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₂.lift hq))
                      (chainsOn (ZMod 2) f.levels (h₃.lift hr) ∘ₗ φ) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨F, hF, h⟩ := exists_finite_splitNecks hk hn hn' hP hQ
  refine ⟨F, hF, fun N hN hNF => ?_⟩
  obtain ⟨T, N₁, J, K, hT, hr, rfl, rfl, hS⟩ := h N hN hNF
  refine ⟨T, N₁, hT, hr, fun Δ₂ hΔ σ₁ σ₀ hσ₁ hσ₀ h1l h1u h0l h0u => ?_⟩
  obtain ⟨S, hNS, B, C, O, hev⟩ := hS Δ₂ hΔ
  obtain ⟨U₁, hU₁, K₁, hK₁⟩ := exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset h12 hσ₁
    h1l h1u (N₁.pair h12) hNS
  obtain ⟨U₀, hU₀, K₀, hK₀⟩ := exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset h02 hσ₀
    h0l h0u (N₁.pair h02) hNS
  obtain ⟨ρ, hev⟩ := hev.exists
  refine ⟨U₁ ∩ U₀, inter_mem hU₁ hU₀, max K₁ K₀, ?_⟩
  have hlim : Tendsto (fun b : ℝ => √√b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto' 0 0 (by simp)),
      eventually_mem_nhdsWithin.mono fun b hb => Real.sqrt_pos.2 (Real.sqrt_pos.2 hb)⟩
  filter_upwards [hlim.eventually hev, self_mem_nhdsWithin] with b
    ⟨hρ, χ, c, hc, hdis, β, Δ', J', K', Θ, hneck, hd, hsp⟩ hb
  have hb4 : √√b ^ 4 = b := by
    rw [show √√b ^ 4 = (√√b ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]
  have hs : IsShrunkCoordinate c N₁.coord (√√b ^ 20) := hNS ▸ hneck.shrunk
  obtain ⟨A₁, hA₁, -⟩ := hK₁ B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  obtain ⟨A₀, hA₀, -⟩ := hK₀ B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  rw [hb4] at hA₁ hA₀
  obtain ⟨θ, hθ⟩ := htop (J 0 1) (hΔ.isRegularPath_iff.1 (S.regular_path 0 1 (by decide)))
  refine ⟨√√b ^ 20, (pow_le_pow_of_le_one hneck.pos.le (hneck.lt_half.le.trans (by norm_num))
    (by norm_num : 4 ≤ 20)).trans hb4.le, c, hs, Δ', J' 1 2, J' 0 2,
    ⟨A₁, { (hA₁ (by decide)).mono inter_subset_left with
      toIsNeckData := (hA₁ (by decide)).toIsNeckData.mono (le_max_left K₁ K₀) }⟩,
    ⟨A₀, { (hA₀ (by decide)).mono inter_subset_right with
      toIsNeckData := (hA₀ (by decide)).toIsNeckData.mono (le_max_right K₁ K₀) }⟩,
    hneck.path 1 2 (by decide), hneck.path 0 2 (by decide), ?_⟩
  intro S₂' S₃' h₂ h₃ q r hq hr H'
  filter_upwards [hneck.eventually_lower_comp hsp hd hT hk hρ hn hn' hV hVm hθ hq hr h₂ h₃ H H']
    with R hR h₁ h₀ φ φ' hφ hφ'
  exact hR h₁ h₀ φ φ' (hΔ.isLowerMap hφ) hφ'

end FurtherProofs.FloerNaturality

end
