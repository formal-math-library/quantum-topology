/-
Short necks of triples and changes of the upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CentredNecks

/-!
# Changes of the upper circles near necks

The necks with a thin triple at the points off a finite set are short necks for the third and first
and for the third and second family as well, over the reversed paths.  Near their paths the discs
over generators with one crossing are those of the given path, and changes of the upper circles
commute with the inclusion.

## Main definitions

* `FurtherProofs.FloerNaturality.HasDiscsAbove`: paths of the stabilised triple with given discs.

## Main results

* `FurtherProofs.FloerNaturality.exists_finite_upperNecks`: the necks and the changes of the upper
  circles.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherTheory.FloerNaturality.Associativity (discs)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Paths near a given one are near it when they are reversed. -/
theorem tendsto_reverse_nearPaths {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j : Fin n} (hij : i ≠ j) (P : D.PathOn) :
    Tendsto (fun (R : D.PathOn) s => R (1 - s)) (nearPaths Δ hij.symm fun s => P (1 - s))
      (nearPaths Δ hij P) := by
  have h := @Continuous.tendsto' _ _ (_) (_) _ (Duality.continuous_reversePath
    𝓘(ℝ, Fin D.d → ℂ) (X := SymmetricProductSpace D.Surface D.d)) (fun s => P (1 - s)) P
      (funext fun s => by simp [Duality.reversePath])
  refine tendsto_inf.2 ⟨h.mono_left nhdsWithin_le_nhds, tendsto_principal.2 ?_⟩
  refine mem_of_superset (inter_mem_inf univ_mem (mem_principal_self _)) fun R hR => ?_
  exact isNearlySymmetricPathFor_comp hR.2 (.inr rfl)

section Discs

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = Metric.ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3}
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) {m : Fin D.k} {S : Set (D.Generator i j)}

variable (m S) in
/-- The path `P` of the model has the discs of `J` between generators with the same crossing. -/
def HasDiscsAbove (J : D.PathOn) (P : (modelMultiDiagram D c hc hdis hδ).PathOn) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (q : AngleTorus) (hq : q ∈ range (δ i) ∩ range (δ j)) (n : ℤ),
    discs (D := modelMultiDiagram D c hc hdis hδ) m P (overGenerator hc hdis hδ x hq)
      (overGenerator hc hdis hδ y hq) n = discs m J x y n

variable {hc hdis}

/-- The discs of the reversed paths. -/
theorem HasCountsAbove.reverse {T : MarkedCircles} {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (h : HasCountsAbove hc hdis T m S (fun s => J (1 - s)) fun s => P (1 - s))
    (hT : T.IsThinTriple) (hij : i ≠ j) :
    HasDiscsAbove hc hdis T.isTorusSystem m (swapSet S) J P := fun x hx y hy q hq n => by
  have h₁ := (h _ hy _ hx q q hq.symm hq.symm (hT.discIndex_self i j q).ge n).1 rfl
  have h₂ := discs_reverse (m := m) hij (fun s => J (1 - s)) (swapGenerator y) (swapGenerator x) n
  have h₃ := discs_reverse (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (m := m) hij
    (fun s => P (1 - s)) (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hq.symm)
    (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hq.symm) n
  simp only [sub_sub_cancel] at h₂ h₃
  exact h₃.trans (h₁.trans h₂.symm)

end Discs

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)}
  {Δ : MultiAnalyticData D} {P Q : D.PathOn}

/-- **Changes of the upper circles near necks off a finite set** commute with the inclusion. -/
theorem exists_finite_upperNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m : Fin D.k}
    {f : Flavour} (hVm : V 0 1 = torsionGenerators D m 0 1)
    (H : IsProductSetting D m f .minus f (swapSet (V 0 2)) (torsionGenerators D m 0 1)
      (swapSet (V 1 2)))
    (htop : ∀ R, Δ.IsRegularPath 3 0 1 (by decide) R → ∃ θ,
      IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) R θ)
    (hP : Δ.IsRegularPath 3 2 0 (by decide) P) (hQ : Δ.IsRegularPath 3 2 1 (by decide) Q) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ N : MultiPlace D,
      (N.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)) →
      N.coord.point 0 ∉ F → ∃ (T : MarkedCircles) (N₁ : MultiPlace D), T.IsThinTriple ∧
        (∃ r ∈ Ioc (0 : ℝ) 1, IsShrunkCoordinate N₁.coord N.coord r) ∧
        ∀ Δ₂ : MultiAnalyticData D, IsSameOff Δ Δ₂ →
        ∀ (σ₁ σ₀ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
          (hσ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₁ y = y)
          (hσ₀ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₀ y = y),
          σ₁ '' range torusLower = range (T.circle 2) →
          σ₁ '' range torusUpper = range (T.circle 0) →
          σ₀ '' range torusLower = range (T.circle 2) →
          σ₀ '' range torusUpper = range (T.circle 1) →
          ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ l ≤ b,
            ∃ (c : BoundaryCoordinates D.Surface 1) (hc : IsShrunkCoordinate c N₁.coord l)
              (Δ' : MultiAnalyticData (N₁.model hc T.isTorusSystem))
              (P' Q' : (N₁.model hc T.isTorusSystem).PathOn),
              (∃ A', IsShortNeck (N₁.pair (show (2 : Fin 3) ≠ 0 by decide)) hc
                (Δ₂.pairData 2 0 (by decide)) P U K b (pulledStructure σ₁)
                (torusMarking (D := D.pair 2 0 (by decide)) hc.target hσ₁) A' P') ∧
              (∃ A', IsShortNeck (N₁.pair (show (2 : Fin 3) ≠ 1 by decide)) hc
                (Δ₂.pairData 2 1 (by decide)) Q U K b (pulledStructure σ₀)
                (torusMarking (D := D.pair 2 1 (by decide)) hc.target hσ₀) A' Q') ∧
              (Δ'.pairData 2 0 (by decide)).IsPath P' ∧ (Δ'.pairData 2 1 (by decide)).IsPath Q' ∧
              (∀ᶠ R in nearPaths Δ' (i := 2) (j := 0) (by decide) P',
                HasDiscsAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem m
                  (swapSet (V 0 2)) P R) ∧
              (∀ᶠ R in nearPaths Δ' (i := 2) (j := 1) (by decide) Q',
                HasDiscsAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem m
                  (swapSet (V 1 2)) Q R) ∧
              ∀ {S₁' : Set ((N₁.model hc T.isTorusSystem).Generator 2 0)}
                {S₃' : Set ((N₁.model hc T.isTorusSystem).Generator 2 1)}
                (h₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem
                  (swapSet (V 0 2)) S₁')
                (h₃ : AreAbove hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem
                  (swapSet (V 1 2)) S₃') {q r : AngleTorus}
                (hq : q ∈ range (T.circle 2) ∩ range (T.circle 0))
                (hr : r ∈ range (T.circle 2) ∩ range (T.circle 1)),
                IsProductSetting (N₁.model hc T.isTorusSystem) m f .minus f S₁'
                  (torsionGenerators (N₁.model hc T.isTorusSystem) m 0 1) S₃' →
                ∀ᶠ R in nearPaths Δ' (i := 2) (j := 0) (by decide) P' ×ˢ
                    nearPaths Δ' (i := 2) (j := 1) (by decide) Q',
                  Δ'.IsRegularPath 3 2 0 (by decide) R.1 → Δ'.IsRegularPath 3 2 1 (by decide) R.2 →
                  ∀ φ φ', IsUpperMap Δ m f H.ne.2.1 P Q φ → IsUpperMap Δ' m f H.ne.2.1 R.1 R.2 φ' →
                    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (swapSet (V 0 2)) f.levels)
                      (pathDifferential m f (swapSet (V 0 2)) P) (lowerLevel (ZMod 2) S₃' f.levels)
                      (pathDifferential (D := N₁.model hc T.isTorusSystem) m f S₃' R.2)
                      (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq))
                      (chainsOn (ZMod 2) f.levels (h₃.lift hr) ∘ₗ φ) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨F, hF, h⟩ := exists_finite_splitNecks hk hn hn' (isRegularPath_reverse hQ)
    (isRegularPath_reverse hP)
  refine ⟨F, hF, fun N hN hNF => ?_⟩
  obtain ⟨T, N₁, J, K, hT, hr, hJ₁, hJ₀, hS⟩ := h N hN hNF
  refine ⟨T, N₁, hT, hr, fun Δ₂ hΔ σ₁ σ₀ hσ₁ hσ₀ h1l h1u h0l h0u => ?_⟩
  obtain ⟨S, hNS, B, C, O, hev⟩ := hS Δ₂ hΔ
  obtain ⟨U₁, hU₁, K₁, hK₁⟩ := exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset h02.symm
    hσ₁ h1l h1u (N₁.pair h02.symm) hNS
  obtain ⟨U₀, hU₀, K₀, hK₀⟩ := exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset h12.symm
    hσ₀ h0l h0u (N₁.pair h12.symm) hNS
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
  obtain ⟨A₁, -, hA₁⟩ := hK₁ B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  obtain ⟨A₀, -, hA₀⟩ := hK₀ B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  replace hA₁ := hA₁ (by decide)
  replace hA₀ := hA₀ (by decide)
  simp only [hJ₀, hJ₁, sub_sub_cancel, hb4] at hA₁ hA₀
  obtain ⟨θ, hθ⟩ := htop (J 0 1) (hΔ.isRegularPath_iff.1 (S.regular_path 0 1 (by decide)))
  refine ⟨√√b ^ 20, (pow_le_pow_of_le_one hneck.pos.le (hneck.lt_half.le.trans (by norm_num))
    (by norm_num : 4 ≤ 20)).trans hb4.le, c, hs, Δ', fun s => J' 0 2 (1 - s),
    fun s => J' 1 2 (1 - s),
    ⟨A₁, { hA₁.mono inter_subset_left with
      toIsNeckData := hA₁.toIsNeckData.mono (le_max_left K₁ K₀) }⟩,
    ⟨A₀, { hA₀.mono inter_subset_right with
      toIsNeckData := hA₀.toIsNeckData.mono (le_max_right K₁ K₀) }⟩,
    isNearlySymmetricPathFor_comp (hneck.path 0 2 (by decide)) (.inr rfl),
    isNearlySymmetricPathFor_comp (hneck.path 1 2 (by decide)) (.inr rfl), ?_, ?_, ?_⟩
  · have key := (tendsto_reverse_nearPaths Δ' h02 (J' 0 2)).eventually
      (eventually_hasCountsAbove hneck hd hT.hasSimpleDiscs hT.hasOldDiscs hk hρ.le (by decide) hn'
        (hT.neg_one_le_discIndex 0 2) (hV 0 2 (by decide)) m)
    rw [hJ₀] at key
    exact key.mono fun R hR => HasCountsAbove.reverse hR hT h02
  · have key := (tendsto_reverse_nearPaths Δ' h12 (J' 1 2)).eventually
      (eventually_hasCountsAbove hneck hd hT.hasSimpleDiscs hT.hasOldDiscs hk hρ.le (by decide) hn'
        (hT.neg_one_le_discIndex 1 2) (hV 1 2 (by decide)) m)
    rw [hJ₁] at key
    exact key.mono fun R hR => HasCountsAbove.reverse hR hT h12
  · intro S₁' S₃' h₁ h₃ q r hq hr H'
    have key := hneck.eventually_upper_comp hsp hd hT hk hρ hn hn' hV hVm hθ hr.symm hq.symm h₁ h₃ H
      H'
    filter_upwards [(((tendsto_reverse_nearPaths Δ' h12 (J' 1 2)).comp tendsto_snd).prodMk
      ((tendsto_reverse_nearPaths Δ' h02 (J' 0 2)).comp tendsto_fst)).eventually key]
      with R hR hR₁ hR₀ φ φ' hφ hφ'
    have := hR (isRegularPath_reverse hR₀) (isRegularPath_reverse hR₁) φ φ'
    simp only [hJ₀, hJ₁, Function.comp, sub_sub_cancel] at this
    exact this (hΔ.isUpperMap hφ) hφ'

end FurtherProofs.FloerNaturality

end
