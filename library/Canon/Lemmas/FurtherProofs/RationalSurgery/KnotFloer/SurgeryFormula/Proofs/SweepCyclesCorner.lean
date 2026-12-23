/-
The corners of the three moves of a sweep on the second curve are cycles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FlatPairCycles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepPurity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepRow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveQuadruple

/-!
# The cycles at the corners of a sweep

Each move of a sweep has a pair of the second family with the cores, the dipped family or the
pushed one.  The three meet the second curve only beside the opposite radius, at one height for
each residue, and leave a horizontal line free, so the discs of the pair do not jump at the
meridian and every domain has one value out of the tunnels.  So a tuple through all tops is a
cycle of the twisted sums at generic paths, in every multiplicity at once, and the three basepoints
of a step may be any marked points out of the tunnels.

## Main results

* `KnotFloer.SurgeryFormula.IsWaveQuadruple.holdsForGenericPath_cycle_of_hasFlatDiscs`: the cycles
  of a flat pair of a quadruple.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.hasFlatDiscs_comp_graph`: the flat pairs.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_nhds_cycle_first`, `exists_nhds_cycle_second`,
  `exists_nhds_cycle_third`: the cycles of the three steps.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : WindingFrame S (t + 1)}

omit [RiemannSurface S] [Nonempty S] in
/-- A point out of three families and the tunnels is a marked point of two of them. -/
theorem tripleOutside_subset_tunnelOutside {A B C : Fin (t + 1) → Circle → S} :
    tripleOutside F A B C ⊆ tunnelOutside F A B ∩ tunnelOutside F A C := fun x hx =>
  ⟨⟨by
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun k h => hx.1 (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
        fun k h => hx.1 (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩)))⟩, hx.2⟩,
    ⟨by
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun k h => hx.1 (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
        fun k h => hx.1 (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩, hx.2⟩⟩

namespace IsWaveQuadruple

variable {v : Fin 3 → ℝ × ℝ} {γ : Fin 3 → Circle → S} (W : IsWaveQuadruple F v γ)

include W

omit [RiemannSurface S] [Nonempty S] in
/-- Two of the three families are a pair. -/
theorem isMovePair {i j : Fin 3} (hij : i ≠ j) : IsMovePair F (v i) (v j) (γ i) (γ j) where
  small := W.small i
  small' := W.small j
  ne e := hij (W.injective e)
  smooth := W.smooth i
  smooth' := W.smooth j
  misses := W.misses i
  misses' := W.misses j
  crosses := W.crosses i j hij
  preconnected := W.preconnected i
  preconnected' := W.preconnected j

variable {x₀ : S} (hx₀ : ∀ i, x₀ ∉ circleSet (waveFamilies F v γ i))
  (hadm : (W.diagram x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (W.diagram x₀ hx₀))
  (I : MinusParity.SystemInputs)

include hadm Δ I

/-- **The tops of a flat pair are cycles.**  Where the discs of the first two families of waves do
not jump at the meridian, the generators through all tops are cycles at generic paths. -/
theorem holdsForGenericPath_cycle_of_hasFlatDiscs [Fact (1 ≤ (3 : ℝ≥0∞))]
    {A B : Fin (t + 1) → Circle → S} (hA : waveFamily F (v 0) (γ 0) = A)
    (hB : waveFamily F (v 1) (γ 1) = B)
    (hX : IsPreconnected (circleSet (waveFamily F 0 (γ 1)))ᶜ)
    (hflat : ∀ z₀ : Gen A B, HasFlatDiscs F A B z₀) {w : Fin 3 → S} (hw₀ : w 0 = x₀)
    (hw : ∀ k, w k ∈ tunnelOutside F A B) (m : ℕ) :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ x : Gen A B,
        (∀ k, k ≠ F.μ → topPoint F.band (v 0) (v 1) k ∈ SymmetricProductSpace.points x.1) →
        ∀ N y, discSum (twistedValue N m) A B w J x y = 0 := by
  subst hA hB
  have h := W.isMovePair (i := 0) (j := 1) (by decide)
  obtain ⟨Tb, hT⟩ := h.isWavePair.exists_table
  choose G hG hd hP using fun N => holdsForGenericPath_discSum_eq_zero_of_flat Δ I rfl hadm
    (i := 1) (j := 2) (by decide) (T := Tb) (e := Sum.inl) (m₀ := (0 : Fin 1)) (w := w)
    Sum.inl_injective hT.quarter hT.quarter_other hT.closed
    (fun x => hT.choice h.isCurveFamily x.2) IsWaveTable.two_le hw₀ hw (fun k => (hw k).1)
    (fun x y φ f hf p hp p' hp' => h.eq_on_tunnelOutside hX hf
      (hflat x y φ f hf).1 hp hp') N m
  have := (Δ.pairData 1 2 (by decide)).baireSpace_nearlySymmetricPaths
  refine ⟨⋂ N, G N, IsGδ.iInter hG, dense_iInter_of_Gδ hG hd, fun J hJ x hx N y => ?_⟩
  refine hP N J (mem_iInter.1 hJ N) x
    (hT.lowerCount_eq_zero h.isCurveFamily x.2 fun k hk => ?_) y
  rw [IsMovePair.topPoint_tunnelBand]
  exact hx k hk

/-- **The moved tuple of a flat pair is a cycle**, in the form that a move asks for. -/
theorem exists_nhds_cycle_of_hasFlatDiscs [Fact (1 ≤ (3 : ℝ≥0∞))]
    {A B : Fin (t + 1) → Circle → S} (hA : waveFamily F (v 0) (γ 0) = A)
    (hB : waveFamily F (v 1) (γ 1) = B)
    (hX : IsPreconnected (circleSet (waveFamily F 0 (γ 1)))ᶜ)
    (hflat : ∀ z₀ : Gen A B, HasFlatDiscs F A B z₀) {w : Fin 3 → S} (hw₀ : w 0 = x₀)
    (hw : ∀ k, w k ∈ tunnelOutside F A B) {x : Gen A B} {p : S}
    (hx : x.1 = moveTuple F (v 0) (v 1) p) (m : ℕ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun (J : ℝ →
          ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
        J ∈ O → ∀ N y, discSum (twistedValue N m) A B w J x y = 0 := by
  obtain ⟨G, hG, hd, hP⟩ :=
    W.holdsForGenericPath_cycle_of_hasFlatDiscs hx₀ hadm Δ I hA hB hX hflat hw₀ hw m
  refine ⟨univ, univ_mem, G, hG, hd, fun J hJ _ => hP J hJ x fun k hk => ?_⟩
  rw [hx, points_moveTuple]
  exact Multiset.mem_cons_of_mem
    (Multiset.mem_map.2 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩, rfl⟩)

end IsWaveQuadruple

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
  {n : ℤ} {m a : ℕ} {ε b c η φ κ ν ρ' : ℝ} {γ δ : Circle → S} {i : ℤ} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- **The second family and a graph moved off the curve are flat**, if the graph is below a
horizontal line that the map keeps. -/
theorem hasFlatDiscs_comp_graph {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) {h : ℝ → ℝ}
    (hp : Periodic h (2 * π)) (hb : ∀ s, |h s| < 1)
    (hclear : ∀ s, |h s| ≤ 1 / 4 ∨ F.band F.μ (s, h s) ∉ circleSet (fractionalFamily F δ))
    {θ₁ : ℝ} (hθ₁ : |θ₁| ≤ 1 / 4) (hlt : ∀ s, h s < θ₁) {e : S → S} (he : Injective e)
    (hfixδ : ∀ u, e (δ u) = δ u)
    (hfix : ∀ r, e (F.band F.μ (r, θ₁)) = F.band F.μ (r, θ₁))
    (hC : IsCurveFamily (waveFamily F v (e ∘ graphCircle (F.band F.μ) h)))
    (z₀ : Gen (fractionalFamily F δ) (waveFamily F v (e ∘ graphCircle (F.band F.μ) h))) :
    HasFlatDiscs F (fractionalFamily F δ) (waveFamily F v (e ∘ graphCircle (F.band F.μ) h)) z₀ := by
  have hv2 : |v.1| + |v.2| ≤ 1 / 2 := hv.trans (by norm_num)
  have hθ1 : |θ₁| < 1 := hθ₁.trans_lt (by norm_num)
  refine D.second.hasFlatDiscs D.isMiddleCluster hC hθ₁ (fun r hr => ?_) hp (fun u hu => ?_) z₀
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hr
    rcases eq_or_ne k F.μ with rfl | hne
    swap
    · exact band_notMem_wave hv2 _ hne (p := (r, θ₁)) hθ1 hk
    rw [waveFamily_self] at hk
    obtain ⟨w, hw⟩ := hk
    exact (hlt r).ne' (((F.isBand F.μ).mem_range_graphCircle_iff hp hb hθ1).1
      ⟨w, he (hw.trans (hfix r).symm)⟩)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hu
    rcases eq_or_ne k F.μ with rfl | hne
    swap
    · obtain ⟨w, hw⟩ := hk
      obtain ⟨x, rfl⟩ := Circle.exp_surjective w
      rw [waveFamily_exp _ _ hne] at hw
      exact absurd hw (D.second.missesTunnels k hne _
        (((abs_wave_le _ x).trans hv).trans (by norm_num)) _)
    rw [waveFamily_self] at hk
    obtain ⟨w, hw⟩ := hk
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    have hs : graphCircle (F.band F.μ) h (Circle.exp s) = δ (Circle.exp u) :=
      he (hw.trans (hfixδ _).symm)
    rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp)] at hs
    have hθ : |h s| ≤ 1 / 4 := (hclear s).resolve_right fun hn =>
      hn (hs ▸ mem_iUnion.2 ⟨F.μ, Circle.exp u, by rw [fractionalFamily_self]⟩)
    obtain ⟨j, hj⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective (hθ.trans (by norm_num))).1 ⟨Circle.exp u, hs.symm⟩
    refine ⟨j, h s, ⟨(abs_le.1 hθ).1, (hlt s).le⟩,
      D.second.curve.isSmoothEmbedding.isEmbedding.injective ?_, by rw [← hj]⟩
    rw [D.second.apply_strandParam j (hθ.trans (by norm_num)), ← hj, hs]

/-- The second family and the cores are flat. -/
theorem hasFlatDiscs_second_core (z₀ : Gen (fractionalFamily F δ) F.core) :
    HasFlatDiscs F (fractionalFamily F δ) F.core z₀ := by
  have key : ∀ A, waveFamily F (1 / 4, 0) δ = A → ∀ z, HasFlatDiscs F A F.core z := by
    rintro _ rfl z
    exact D.second.hasFlatDiscs_core (by norm_num) z
  exact key _ (waveFamily_translate δ) z₀

variable (hG : IsCurveBand T ι q
    (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G)
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hz : F.zPoint ∈ Z)
  (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
  (hκ : 0 ≤ κ) (hν : 0 < ν) (I : MinusParity.SystemInputs) [Fact (1 ≤ (3 : ℝ≥0∞))]

include hG P hz hfree hκ hν I

/-- **The corners of the first step on the second curve are cycles.** -/
theorem exists_nhds_cycle_first (hκν : κ + ν < 1 / 8) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F ![(1 / 4, 0), 0, dipWave]
        ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)])
      (hp : ∀ l, G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet (waveFamilies F
        ![(1 / 4, 0), 0, dipWave]
        ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] l)),
      (W.diagram _ hp).IsAdmissible → ∀ (Δ : MultiAnalyticData (W.diagram _ hp))
      (x : Gen (fractionalFamily F δ) F.core) (p : S), x.1 = moveTuple F (1 / 4, 0) 0 p →
      ∀ m' : ℕ, ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
        (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun (J : ℝ →
            ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
          J ∈ O → ∀ N y, discSum (twistedValue N m') (fractionalFamily F δ) F.core
            ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
              G (windowParam a₀ δ₀ q 0 (1 / 4), v)] J x y = 0 := by
  obtain ⟨ρ, hρ, -, -, hpts⟩ := D.exists_row hG P hz hfree hκ hν hκν
  refine ⟨ρ, hρ, fun v hv W hp hadm Δ x p hx m' => ?_⟩
  have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
  have hpos : G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∈
      tunnelOutside F (fractionalFamily F δ) F.core :=
    (tripleOutside_subset_tunnelOutside
      (hpts v hv.1.ne' hv' _ rfl).2.2.2.2.2.1).1
  refine W.exists_nhds_cycle_of_hasFlatDiscs hp hadm Δ I (waveFamily_translate δ) waveFamily_core
    (by rw [Matrix.cons_val_one, Matrix.cons_val_zero, waveFamily_core]
        exact F.core_isPreconnected)
    D.hasFlatDiscs_second_core rfl (fun k => ?_) hx m'
  fin_cases k
  exacts [hpos, (tripleOutside_subset_tunnelOutside
    (hpts (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg]) _ rfl).2.2.2.2.2.1).1, hpos]

/-- **The corners of the second step on the second curve are cycles.** -/
theorem exists_nhds_cycle_second (hκν : κ + ν < 1 / 16)
    (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ)) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F
        ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
          ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)])
      (hp : ∀ l, G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet (waveFamilies F
        ![(1 / 4, 0), dipWave, lowWave] ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
          ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] l)),
      (W.diagram _ hp).IsAdmissible → ∀ (Δ : MultiAnalyticData (W.diagram _ hp))
      (x : Gen (fractionalFamily F δ) (dipFamily F κ)) (p : S),
      x.1 = moveTuple F (1 / 4, 0) dipWave p →
      ∀ m' : ℕ, ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
        (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun (J : ℝ →
            ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
          J ∈ O → ∀ N y, discSum (twistedValue N m') (fractionalFamily F δ) (dipFamily F κ)
            ![G (windowParam a₀ δ₀ q 0 (1 / 4), v), G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
              G (windowParam a₀ δ₀ q 0 (1 / 4), v)] J x y = 0 := by
  obtain ⟨ρ, hρ, -, -, hpts⟩ := D.exists_row hG P hz hfree hκ hν (hκν.trans (by norm_num))
  refine ⟨ρ, hρ, fun v hv W hp hadm Δ x p hx m' => ?_⟩
  have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
  obtain ⟨⟨-, hfp⟩, -⟩ := moveHeight_spec κ ν F.s₀
  have hpos : G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∈
      tunnelOutside F (fractionalFamily F δ) (dipFamily F κ) :=
    (tripleOutside_subset_tunnelOutside
      (hpts v hv.1.ne' hv' _ rfl).2.2.2.2.2.2.1).1
  have hfb : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s =>
    ((moveHeight_mem hκ hν.le (hκν.trans (by norm_num)) F.s₀ s).1).trans (by norm_num)
  refine W.exists_nhds_cycle_of_hasFlatDiscs hp hadm Δ I (waveFamily_translate δ) rfl
    (isPreconnected_waveFamily_graph (by simp) hfp fun s =>
      ((moveHeight_mem hκ hν.le (hκν.trans (by norm_num)) F.s₀ s).1).trans (by norm_num))
    (fun z₀ => D.hasFlatDiscs_comp_graph (θ₁ := 1 / 8) (e := id) (by norm_num [dipWave]) hfp hfb
      hclear (by norm_num)
      (fun s => (dipHeight_facts hκ F.s₀ s).1.trans_lt (by norm_num))
      injective_id (fun _ => rfl) (fun _ => rfl)
      (W.isMovePair (i := 0) (j := 1) (by decide)).isCurveFamily' z₀)
    rfl (fun k => ?_) hx m'
  fin_cases k
  exacts [hpos, (tripleOutside_subset_tunnelOutside
    (hpts (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg]) _ rfl).2.2.2.2.2.2.1).1, hpos]

/-- **The corners of the third step on the second curve are cycles.** -/
theorem exists_nhds_cycle_third (hκν : κ + ν < 1 / 16)
    (hclear : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hrad : ∀ r : ℝ, |r| ≤ 1 / 4 → F.band F.μ (F.s₀, r) ∈ Z)
    (hfix : ∀ p ∈ circleSet (fractionalFamily F δ) ∪
      range (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) ∪ halfBands F ∪
      range (graphCircle (F.band F.μ) fun _ => -(1 / 16)), e p = p) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v ∈ Ioc 0 ρ, ∀ (W : IsWaveQuadruple F ![(1 / 4, 0), lowWave, 0]
        ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ])
      (hw : ∀ l, F.wPoint ∉ circleSet (waveFamilies F ![(1 / 4, 0), lowWave, 0]
        ![δ, ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀), F.core F.μ] l)),
      (W.diagram _ hw).IsAdmissible → ∀ (Δ : MultiAnalyticData (W.diagram _ hw))
      (x : Gen (fractionalFamily F δ) (pushedFamily F κ ν e)) (p : S),
      x.1 = moveTuple F (1 / 4, 0) lowWave p →
      ∀ m' : ℕ, ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
        (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun (J : ℝ →
            ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
          J ∈ O → ∀ N y, discSum (twistedValue N m') (fractionalFamily F δ) (pushedFamily F κ ν e)
            ![F.wPoint, G (windowParam a₀ δ₀ q 0 (1 / 4), -v),
              G (windowParam a₀ δ₀ q 0 (1 / 4), v)] J x y = 0 := by
  have hκν8 : κ + ν < 1 / 8 := hκν.trans (by norm_num)
  obtain ⟨ρ, hρ, -, -, hpts⟩ := D.exists_row hG P hz hfree hκ hν hκν8
  refine ⟨ρ, hρ, fun v hv W hw hadm Δ x p hx m' => ?_⟩
  have hv' : |v| ≤ ρ := by rw [abs_of_pos hv.1]; exact hv.2
  obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le hκν8 F.s₀ s
  have hband : ∀ p ∈ halfBands F, e p = p := fun p hp => hfix p (Or.inl (Or.inr hp))
  have hX : IsPreconnected
      (circleSet (waveFamily F 0 (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))ᶜ := by
    rw [waveFamily_comp hband (by simp), HS.circleSet_diffeomorph_comp,
      ← image_compl_eq (f := ⇑e) e.bijective]
    exact (isPreconnected_waveFamily_graph (by simp) hgp fun s =>
      (hm s).2.1.trans (by norm_num)).image _ e.continuous.continuousOn
  refine W.exists_nhds_cycle_of_hasFlatDiscs hw hadm Δ I (waveFamily_translate δ) rfl hX
    (fun z₀ => D.hasFlatDiscs_comp_graph (θ₁ := -(1 / 16)) (by norm_num [lowWave]) hgp
      (fun s => (hm s).2.1.trans (by norm_num)) hclear (by norm_num)
      (fun s => by
        have := (productHeight_mem (δ := ν) hκ hν.le (s - (F.s₀ + π))).2.2
        unfold lowHeight
        linarith)
      e.injective
      (fun u => P.apply_eq_self_family
        (mem_iUnion.2 ⟨F.μ, u, congrFun (fractionalFamily_self δ) u⟩))
      (fun r => hfix _ (Or.inr (((F.isBand F.μ).mem_range_graphCircle_iff
        (f := fun _ => -(1 / 16)) (fun _ => rfl) (fun _ => by norm_num) (by norm_num)).2 rfl)))
      (W.isMovePair (i := 0) (j := 1) (by decide)).isCurveFamily' z₀)
    rfl (fun k => ?_) hx m'
  fin_cases k
  · exact radius_mem_tunnelOutside (r := -(1 / 4)) (by norm_num)
      (fun h => D.segment_notMem (x := -(1 / 4)) (by norm_num) (Or.inr h))
      (P.radius_notMem_pushed hκ hν hκν8 (r := -(1 / 4)) (by norm_num) (hrad _ (by norm_num))).2
  exacts [(tripleOutside_subset_tunnelOutside
      (hpts (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg]) _ rfl).2.2.2.2.2.2.1).2,
    (tripleOutside_subset_tunnelOutside (hpts v hv.1.ne' hv' _ rfl).2.2.2.2.2.2.1).2]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
