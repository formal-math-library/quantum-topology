/-
A stabilisation edge is a bend of the sides up to an isotopy near its ball.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.FlatChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.PlacedIn
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.EdgeBend
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Stabilisation edges are bends

A placed stabilisation changes the diagram inside a chart ball, whose sphere may touch the
surfaces. The lower handlebody of the new diagram is, up to an isotopy with support near the ball,
the standard bend of the old one in a chart near the ball.  The ball misses the basepoint.

## Main results

* `FurtherProofs.StabilisationBall.exists_isPlacementBall`: the ball.
* `FurtherProofs.StabilisationBall.exists_isGenusChart_of_isPlacedBy`.
* `FurtherProofs.StabilisationBall.exists_isBendIn_of_isPlacedBy`.
* `FurtherProofs.StabilisationBall.exists_isBendIn_of_isStretchedStabilisation`.
-/

noncomputable section

open Set Metric Filter Function Topology FloerAnalysis HeegaardFloer WaldhausenSphere
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
  {K : StabilisationDatum D J}

/-- The disc at which the sum is formed is smoothly embedded with a collar. -/
theorem exists_oldDisc (K : StabilisationDatum D J) :
    ∃ r : ℝ, 1 < r ∧ ball 0 r ⊆ K.chart.target ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => D.inclusion (K.chart.symm z)) (ball 0 r) ∧
      InjOn (fun z => D.inclusion (K.chart.symm z)) (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r,
        Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => D.inclusion (K.chart.symm z)) z) := by
  have hD := D.isDiagram.complexStructure
  obtain ⟨δ, hδ, hδt⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    K.chart.open_target K.closedBall_subset
  rw [thickening_closedBall hδ zero_le_one] at hδt
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ K.chart.symm K.chart.target :=
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn K.chart.open_target
      ((contMDiffOn_symm_of_mem_maximalAtlas K.chart_mem).mdifferentiableOn (by simp))
  have hs' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ K.chart K.chart.source :=
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn K.chart.open_source
      ((contMDiffOn_of_mem_maximalAtlas K.chart_mem).mdifferentiableOn (by simp))
  refine ⟨δ + 1, by linarith, hδt, hD.contMDiff.comp_contMDiffOn (hs.mono hδt), fun z hz z' hz' h =>
    K.chart.symm.injOn (hδt hz) (hδt hz') (hD.isEmbedding.injective h), fun z hz => ?_⟩
  have hl := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn K.chart.symm hs hs' (hδt hz)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion (K.chart.symm z) :=
    (hD.contMDiff _).mdifferentiableAt (by simp)
  rw [show (fun z => D.inclusion (K.chart.symm z)) = D.inclusion ∘ K.chart.symm from rfl,
    mfderiv_comp z h1 (hl.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hD.injective_mfderiv _).comp (hl.mfderivToContinuousLinearEquiv (by simp)).injective

/-- **The flat ball of a placed stabilisation.**  In each neighbourhood of the ball of a placement is
another one, inside a chart onto space which shows the new side as a torus with a hole. -/
theorem exists_isPlacementBall {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    (hp : K.IsPlacedBy ε D' J' h) {k k' : X.carrier → ℝ} (hk : IsFreeSplitting k)
    (hkl : ∀ x, x ∈ D.lowerBody ↔ k x ≤ 0) (hku : ∀ x, x ∈ D.upperBody ↔ 0 ≤ k x)
    (hk' : IsFreeSplitting k') (hkl' : ∀ x, x ∈ D'.lowerBody ↔ k' x ≤ 0)
    (hku' : ∀ x, x ∈ D'.upperBody ↔ 0 ≤ k' x) :
    ∃ B : Set X.carrier, IsCompact B ∧
      B ∩ range D.inclusion = D.inclusion '' (K.chart.symm '' closedBall 0 1) ∧
      ∀ O, IsOpen O → B ⊆ O →
        ∃ (ψ c : OpenPartialHomeomorph X.carrier Space) (κ : Space → ℝ), IsGenusChart ψ κ k k' ∧
          ψ.source ⊆ O ∧ IsPlacementBall (D' := D') K ε h c ∧
          c.symm '' closedBall 0 1 ⊆ ψ.source := by
  have hkz : ∀ x, x ∈ range D.inclusion ↔ k x = 0 := fun x => by
    rw [D.isDiagram.complexStructure.range_eq, mem_inter_iff, hkl, hku, ← le_antisymm_iff]
  have hkz' : ∀ x, x ∈ range D'.inclusion ↔ k' x = 0 := fun x => by
    rw [D'.isDiagram.complexStructure.range_eq, mem_inter_iff, hkl', hku', ← le_antisymm_iff]
  obtain ⟨c, hc, hb, hdisc, hfix, -, hlow, hup⟩ := hp.2.2.2.2.2.2
  refine ⟨c.symm '' closedBall 0 1, (isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono hb), hdisc, fun O hO hBO => ?_⟩
  obtain ⟨r, hr, hrt, hd, hdi, hdm⟩ := exists_oldDisc K
  have hsign : ∀ x ∉ c.symm '' closedBall 0 1, SignType.sign (k x) = SignType.sign (k' x) := by
    intro x hx
    have h1 : k' x ≤ 0 ↔ k x ≤ 0 := by
      rw [← hkl, ← hkl']
      exact ⟨fun h => (hlow.le ⟨h, hx⟩).1, fun h => (hlow.ge ⟨h, hx⟩).1⟩
    have h2 : 0 ≤ k' x ↔ 0 ≤ k x := by
      rw [← hku, ← hku']
      exact ⟨fun h => (hup.le ⟨h, hx⟩).1, fun h => (hup.ge ⟨h, hx⟩).1⟩
    rcases lt_trichotomy (k x) 0 with h | h | h
    · rw [sign_neg h, sign_neg (not_le.1 fun h' => (h2.1 h').not_gt h)]
    · rw [h, le_antisymm (h1.2 h.le) (h2.2 h.ge)]
    · rw [sign_pos h, sign_pos (not_le.1 fun h' => (h1.1 h').not_gt h)]
  have hdisc' : c.symm '' closedBall 0 1 ∩ {x | k x = 0} =
      (fun z => D.inclusion (K.chart.symm z)) '' closedBall 0 1 := by
    rw [show {x | k x = 0} = range D.inclusion from ext fun x => (hkz x).symm, hdisc, image_image]
  obtain ⟨c₂, hc₂, hsO, hb₂, hflat, hsame, hdisc₂, hdn⟩ :=
    FloerNaturality.FlatBall.exists_flat_chart hc hb hk.contMDiff hk'.contMDiff hk.regular
      hk'.regular hsign hr hd hdi hdm (fun z _ => (hkz _).1 (mem_range_self _)) hdisc' hO hBO
  have hmem : ∀ x, x ∈ c₂.symm '' closedBall 0 1 ↔ x ∈ c₂.source ∧ ‖c₂ x‖ ≤ 1 := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨c₂.map_target (hb₂ hy), ?_⟩
      rw [c₂.right_inv (hb₂ hy)]
      exact mem_closedBall_zero_iff.1 hy
    · rintro ⟨hx, hx1⟩
      exact ⟨c₂ x, mem_closedBall_zero_iff.2 hx1, c₂.left_inv hx⟩
  have hpos : ∀ {a b : ℝ}, SignType.sign a = SignType.sign b → (0 < a ↔ 0 < b) ∧ (a = 0 ↔ b = 0) ∧
      (a < 0 ↔ b < 0) := fun {a b} h =>
    ⟨by rw [← sign_eq_one_iff, h, sign_eq_one_iff], by rw [← sign_eq_zero_iff, h, sign_eq_zero_iff],
      by rw [← sign_eq_neg_one_iff, h, sign_eq_neg_one_iff]⟩
  have hflat' : ∀ x ∈ c₂.source, 1 ≤ ‖c₂ x‖ → SignType.sign (k x) = SignType.sign (c₂ x 2) ∧
      SignType.sign (k' x) = SignType.sign (c₂ x 2) := fun x hx hx1 => by
    have := hflat (c₂ x) (c₂.map_source hx) hx1
    rwa [c₂.left_inv hx] at this
  obtain ⟨ψ, κ, hψ, hsub, hin⟩ := exists_isGenusChart_of_flatBall hp hc₂ hb₂
    ⟨hk.contMDiff, hk.regular, fun x hx h1 => (hpos (hflat' x hx h1).1).1,
      fun x hx h1 => (hpos (hflat' x hx h1).1).2.1⟩
    ⟨hk'.contMDiff, hk'.regular, fun x hx h1 => (hpos (hflat' x hx h1).2).1,
      fun x hx h1 => (hpos (hflat' x hx h1).2).2.1⟩ hkz hkz' (by
        rw [← hdisc₂]
        ext x
        rw [mem_inter_iff, hmem, and_assoc]
        rfl) (fun z hz => hdn z (mem_closedBall_zero_iff.1 hz)) fun x hx => by
          have h1 := hpos (hsame x fun h => hx ((hmem x).1 h))
          exact ⟨h1.2.2.symm, h1.2.1.symm⟩
  have hnew : ∀ x ∉ c₂.symm '' closedBall 0 1, x ∈ range D'.inclusion → ∃ y, D.inclusion y = x ∧
      y ∉ K.chart.symm '' closedBall 0 1 := fun x h1 hx => by
    obtain ⟨y, rfl⟩ := (hkz x).2 ((hpos (hsame x h1)).2.1.2 ((hkz' x).1 hx))
    refine ⟨y, rfl, fun hy => h1 ?_⟩
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hdisc₂.ge ⟨z, hz, rfl⟩).1
  refine ⟨ψ, c₂, κ, hψ, hsub.trans hsO, ⟨hc₂, hb₂, ?_, fun q hq => ?_, ?_, ?_⟩,
    fun x hx => hin x ((hmem x).1 hx).1 ((hmem x).1 hx).2⟩
  · rw [show range D.inclusion = {x | k x = 0} from ext hkz, hdisc₂, image_image]
  · by_contra hn
    obtain ⟨y, hy, hyd⟩ := hnew _ hn (mem_range_self _)
    refine hq ⟨y, hyd, h.injective (D'.isDiagram.complexStructure.isEmbedding.injective ?_)⟩
    exact (hfix y hyd).trans hy
  · ext x
    simp only [Set.mem_sdiff, hkl, hkl', and_congr_left_iff]
    exact fun hx => by rw [← not_lt, ← not_lt, (hpos (hsame x hx)).1]
  · ext x
    simp only [Set.mem_sdiff, hku, hku', and_congr_left_iff]
    exact fun hx => by rw [← not_lt, ← not_lt, (hpos (hsame x hx)).2.2]

/-- **The chart of a placed stabilisation.**  The ball of the placement meets the old surface in
the disc at which the sum is formed.  In each neighbourhood of it is a chart onto space which
contains the new part of the surface and shows the new side as a torus with a hole. -/
theorem exists_isGenusChart_of_isPlacedBy {ε : Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum ε ≃ₜ D'.Surface} (hp : K.IsPlacedBy ε D' J' h) {k k' : X.carrier → ℝ}
    (hk : IsFreeSplitting k) (hkl : ∀ x, x ∈ D.lowerBody ↔ k x ≤ 0)
    (hku : ∀ x, x ∈ D.upperBody ↔ 0 ≤ k x) (hk' : IsFreeSplitting k')
    (hkl' : ∀ x, x ∈ D'.lowerBody ↔ k' x ≤ 0) (hku' : ∀ x, x ∈ D'.upperBody ↔ 0 ≤ k' x) :
    ∃ B : Set X.carrier, IsCompact B ∧
      B ∩ range D.inclusion = D.inclusion '' (K.chart.symm '' closedBall 0 1) ∧
      ∀ O, IsOpen O → B ⊆ O →
        ∃ (ψ : OpenPartialHomeomorph X.carrier Space) (κ : Space → ℝ), IsGenusChart ψ κ k k' ∧
          ψ.source ⊆ O ∧
          range D'.inclusion \ D.inclusion '' (K.chart.symm '' closedBall 0 1)ᶜ ⊆ ψ.source := by
  obtain ⟨B, hB, hdisc, H⟩ := exists_isPlacementBall hp hk hkl hku hk' hkl' hku'
  refine ⟨B, hB, hdisc, fun O hO hBO => ?_⟩
  obtain ⟨ψ, c, κ, hψ, hψO, hc, hcψ⟩ := H O hO hBO
  refine ⟨ψ, κ, hψ, hψO, ?_⟩
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  obtain ⟨q, rfl⟩ := h.surjective y
  refine hcψ (hc.mem_ball q ?_)
  rintro ⟨x, hx, rfl⟩
  exact hy ⟨x, hx, (hp.2.2.2.2.2.2.choose_spec.2.2.2.1 x hx).symm⟩

/-- **A placed stabilisation is a bend** of the sides up to an isotopy near its ball. -/
theorem exists_isBendIn_of_isPlacedBy {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    (hp : K.IsPlacedBy ε D' J' h) :
    ∃ B : Set X.carrier, IsCompact B ∧ D.inclusion D.basepoint ∉ B ∧ ∀ O, IsOpen O → B ⊆ O →
      ∃ (ψ : OpenPartialHomeomorph X.carrier Space) (V : Set X.carrier)
        (Φ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (L : Set X.carrier),
        ψ.source ⊆ O ∧ IsBendIn ψ (interior D.lowerBody) V ∧ IsCompact L ∧ L ⊆ ψ.source ∧
        IsIsotopyOn L ∅ Φ ∧ Φ 1 '' V = interior D'.lowerBody := by
  obtain ⟨k, hk, hkl, hku, hki, -⟩ := exists_isFreeSplitting_sides D
  obtain ⟨k', hk', hkl', hku', hki', -⟩ := exists_isFreeSplitting_sides D'
  obtain ⟨B, hB, hdisc, H⟩ := exists_isGenusChart_of_isPlacedBy hp hk hkl hku hk' hkl' hku'
  refine ⟨B, hB, fun hw => ?_, fun O hO hBO => ?_⟩
  · obtain ⟨y, hy, hyw⟩ := hdisc.le ⟨hw, mem_range_self _⟩
    rw [D.isDiagram.complexStructure.isEmbedding.injective hyw] at hy
    exact disjoint_left.1 K.disjoint_disc hy (.inr rfl)
  · obtain ⟨ψ, κ, hψ, hsub, -⟩ := H O hO hBO
    obtain ⟨ψ', V, Φ, L, hψ', -, hV, hL, hLψ, hΦ, hΦV⟩ := hψ.exists_isBendIn hk'
    rw [show interior D.lowerBody = {x | k x < 0} from ext hki,
      show interior D'.lowerBody = {x | k' x < 0} from ext hki']
    exact ⟨ψ', V, Φ, L, hψ' ▸ hsub, hV, hL, hψ' ▸ hLψ, hΦ, hΦV⟩

/-- **A stretched stabilisation is a bend** of the sides up to an isotopy near its ball. -/
theorem exists_isBendIn_of_isStretchedStabilisation {ε : ℝ}
    (hs : IsStretchedStabilisation K ε D' J') :
    ∃ B : Set X.carrier, IsCompact B ∧ D.inclusion D.basepoint ∉ B ∧ ∀ O, IsOpen O → B ⊆ O →
      ∃ (ψ : OpenPartialHomeomorph X.carrier Space) (V : Set X.carrier)
        (Φ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (L : Set X.carrier),
        ψ.source ⊆ O ∧ IsBendIn ψ (interior D.lowerBody) V ∧ IsCompact L ∧ L ⊆ ψ.source ∧
        IsIsotopyOn L ∅ Φ ∧ Φ 1 '' V = interior D'.lowerBody :=
  let ⟨_, _, _, hp⟩ := hs
  exists_isBendIn_of_isPlacedBy hp

end FurtherProofs.StabilisationBall

end
