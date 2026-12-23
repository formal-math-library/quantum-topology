/-
Short necks whose changes of upper circles commute with the inclusions.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MarkedBounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReversedNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedSurface

/-!
# Necks with changes of the upper circles

On a marked surface that keeps a disc, the disc may be moved to almost every point near it, and then
all small necks there have a thin triple of circles for which a change of the upper circles commutes
with the inclusions of the generators.  Read on one surface they are short necks for the two pairs.

## Main results

* `FurtherProofs.FloerNaturality.frequently_exists_upperNecks`: the necks.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {m : Fin D.k} {f : Flavour}
  {V : ∀ i j, Set (D.Generator i j)} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- **Necks with changes of the upper circles.** -/
theorem frequently_exists_upperNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hVm : V 1 2 = torsionGenerators D m 1 2)
    (hprod : ∀ Y, IsProductSetting (markedMulti D Y) m f .minus f (markedPoint D Y 0 1 '' V 0 1)
      (torsionGenerators (markedMulti D Y) m 1 2) (markedPoint D Y 0 2 '' V 0 2))
    {M : MultiPlace D} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {Δ : MultiAnalyticData D}
    (hΔ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)))
    {Z : MarkedSurface D.Surface} (hZ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsKeptBy Z)
    (htop : ∀ R, (markedMultiData Z Δ).IsRegularPath 3 1 2 (by decide) R → ∃ θ,
      IsTopGenerator (range ∘ (markedMulti D Z).curve 1) (range ∘ (markedMulti D Z).curve 2)
        ((markedMulti D Z).w m) R θ)
    {P Q : MarkedPath (M := D) Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 0 1 (by decide) P)
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) Q) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
      (hδ : IsTorusSystem ![torusLower, torusUpper, σ ∘ torusUpper]),
      IsTorusMotion σ ∧ σ '' range torusLower = range torusLower ∧
      IsThinSystem ![torusLower, torusUpper, σ ∘ torusUpper] ![1, 2, 0] ∧
      ∀ (τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc hδ).Surface) (Δ' : MultiAnalyticData (N.model hc hδ))
            (P' Q' : MarkedPath (M := N.model hc hδ) X),
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 1 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) P U K l S₁ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X P' ∧
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Q U K l S₀ b hσ X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric Q' ∧
            (HasNeckCounts N hc hδ (show (0 : Fin 3) ≠ 1 by decide) m (V 0 1) P Δ' P' ∧
              HasNeckCounts N hc hδ (show (0 : Fin 3) ≠ 2 by decide) m (V 0 2) Q Δ' Q') ∧
            HasUpperSquare N hc hδ m f V Δ P Q Δ' P' Q' := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have he : Injective ![(1 : Fin 3), 2, 0] := by decide
  have hVm' : markedPoint D Z 1 2 '' V 1 2 = torsionGenerators (markedMulti D Z) m 1 2 :=
    (congrArg (markedPoint D Z 1 2 '' ·) hVm).trans
      (image_markedPoint_torsionGenerators m (by decide) Z)
  have hclosed := isClassClosed_turnedSets (V := fun i j => markedPoint D Z i j '' V i j)
    fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      exacts [(hprod Z).fst.closed, (hprod Z).top.closed, hVm' ▸ (hprod Z).snd.closed]
  obtain ⟨F, hF, key⟩ := exists_finite_upperNecks (D := turnedTriple (markedMulti D Z)) (m := m)
    (V := turnedSets fun i j => markedPoint D Z i j '' V i j) (f := f)
    (Δ := (markedMultiData Z Δ).face _ he D.two_le) hk (hasLowTriangleBound_marked hk hn Z).turn
    (hasLowDomainBound_turnedSets fun i j hij => hasLowDomainBound_marked Z (hn' i j hij))
    (fun i j hij x hx y hxy => (hclosed i j hij x y hxy).1 hx) hVm'
    (hprod Z).turnedTriple
    (fun R hR => htop R ((isRegularPath_face he _ (a := 0) (b := 1) (by decide)).1 hR))
    ((isRegularPath_face he _ (a := 2) (b := 0) (by decide)).2 hP)
    ((isRegularPath_face he _ (a := 2) (b := 1) (by decide)).2 hQ)
  refine ((eventually_centre_notMem M Z hF).frequently.filter_mono nhdsWithin_le_nhds).mono
    fun p ⟨hp1, hpF⟩ => ?_
  obtain ⟨N', hp', hsrc, hN'⟩ := exists_movedPlace hM hZ hp1
  obtain ⟨T, N₁, hT, ⟨r, hr, hr₁⟩, key⟩ := key N'.turn (isQuiet_moved hΔ hsrc) (hp' ▸ hpF)
  obtain ⟨σ, ρ, hσ, hδ, hσl, hρ, h0, h1, h2⟩ := exists_upperMotion hT
  have hρσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ.trans ρ y = y := fun y hy =>
    (congrArg ρ (hσ.eq_self y hy)).trans (hρ y hy)
  refine ⟨σ, hσ.eq_self, hδ, hσ, hσl, ⟨T, ρ, hT, hρ, fun i => ?_⟩, fun τ hτ => ?_⟩
  · fin_cases i
    exacts [h0, h1, h2]
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, τ x = x := fun x hx =>
    hτ.eq_self x (.inl fun h => disjoint_left.1 M.disjoint h hx)
  obtain ⟨Δ₂, hΔ₂, hΔ₂'⟩ := exists_movedData hΔ hτ Z
  obtain ⟨U, hU, K, key⟩ := key (Δ₂.face _ he D.two_le) (hΔ₂.face he _) ρ (σ.trans ρ) hρ hρσ h2 h0
    ((image_comp ρ σ _).trans (hσl.symm ▸ h2))
    ((image_comp ρ σ _).trans (range_comp σ torusUpper ▸ h1))
  refine ⟨_, _, isTorusStructure_pulledStructure hρ, isTorusStructure_pulledStructure hρσ, U, hU, K,
    r, hr, ?_⟩
  filter_upwards [key, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with b ⟨l, hl, c', hc₁,
    Δ₁, P₁, Q₁, ⟨A₁, h₁⟩, ⟨A₀, h₀⟩, hP₁, hQ₁, hcount₁, hcount₀, hsq⟩ hb
  obtain ⟨Φ, hΦ, hold, hnew, hX⟩ := exists_turnedSurface N hc hδ hτ.1 hfix (hN' τ hτ)
    (N₁ := N₁.unturn) hr₁ hc₁ (hl.trans hb.2) hρ
  have hρδ : ∀ i, ρ '' range ((![torusLower, torusUpper, σ ∘ torusUpper] :
      Fin 3 → Circle → AngleTorus) i) = range (T.circle (![2, 0, 1] i)) := fun i => by
    fin_cases i
    exacts [h2, h0, h1]
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  have hcar : IsCarriedMulti D (turnedTriple (markedMulti D Z)) ![2, 0, 1] Z.map :=
    ⟨by decide, rfl, hk, hk, fun i => by fin_cases i <;> rfl, fun m m' => congrArg (Z.map ∘ D.w)
      (Subsingleton.elim m m')⟩
  obtain ⟨Δ', e, H⟩ := (hcar.model (hc := hc.target) (hc' := hc₁.target)
    (hdis := disjoint_source_of_shrunk hc N.disjoint)
    (hdis' := disjoint_source_of_shrunk hc₁ N₁.disjoint) (hδ := hδ) (hδ' := T.isTorusSystem) hold
    hnew hρδ).exists_isReadAs hΦ (by decide) Δ₁
  exact ⟨⟨ModelSurface c', Φ, hΦ⟩, Δ', P₁, Q₁,
    hX h01 _ hρ h₁ (fun _ => rfl) hl (hΔ₂' 0 1 _).1 (hΔ₂' 0 1 _).2,
    hX h02 _ hρσ h₀ (fun _ => rfl) hl (hΔ₂' 0 2 _).1 (hΔ₂' 0 2 _).2,
    (H.isPath_iff h01 (by decide) P₁).2 hP₁, (H.isPath_iff h02 (by decide) Q₁).2 hQ₁,
    hasNeckCounts_of_isReadAs (N₁ := N₁) H (ρ := ρ.toEquiv) hρδ hold hnew hcount₁ hcount₀,
    hasUpperSquare_of_isReadAs (N₁ := N₁) H (ρ := ρ.toEquiv) hρδ hold hnew hsq⟩

end FurtherProofs.FloerNaturality

end
