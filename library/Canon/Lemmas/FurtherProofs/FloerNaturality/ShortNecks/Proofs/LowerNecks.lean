/-
Short necks whose changes of lower circles commute with the inclusions.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CentredNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MarkedBounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSurface
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions

/-!
# Necks with changes of the lower circles

On a marked surface that keeps a disc, the disc may be moved to almost every point near it, and then
all small necks there have a thin triple of circles for which a change of the lower circles commutes
with the inclusions of the generators.  Read on one surface they are short necks for the two pairs.

## Main results

* `FurtherProofs.FloerNaturality.frequently_exists_lowerNecks`: the necks.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {m : Fin D.k} {f : Flavour}
  {V : ∀ i j, Set (D.Generator i j)} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- **Necks with changes of the lower circles.** -/
theorem frequently_exists_lowerNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    (hVm : V 0 1 = torsionGenerators D m 0 1)
    (hprod : ∀ Y, IsProductSetting (markedMulti D Y) m .minus f f
      (torsionGenerators (markedMulti D Y) m 0 1) (markedPoint D Y 1 2 '' V 1 2)
      (markedPoint D Y 0 2 '' V 0 2))
    {M : MultiPlace D} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {Δ : MultiAnalyticData D}
    (hΔ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)))
    {Z : MarkedSurface D.Surface} (hZ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsKeptBy Z)
    (htop : ∀ R, (markedMultiData Z Δ).IsRegularPath 3 0 1 (by decide) R → ∃ θ,
      IsTopGenerator (range ∘ (markedMulti D Z).curve 0) (range ∘ (markedMulti D Z).curve 1)
        ((markedMulti D Z).w m) R θ)
    {P Q : MarkedPath (M := D) Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 1 2 (by decide) P)
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) Q) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
      (hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper]),
      IsTorusMotion σ ∧ σ '' range torusUpper = range torusUpper ∧
      IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id ∧
      ∀ (τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc hδ).Surface) (Δ' : MultiAnalyticData (N.model hc hδ))
            (P' Q' : MarkedPath (M := N.model hc hδ) X),
            IsMultiNeck N hc hδ (show (1 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) P U K l S₁ b hσ X P' ∧
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Q U K l S₀ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric Q' ∧
            HasLowerSquare N hc hδ m f V Δ P Q Δ' P' Q' := by
  obtain ⟨F, hF, key⟩ := exists_finite_lowerNecks (D := markedMulti D Z) (m := m) (f := f)
    (V := fun i j => markedPoint D Z i j '' V i j) hk (hasLowTriangleBound_marked hk hn Z)
    (fun i j hij => hasLowDomainBound_marked (D := D.pair i j hij.ne) Z (hn' i j hij))
    (fun _ _ hij _ hx _ h => mem_image_markedPoint_of_discClass hV Z hij hx h)
    ((congrArg (markedPoint D Z 0 1 '' ·) hVm).trans
      (image_markedPoint_torsionGenerators m (by decide) Z)) (hprod Z) htop hP hQ
  refine ((eventually_centre_notMem M Z hF).frequently.filter_mono nhdsWithin_le_nhds).mono
    fun p ⟨hp1, hpF⟩ => ?_
  obtain ⟨N', hp', hsrc, hN'⟩ := exists_movedPlace hM hZ hp1
  obtain ⟨T, N₁, hT, ⟨r, hr, hr₁⟩, key⟩ := key N' (isQuiet_moved hΔ hsrc) (hp' ▸ hpF)
  obtain ⟨h, R, q, h0, h1, hq, hTh⟩ := hT.exists_eq
  obtain ⟨σ, hσ, hσl, hσu⟩ := exists_lowerMotion (h := h) (by rw [abs_of_pos h0]; linarith)
  have hδT : ![torusLower, σ ∘ torusLower, torusUpper] = T.circle := by
    rw [hTh, hσl]
    rfl
  have hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper] := hδT ▸ T.isTorusSystem
  refine ⟨σ, hσ.eq_self, hδ, hσ, hσu, ⟨T, .refl _ _ _, hT, fun _ _ => rfl,
    fun i => hδT ▸ image_id _⟩, fun τ hτ => ?_⟩
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, τ x = x := fun x hx =>
    hτ.eq_self x (.inl fun h => disjoint_left.1 M.disjoint h hx)
  obtain ⟨Δ₂, hΔ₂, hΔ₂'⟩ := exists_movedData hΔ hτ Z
  obtain ⟨U, hU, K, key⟩ := key Δ₂ hΔ₂ σ (.refl _ _ _) hσ.eq_self (fun _ _ => rfl)
    (by rw [← range_comp, ← hδT]; rfl) (by rw [hσu, ← hδT]; rfl)
    (by rw [← hδT]; exact image_id _) (by rw [← hδT]; exact image_id _)
  refine ⟨pulledStructure σ, pulledStructure (.refl _ _ _),
    isTorusStructure_pulledStructure hσ.eq_self, isTorusStructure_pulledStructure fun _ _ => rfl,
      U, hU, K, r, hr, ?_⟩
  revert hδ hδT
  generalize (![torusLower, σ ∘ torusLower, torusUpper] : Fin 3 → Circle → AngleTorus) = δ
  rintro rfl hδ
  filter_upwards [key, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with b ⟨l, hl, c', hc₁,
    Δ₁, P₁, Q₁, ⟨A₁, h₁⟩, ⟨A₀, h₀⟩, hP₁, hQ₁, hsq⟩ hb
  obtain ⟨X, e, ho, hX⟩ := exists_readSurface N hc hδ hτ.1 hfix (hN' τ hτ) hr₁ hc₁ (hl.trans hb.2)
  obtain ⟨Δ', hΔ'⟩ := exists_markedMultiData_heq e Δ₁
  obtain ⟨P', hP', hP₁⟩ := exists_markedPath_heq e hΔ' hP₁
  obtain ⟨Q', hQ', hQ₁⟩ := exists_markedPath_heq e hΔ' hQ₁
  exact ⟨X, Δ', P', Q', hX _ _ h₁ hl (hΔ₂' 1 2 _).1 (hΔ₂' 1 2 _).2 P' hP',
    hX _ _ h₀ hl (hΔ₂' 0 2 _).1 (hΔ₂' 0 2 _).2 Q' hQ', hP₁, hQ₁,
    hasLowerSquare_of_eq e hΔ' hP' hQ' HEq.rfl ho fun S₂ S₃ h₂ h₃ q r hq hr => hsq h₂ h₃ hq hr⟩

end FurtherProofs.FloerNaturality

end
