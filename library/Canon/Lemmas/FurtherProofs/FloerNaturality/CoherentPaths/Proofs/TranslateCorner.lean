/-
The corner of a family of circles and a small translate of it.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.TriangleSupport
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TranslateTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.Continuation
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.Invariance.SelfMatching

/-!
# Triangles at a small translate

In a triple of families of circles let the third be a small translate of the second.  At all regular
paths the top of the translate is a corner for triangle maps of each flavour, and for some of them
the triangle maps to every path that is regular in low index are bijective.

## Main results

* `FurtherProofs.FloerNaturality.IsDiscSetting.of_isWaveTranslate`: sets of generators.
* `FurtherProofs.FloerNaturality.isTriangleCorner_of_isWaveTranslate`: the corner.
* `FurtherProofs.FloerNaturality.exists_bijective_isTriangleMap`: bijective triangle maps.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherTheory.FloerNaturality FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Sets of generators pass** to a small translate. -/
theorem IsDiscSetting.of_isWaveTranslate {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j}
    (hjl : j ≠ l) (hil : i ≠ l) {f : Flavour} {S : Set (D.Generator i j)}
    (hS : IsDiscSetting (D.pair i j hij) f S) {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
    (H : IsWaveTranslate D G v v' i j l) {θ : D.Generator j l}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) {S' : Set (D.Generator i l)}
    (hSS : MatchesAlong θ S S') : IsDiscSetting (D.pair i l hil) f S' :=
  ⟨H.isClassClosed hij hjl hil hθ hS.closed hSS,
    H.hasDomainAntichain hij hjl hil hθ hSS hS.antichain,
    fun hf => H.hasStrongDomainAntichain hij hjl hil hθ hSS (hS.strong hf)⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} (Δ : MultiAnalyticData D) {i j l : Fin 3}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  (H : IsWaveTranslate D G v v' i j l) (hk : D.k = 1) {θ : D.Generator j l}
  (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) {S : Set (D.Generator i j)}
  {S' : Set (D.Generator i l)} {f : Flavour} (hS : IsDiscSetting (D.pair i j hij) f S)
  (hSS : MatchesAlong θ S S') (m : Fin D.k)
include H hk hθ hS hSS

/-- **The corner of a small translate.** -/
theorem isTriangleCorner_of_isWaveTranslate {J : Fin 3 → Fin 3 → D.PathOn}
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) :
    IsTriangleCorner Δ 3 m f J S univ S' θ hij hjl hil := by
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by omega
  obtain ⟨Q, hQf, hwQ, hG, hoff, hQ₁, hQ₂⟩ := H.marks
  have hS' := hS.of_isWaveTranslate hjl hil H hθ hSS
  have hband : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 → ∀ p ∈ Q, ∀ k, p ∉ range (bandCurve G u k) := by
    intro u hu p hp k hm
    rw [hG.range_bandCurve] at hm
    obtain ⟨t, rfl⟩ := hm
    exact hG.notMem k (t, Isotopy.wave u t) ((Isotopy.abs_wave_le _ t).trans_lt hu) hp
  have hQi : ∀ p ∈ Q, ∀ k, p ∉ range (D.curve i k) := fun p hp k hm =>
    hoff p hp (mem_iUnion.2 ⟨k, hm⟩)
  have hQj : ∀ p ∈ Q, ∀ k, p ∉ range (D.curve j k) := H.curve_eq ▸ hband v H.lt_one
  have hQl : ∀ p ∈ Q, ∀ k, p ∉ range (D.curve l k) := H.curve_eq' ▸ hband v' H.lt_one'
  have hadm := isAdmissible_of_isWaveTranslate hjl H
  refine ⟨hk, h₁, h₂, hS.antichain, hS.closed, hasDomainAntichain_of_isAdmissible hadm univ,
    fun _ _ _ => Iff.rfl, hS'.antichain, hS'.closed, fun x _ y _ v hv => ?_, trivial,
    count_top_eq_zero Δ hjl H hk h₂ hθ m, fun hf μ x _ v hv => ?_⟩
  · exact (FurtherTheory.TriangleLevels.hasTriangleAntichain_topZone_of_loopGuard hij hjl hil hall
      hG H.lt_one H.lt_one' H.ne H.curve_eq H.curve_eq' hwQ one_pos
      (hasLoopGuard_of_antichain (D := D.pair i l hil) hQ₂ hS'.antichain) subset_rfl subset_rfl hoff
      x y hv).mono (empty_subset _)
  · have hguard := hasLoopGuard_of_strongAntichain (D := D.pair i l hil) hQ₂ (hS'.strong hf)
    have hfin := FurtherTheory.finite_values_of_loops_third (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) hQf
      (fun p hp => ⟨hQi p hp, hQj p hp, hQl p hp⟩) x.2 θ.2 v.2
      (FurtherTheory.exists_loop_of_waves hG H.lt_one H.lt_one' H.curve_eq H.curve_eq' subset_rfl
        H.ne θ)
      (fun φ g hμ hg h0 p hp => hguard v hv φ g hμ hg (fun _ h => absurd h (notMem_empty _)) h0 p
        (FloerTheory.mem_offCurves_of_notMem (hQi p hp) (hQl p hp))) μ
    refine (hfin.image fun k => k ⟨D.w m, hwQ (mem_range_self m)⟩).subset fun n hn => ?_
    obtain ⟨ψ, hψ, hn, h0⟩ := hn
    obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
    refine ⟨_, ⟨ψ, g, hψ, hg, fun p hp => h0 p (fun h => ?_) _ (hg p (hQi p hp) (hQj p hp)
      (hQl p hp)), rfl⟩, ?_⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      obtain ⟨k, hk⟩ := mem_iUnion.1 ha
      rcases hall a with rfl | rfl | rfl
      exacts [hQi p hp k hk, hQj p hp k hk, hQl p hp k hk]
    · have hw := hwQ (mem_range_self m)
      exact (existsUnique_isTriangleMultiplicity (a := range ∘ D.curve i) (b := range ∘ D.curve j)
        (c := range ∘ D.curve l) (hQi _ hw) (hQj _ hw) (hQl _ hw) ψ).unique
          (hg _ (hQi _ hw) (hQj _ hw) (hQl _ hw)) hn

/-- **Bijective triangle maps.**  At some regular paths there are bijective triangle maps to all
paths that are regular in low index. -/
theorem exists_bijective_isTriangleMap :
    ∃ J : Fin 3 → Fin 3 → D.PathOn, Δ.IsRegularPath 3 i j hij (J i j) ∧
      Δ.IsRegularPath 3 j l hjl (J j l) ∧ ∀ P, (Δ.pairData i l hil).IsPath P →
        IsLowRegular (D := D.pair i l hil) 3 S' P → ∃ φ,
          IsTriangleMap Δ 3 m f J S univ S' θ P φ ∧ Bijective φ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨O, hO, hbij⟩ := H.exists_nhds_forall_bijective hij hjl hil hθ Δ hk m (F := f) hS.closed
    hSS ((em ((-1 : ℤ) ∈ f.levels)).symm.imp
      (fun hf => ⟨bddBelow_levels_of_neg_one_notMem' hf, hS.antichain⟩) hS.strong)
  obtain ⟨P₁, h₁O, -, h₁⟩ := (Δ.pairData i j hij).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hij) hO
  obtain ⟨P₂, h₂O, -, h₂⟩ := (Δ.pairData j l hjl).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hjl) hO
  obtain ⟨P₃, h₃O, -, h₃⟩ := (Δ.pairData i l hil).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' hil) hO
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P₁ P₂ P₃
  obtain ⟨K, -, hK, -, hφ, -⟩ := hbij J h₁O h₂O h₃O h₁ h₂ h₃
    (count_top_eq_zero Δ hjl H hk h₂ hθ m) _ fun S hS =>
      Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil h₁.path h₂.path h₃.path hp hp'
        (fun S _ => Δ.hasTriangleCoefficients hij hjl _ _ _ S)
        (fun S _ => Δ.hasTriangleFredholm hij hjl hil h₁.path h₂.path h₃.path hp hp' S) S hS
  have C := isTriangleCorner_of_isWaveTranslate Δ hij hjl hil H hk hθ hS hSS m h₁ h₂
  have hmap : IsTriangleMap Δ 3 m f J S univ S' θ (J i l) (levelMap (restrictCoeff
      (fun x v => FurtherTheory.FloerNaturality.Associativity.triangles m K x θ v) S S')
        f.levels) :=
    ⟨FurtherTheory.FloerNaturality.Associativity.triangles m K, fun b => ⟨K, by
      rwa [withTop, update_eq_self, update_eq_self], fun _ _ _ _ _ _ _ _ => rfl⟩, rfl⟩
  refine ⟨J, h₁, h₂, fun P hP hlow => ?_⟩
  obtain ⟨T, hT, -⟩ := exists_isLowRegularJoining (Δ.pairData i l hil) hp hp'
    (isLowRegular_of_isRegularPath h₃ S') hlow h₃.path hP
  have hS' := hS.of_isWaveTranslate hjl hil H hθ hSS
  obtain ⟨-, -, hbij', -⟩ := hT.exists_bijective_inducesOnHomology hk m hp hp' C.closed₃ f
    C.antichain₃ hS'.strong
  exact ⟨_, hmap.comp_joining C hp hp' hS'.strong hT, hbij'.comp hφ⟩

end FurtherProofs.FloerNaturality
