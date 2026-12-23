/-
Continuation maps do not depend on the analytic data.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.LowComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.SegmentStrips

/-!
# Continuation maps for two data

Two paths of almost complex structures can be paths of several analytic data of one diagram: other
marked points, other open sets and other area forms.  The continuation maps for all these data are
chain homotopic, as taming is convex and open.

## Main results

* `FurtherProofs.FloerNaturality.joining_homotopic`: continuation maps for two data.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels Manifold
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {A A' : AnalyticData D} {S : Set D.Generator}
  {J J' : D.target.Path D.d} {T T' : ℝ}

/-- A family over the strip with transversally cut out strips is a joining. -/
theorem IsLowStripFamily.exists_joining (m : Fin D.k)
    {K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hr : IsLowRegular 3 S J) (hr' : IsLowRegular 3 S J') (h : IsLowStripFamily A S J J' T K) :
    ∃ N R, IsLowRegularJoining A 3 S N J J' R ∧
      stripCount D m K S = stripCount D m (fun s t => N t s) S := by
  obtain ⟨N, R, H, hN⟩ := exists_isLowRegularJoining_of_isStripFamily A (by norm_num)
    ENNReal.ofNat_ne_top hr hr' h.isStripFamily h.transverse
  refine ⟨N, R, H, ?_⟩
  funext x y n
  unfold stripCount continuationCount
  simp only [continuationModuli_congr (K := K) (K' := fun s t => N t s)
    fun s hs t => (hN s hs t).symm]

variable {f : Flavour} (hk : D.k = 1) (m : Fin D.k) (hS : IsDiscSetting D f S)

include hk hS

/-- Two joinings of the same paths have homotopic maps. -/
theorem joining_unique {K K' : ℝ → D.target.Path D.d} (h : IsLowRegularJoining A 3 S K J J' T)
    (h' : IsLowRegularJoining A 3 S K' J J' T') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J S) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J' S) f.levels)
      (levelMap (stripCount D m (fun s t => K t s) S) f.levels)
      (levelMap (stripCount D m (fun s t => K' t s) S) f.levels) := by
  obtain ⟨N, hN, -⟩ := exists_isLowRegularJoining A (by norm_num) ENNReal.ofNat_ne_top h.bot h.bot
    h.isPath_bot h.isPath_bot
  exact (comp_joining hk m hS hN h h).symm.trans (comp_joining hk m hS hN h h')

/-- **Continuation maps do not depend on the data.** -/
theorem joining_homotopic {K K' : ℝ → D.target.Path D.d} (h : IsLowRegularJoining A 3 S K J J' T)
    (h' : IsLowRegularJoining A' 3 S K' J J' T') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J S) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m J' S) f.levels)
      (levelMap (stripCount D m (fun s t => K t s) S) f.levels)
      (levelMap (stripCount D m (fun s t => K' t s) S) f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let C := VariableComplex.ofCoefficients (setCount D m J S) f.levels
  let C' := VariableComplex.ofCoefficients (setCount D m J' S) f.levels
  let P : Icc (0 : ℝ) 1 → (C ⟶ C') → Prop := fun u c =>
    ∃ T K, IsLowStripFamily (segmentData A A' u) S J J' T K ∧
      ∃ hφ,
        VariableComplex.homMk (C := C) (C' := C') (levelMap (stripCount D m K S) f.levels) hφ = c
  have hchain : ∀ {B : AnalyticData D} {T K}, IsLowStripFamily B S J J' T K →
      IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential
        (levelMap (stripCount D m K S) f.levels) := fun {B T K} hK => by
    obtain ⟨g, hg, -⟩ := exists_bijective_of_isStripFamily hk m hp hp' hS.closed f
      hS.antichain hS.strong h.bot h.top hK.isStripFamily hK.transverse
    exact ⟨hg.2.1, hg.1⟩
  have hex : ∀ u, ∃ c, P u c := fun u => by
    obtain ⟨K, hK, htr, -⟩ := exists_isStripFamily hk hp hp' hS.closed h.bot h.top
      (A := segmentData A A' u)
      (isNearlySymmetricPathFor_union_segment h.isPath_bot h'.isPath_bot u)
      (isNearlySymmetricPathFor_union_segment h.isPath_top h'.isPath_top u)
    have hlow : IsLowStripFamily (segmentData A A' u) S J J' 1 K :=
      ⟨hK, fun x _ y _ φ => htr x.1 x.2 y.1 y.2 φ⟩
    exact ⟨_, 1, K, hlow, hchain hlow, rfl⟩
  have huniq : ∀ {B : AnalyticData D} {T T' K K'}, IsLowStripFamily B S J J' T K →
      IsLowStripFamily B S J J' T' K' → AreEquivariantlyHomotopic C.variableMap C.differential
        C'.variableMap C'.differential (levelMap (stripCount D m K S) f.levels)
          (levelMap (stripCount D m K' S) f.levels) := fun {B T T' K K'} hK hK' => by
    obtain ⟨N, R, hN, e⟩ := IsLowStripFamily.exists_joining m h.bot h.top hK
    obtain ⟨N', R', hN', e'⟩ := IsLowStripFamily.exists_joining m h.bot h.top hK'
    rw [e, e']
    exact joining_unique hk m hS hN hN'
  obtain ⟨c₀, T₀, K₀, h₀, hc₀, rfl⟩ := hex ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨c₁, T₁, K₁, h₁, hc₁, rfl⟩ := hex ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hseg := eq_of_segment (P := P) hex (by
    rintro u _ _ ⟨T, K, hK, hφ, rfl⟩ ⟨T', K', hK', hφ', rfl⟩
    exact (VariableComplex.homMk_eq_iff _ _).2 (huniq hK hK')) (by
    rintro u c ⟨T, K, hK, hc⟩
    exact (eventually_isStripFamily_segment A.metric_mul_I A'.metric_mul_I hK.isStripFamily).mono
      fun u' hu' => ⟨T, K, ⟨hu', hK.transverse⟩, hc⟩) ⟨T₀, K₀, h₀, hc₀, rfl⟩ ⟨T₁, K₁, h₁, hc₁, rfl⟩
  have e₀ : IsLowStripFamily A S J J' T₀ K₀ :=
    ⟨isStripFamily_of_subset A.isData subset_union_left (segmentMetric_zero _ _) h₀.isStripFamily,
      h₀.transverse⟩
  have e₁ : IsLowStripFamily A' S J J' T₁ K₁ :=
    ⟨isStripFamily_of_subset A'.isData subset_union_right (segmentMetric_one _ _) h₁.isStripFamily,
      h₁.transverse⟩
  obtain ⟨N₀, R₀, hN₀, n₀⟩ := IsLowStripFamily.exists_joining m h.bot h.top e₀
  obtain ⟨N₁, R₁, hN₁, n₁⟩ := IsLowStripFamily.exists_joining m h.bot h.top e₁
  have hhom := (VariableComplex.homMk_eq_iff _ _).1 hseg
  rw [n₀, n₁] at hhom
  exact (joining_unique hk m hS h hN₀).trans (hhom.trans (joining_unique hk m hS hN₁ h'))

end FurtherProofs.FloerNaturality
