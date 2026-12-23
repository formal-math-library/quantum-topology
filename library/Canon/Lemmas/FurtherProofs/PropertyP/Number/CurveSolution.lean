/-
An anti-self-dual connection on the product of the line, the circle and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerExistence
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripField

/-!
# The anti-self-dual connection on the cylinder

The first connection on the cylinder is bounded, and it has finite energy.  So there is an
anti-self-dual connection which is its transform under a bounded complex gauge transformation.

## Main results

* `FurtherProofs.PropertyP.exists_isSolution_curveStart`: existence on the cylinder over a slice.
-/

open scoped ContDiff Manifold Quaternion Topology NNReal
open Set Manifold MeasureTheory Module
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)

include hn in
/-- The connection on the covering is bounded. -/
theorem exists_norm_stripStart_le : ∃ R, ∀ i z, ‖stripStart n u i z‖ ≤ R := by
  have h1 : IsCompact ((Icc (-3 / 2) 2 ×ℂ Icc (-1 / 4) (1 / 4)) ×ˢ (univ : Set curveRoots.Cover)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_univ
  choose B hB using fun i => h1.exists_bound_of_continuousOn
    (contMDiff_stripStart hn i).continuous.continuousOn
  have h2 : ∀ i, B i ≤ ∑ i, |B i| := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨∑ i, |B i|, fun i z => ?_⟩
  have h3 : 0 ≤ ∑ i, |B i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rcases lt_or_ge (1 / 4) |z.1.im| with hz | hz
  · rwa [stripStart_eq_zero i z hz, norm_zero]
  rcases lt_or_ge z.1.re (-3 / 2) with hz1 | hz1
  · rwa [stripStart_of_re_lt i z hz1, norm_zero]
  have hz' := abs_le.1 hz
  rcases le_or_gt z.1.re 2 with hz2 | hz2
  · exact (hB i z ⟨Complex.mem_reProdIm.2 ⟨⟨hz1, hz2⟩, by linarith [hz'.1], hz'.2⟩,
      mem_univ _⟩).trans (h2 i)
  · refine (congrArg norm (stripStart_congr_of_lt_re (w := z.1) (w' := ⟨2, z.1.im⟩) i
      (by linarith) (by norm_num) rfl z.2)).trans_le ((hB i (⟨2, z.1.im⟩, z.2)
        ⟨Complex.mem_reProdIm.2 ⟨⟨by norm_num, le_rfl⟩, by linarith [hz'.1], hz'.2⟩,
          mem_univ _⟩).trans (h2 i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {P : ℂ × curveRoots.Cover → M} {a : Fin 2 → ℤˣ} (hP : IsStripCover a (coverFrame n u) e τ P)

include hn in
/-- The connection is bounded. -/
theorem exists_norm_curveStart_le : ∃ R, ∀ i x, ‖curveStart hP i x‖ ≤ R := by
  obtain ⟨R, hR⟩ := exists_norm_stripStart_le hn
  refine ⟨R, fun i x => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
  rw [curveStart, hP.descend_apply (isStripFun_stripStart a i) hz]
  exact hR i z

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)

include hn hu in
/-- The energy has compact support. -/
theorem hasCompactSupport_energyDensity_curveStart [T2Space M] :
    HasCompactSupport (energyDensity he (curveStart hP)) := by
  refine HasCompactSupport.intro ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_univ
    |>.image hP.isLocalDiffeomorph.contMDiff.continuous :
      IsCompact (P '' ((Icc (-3 / 2) (3 / 2) ×ℂ Icc (-3 / 4) (3 / 4)) ×ˢ univ))) fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
  have h1 : 3 / 2 < |τ (P z)| := by
    by_contra! h1
    rw [hP.height, abs_le] at h1
    have hz' := abs_lt.1 hz
    exact hx ⟨z, ⟨Complex.mem_reProdIm.2 ⟨⟨by linarith [h1.1], h1.2⟩, by linarith [hz'.1],
      hz'.2.le⟩, mem_univ _⟩, rfl⟩
  simp [energyDensity, curvature_curveStart hn hu hP he _ _ h1]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

include hn hu in
/-- **Existence** of an anti-self-dual connection which is the transform of the first connection
under a bounded complex gauge transformation. -/
theorem exists_isSolution_of_isStripCover (ht : IsTwist e pairTwist) {σ : M → ℝ}
    (hσ : IsExhaustion e σ) (hσt : HasTranslations e σ)
    (hσG : ∀ (g : Fin 2 → ℤˣ) x, σ (g • x) = σ x) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he (Fin 2 → ℤˣ) s) (h0 : leftCommutator he s = 0)
    (hsP : ∀ z, s (P z) = normalField n (curveRoots.proj z.2))
    (hgap : ∀ b : ℝ, ∃ C₀ : ℝ≥0, ∀ A, IsConnection I pairTwist A →
      Integrable (energyDensity he A) (frameVolume e) →
        ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e pairTwist A C₀) :
    ∃ A p r, IsSolution he (0 : Perturbation (I := I) e pairTwist) A ∧ IsNear e A (curveStart hP) ∧
      IsComplexGauge e s A (curveStart hP) p r ∧ IsTwisted pairTwist p ∧ IsTwisted pairTwist r ∧
        ∃ K, ∀ x, ‖p x‖ ≤ K := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : finrank ℝ E = 4 := (finrank_eq_card_basis (he.toBasisAt
    (mem_univ (P (0, Classical.arbitrary _))))).trans (Fintype.card_fin 4)
  obtain ⟨φ, hφ, hφs⟩ := exists_selfDualForm_curveStart hn hu hP he hsP
  obtain ⟨R, hR⟩ := exists_norm_curveStart_le hn hP
  have hA := isConnection_curveStart hn hP
  have hF : HasCompactSupport (selfDualForm (selfDualCurvature he (curveStart hP))) :=
    hφ.hasCompactSupport.mono fun x hx h1 => hx (by simp [hφs, h1])
  exact exists_isSolution_isComplexGauge ht hs.contMDiff hs.mul_self hs.smul (congrFun h0) hσ hσG
    hgap hA ((continuous_energyDensity he fun i => (hA i).1).integrable_of_hasCompactSupport
      (hasCompactSupport_energyDensity_curveStart hn hu hP he)) hF hE hσt hR hφs

variable {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
  {l : Fin 3} {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)

include hn hu in
/-- **Existence** on the cylinder over a slice. -/
theorem exists_isSolution_curveStart {s : M → ℍ[ℝ]} (hs : IsComplexField he (Fin 2 → ℤˣ) s)
    (h0 : leftCommutator he s = 0)
    (hsP : ∀ z, s (j (cylinderCover h l z)) = normalField n (curveRoots.proj z.2))
    (hgap : ∀ b : ℝ, ∃ C₀ : ℝ≥0, ∀ A, IsConnection I pairTwist A →
      Integrable (energyDensity he A) (frameVolume e) →
        ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e pairTwist A C₀) :
    ∃ A p t, IsSolution he (0 : Perturbation (I := I) e pairTwist) A ∧
      IsNear e A (curveStart (isStripCover_curve h hr hj)) ∧
        IsComplexGauge e s A (curveStart (isStripCover_curve h hr hj)) p t ∧
          IsTwisted pairTwist p ∧ IsTwisted pairTwist t ∧ ∃ K, ∀ x, ‖p x‖ ≤ K := by
  obtain ⟨σ, hσ, hσt, -, hσG⟩ := hj.exists_isExhaustion_hasTranslations he
  exact exists_isSolution_of_isStripCover hn hu _ he (hj.isTwist (RootData.isTwist _ _)
    fun _ _ => rfl) hσ hσt hσG hs h0 hsP hgap

end FurtherProofs.PropertyP
