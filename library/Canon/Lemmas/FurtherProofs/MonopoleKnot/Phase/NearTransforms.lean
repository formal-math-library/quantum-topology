/-
Near pairs on manifolds with cylindrical ends have transforms in the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Flux
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.DistanceBounds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearSlice

/-!
# Transforms in the slice

On a manifold with cylindrical ends each pair which is near an irreducible pair in the distance of
pairs has a gauge transform whose difference to the irreducible pair is small in `L²_2` and lies in
the slice.  The gauge may be fixed for any metric near a given one.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isCurvatureBound_forms`: the curvature of
  one-forms and of forms with two indices is bounded.
* `FurtherProofs.MonopoleKnot.exists_fixing_eq_zero`: the transform.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]
  {τ : M → ℝ}

/-- The curvature of one-forms and of forms with two indices is bounded on manifolds with
cylindrical ends. -/
theorem InstantonKnot.IsEndSystem.exists_isCurvatureBound_forms {n : ℕ}
    {T : MetricFrame I M (n + 1)} {e : κ → T.End J} (he : IsEndSystem τ e) :
    ∃ N, (MetricBundle.trivial T ℝ).forms.IsCurvatureBound N ∧
      (MetricBundle.trivial T ℝ).forms.forms.IsCurvatureBound N := by
  have h (k : κ) := (e k).isIdentification_trivial ℝ
  obtain ⟨N, hN⟩ := he.exists_isCurvatureBound fun k => (e k).isSliceBundle_forms (h k)
  obtain ⟨N', hN'⟩ := he.exists_isCurvatureBound (F := (MetricBundle.trivial T ℝ).forms.forms)
    (ρ := (LinearIsometryEquiv.piLpCongrRight 2 fun _ => (consForm n ℝ).symm).trans
      (consForm n _).symm) fun k => ⟨_, (h k).forms.forms,
        (MetricBundle.isParallel_consForm _).symm.comp
          (MetricBundle.isParallel_consForm _).symm.forms⟩
  exact ⟨max N N', hN.mono (le_max_left _ _), hN'.mono (le_max_right _ _)⟩

namespace MonopoleKnot

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {e : κ → T.End J} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}
  {K : Set M} {C : ℝ≥0} {u : M → PairSpace}

/-- **Near pairs have small transforms in the slice**, for all metrics near a given one. -/
theorem exists_fixing_eq_zero (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hu : S.pairs.IsBounded u) (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => (u x).snd))
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ l in 𝓝 l₀, ∀ v, S.pairs.IsSmooth v → S.distance (u + v) u ≤ δ →
      ∃ g w, ∃ J : S.pairs.secondJets, IsGaugeBetween T u v w g ∧ S.theory.fixing (G l) u w = 0 ∧
        MemLp (fun x => g x - 1) 2 T.volume ∧ S.pairs.IsSecondJet J.1 w ∧ ‖J‖ ≤ ε := by
  obtain ⟨N, hN, hN'⟩ := he.exists_isCurvatureBound_forms
  obtain ⟨C', hC'⟩ := he.exists_isSobolevPiece_univ
  obtain ⟨K₁, δ₁, hδ₁, h2⟩ := SpincBundle.exists_isSecondJet he.isSecondExhaustion hu hC'
  obtain ⟨K₂, δ₂, hδ₂, h3⟩ := exists_isGaugeBetween_stretch hE he.isSecondExhaustion hN hN'
    hu.isSmooth (MetricBundle.isBounded_prod.1 hu).2 hb (hC.mono (le_max_left C C'))
    (hC'.mono Subset.rfl (le_max_right C C')) hG hK h1 l₀
  obtain ⟨η, hη, hη₂, hηε⟩ : ∃ η : ℝ≥0, 0 < η ∧ (K₁ * η : ℝ≥0) ≤ δ₂ ∧
      |K₂| * (K₁ * η : ℝ≥0) ≤ ε := by
    have h4 : Tendsto (fun η : ℝ≥0 => ((K₁ * η : ℝ≥0) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Continuous fun η : ℝ≥0 => ((K₁ * η : ℝ≥0) : ℝ) := by fun_prop
      simpa using (h5.tendsto 0).mono_left nhdsWithin_le_nhds
    have h5 : Tendsto (fun η : ℝ≥0 => |K₂| * ((K₁ * η : ℝ≥0) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h4.const_mul |K₂|
    obtain ⟨η, hη⟩ := ((h4.eventually_le_const hδ₂).and ((h5.eventually_le_const hε).and
      self_mem_nhdsWithin)).exists
    exact ⟨η, hη.2.2, hη.1, hη.2.1⟩
  refine ⟨min δ₁ η, lt_min hδ₁ hη, h3.mono fun l h3 v hv hd => ?_⟩
  obtain ⟨J, hJ, hJd⟩ := h2 v hv (hd.trans (ENNReal.coe_le_coe.2 (min_le_left _ _)))
  have hJη : ‖J‖ ≤ (K₁ * η : ℝ≥0) := by
    have h4 := hJd.trans (mul_le_mul_right (hd.trans (ENNReal.coe_le_coe.2 (min_le_right _ _))) _)
    rw [← ENNReal.coe_mul] at h4
    exact NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h4)
  obtain ⟨g, w, hg, hw, hg1, J', hJ', hJJ'⟩ := h3 v J hJ (hJη.trans hη₂)
  exact ⟨g, w, J', hg, hw, hg1, hJ', hJJ'.trans ((mul_le_mul (le_abs_self K₂) hJη (norm_nonneg J)
    (abs_nonneg K₂)).trans hηε)⟩

end MonopoleKnot

end FurtherProofs
