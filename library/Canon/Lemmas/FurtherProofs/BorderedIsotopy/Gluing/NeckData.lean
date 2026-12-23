/-
The data of a neck between two stories in the form gluing takes.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.NeckData
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.ModelNeck
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelFamily

/-!
# The data of a neck between two stories

For the models of two stories that meet at a generator, with one flat system and the flat charts of
the crossings, the charts of the crossings are isolated far along the ends for every matrix that
the glued equations use, and there the equations of a structure are those of one neck.

## Main results

* `BorderedFloer.Isotopy.exists_neckData`: **the data**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedFloer.Strips
open Gluing

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {S : TwoStories Z}
  {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {V : Set S.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface}
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂]

set_option maxHeartbeats 800000 in
/-- **The data of a neck.** -/
theorem exists_neckData (M₁ : CurveModel S.first V (fun _ : P₁ => J) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel S.second V (fun _ : P₂ => J) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
    (hd₁ : Disjoint (Pm₁ ∪ Pp₁) E₁) (hd₂ : Disjoint (Pm₂ ∪ Pp₂) E₂) {z : S.Generator}
    (hz₁ : InjOn u₁ Pp₁ ∧ u₁ '' Pp₁ = z.1) (hz₂ : InjOn u₂ Pm₂ ∧ u₂ '' Pm₂ = z.1)
    (hne : ∀ q ∈ Pp₁, u₁ q ≠ S.puncture) (hsys : M₁.system = M₂.system)
    (hread₁ : ∀ i, ∀ q ∈ Pp₁ ∩ M₁.cover.nbhd i,
      M₁.cover.readingChart i = flatChartAt S.toAnalyticBorderedDiagram (u₁ q))
    (hread₂ : ∀ i, ∀ q ∈ Pm₂ ∩ M₂.cover.nbhd i,
      M₂.cover.readingChart i = flatChartAt S.toAnalyticBorderedDiagram (u₂ q))
    (hL₁ : M₁.cover.IsFrame (M₁.cover.frameChange M₁.centre))
    (hL₂ : M₂.cover.IsFrame (M₂.cover.frameChange M₂.centre))
    {L₁ : Fin M₁.cover.size → Fin M₁.cover.size → X₁ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    {L₂ : Fin M₂.cover.size → Fin M₂.cover.size → X₂ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL₁' : M₁.cover.IsFrame L₁) (hL₂' : M₂.cover.IsFrame L₂) :
    ∃ (ch : Pp₁ ↪ Fin M₁.cover.size) (ch' : Pp₁ ↪ Fin M₂.cover.size)
      (a₀ : Pp₁ → TR.LeadCoeff 1 NeckParam) (b₀ : Pp₁ → TR.ZeroCoeff 1 NeckParam),
      (∀ m, (m : X₁) ∈ M₁.cover.nbhd (ch m)) ∧
      (∀ m, ∃ q ∈ Pm₂ ∩ M₂.cover.nbhd (ch' m), u₂ q = u₁ m) ∧
      (∀ m, TR.IsSmoothStripCoeff (univ : Set NeckParam) (min M₁.radius M₂.radius) 0 (a₀ m)
        (b₀ m)) ∧
      (∀ m, ∀ x ∈ strip, ∀ c, ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
        a₀ m (GLUA.timeShift c x) (0, w) = a₀ m x (0, w) ∧
          b₀ m (GLUA.timeShift c x) (0, w) = b₀ m x (0, w)) ∧
      ∀ᶠ r₀ in atTop,
        IsIsolatedCharts (M₁.cover.system hv₁ hL₁).glue ch (Ici r₀) ∧
        IsIsolatedCharts (M₁.cover.system hv₁ hL₁').glue ch (Ici r₀) ∧
        IsIsolatedCharts (M₁.cover.reading hv₁ hL₁) ch (Ici r₀) ∧
        IsIsolatedCharts (M₁.cover.gluing hv₁ hL₁') ch (Ici r₀) ∧
        (∀ m, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ M₁.params,
          ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
            M₁.pathLead J (ch m) x (q, w) = a₀ m x (0, w) ∧
              M₁.pathZero J (ch m) x (q, w) = b₀ m x (0, w)) ∧
        IsIsolatedCharts (M₂.cover.system hv₂ hL₂).glue ch' (Iic (-r₀)) ∧
        IsIsolatedCharts (M₂.cover.system hv₂ hL₂').glue ch' (Iic (-r₀)) ∧
        IsIsolatedCharts (M₂.cover.reading hv₂ hL₂) ch' (Iic (-r₀)) ∧
        IsIsolatedCharts (M₂.cover.gluing hv₂ hL₂') ch' (Iic (-r₀)) ∧
        ∀ m, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ M₂.params,
          ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
            M₂.pathLead J (ch' m) x (q, w) = a₀ m x (0, w) ∧
              M₂.pathZero J (ch' m) x (q, w) = b₀ m x (0, w) := by
  obtain ⟨ch, ch', a₀, b₀, hch, hch', h₀, hstat, hev⟩ :=
    exists_modelNeck M₁ M₂ hv₁ hv₂ hd₁ hd₂ hz₁ hz₂ hne hsys hread₁ hread₂
  have : Finite Pp₁ := (hv₁.finite.subset subset_union_right).to_subtype
  have hn₁ : ∀ m, (M₁.cover.nbhd (ch m) ∩ Pp₁).Nonempty := fun m => ⟨m, hch m, m.2⟩
  have hn₂ : ∀ m, (M₂.cover.nbhd (ch' m) ∩ Pm₂).Nonempty := fun m =>
    let ⟨q, hq, _⟩ := hch' m
    ⟨q, hq.2, hq.1⟩
  refine ⟨ch, ch', a₀, b₀, hch, hch', h₀, hstat, ?_⟩
  filter_upwards [hev,
    M₁.cover.eventually_isIsolatedCharts_top hv₁ hL₁ M₁.cover.isWeight_psi
      M₁.cover.isWeight_plateau ch hn₁,
    M₁.cover.eventually_isIsolatedCharts_top hv₁ hL₁' M₁.cover.isWeight_psi
      M₁.cover.isWeight_plateau ch hn₁,
    M₁.cover.eventually_isIsolatedCharts_top hv₁ hL₁ M₁.cover.isWeight_plateau
      M₁.cover.isWeight_plateau ch hn₁,
    M₁.cover.eventually_isIsolatedCharts_top hv₁ hL₁' M₁.cover.isWeight_psi
      M₁.cover.isWeight_psi ch hn₁,
    M₂.cover.eventually_isIsolatedCharts_bot hv₂ hL₂ M₂.cover.isWeight_psi
      M₂.cover.isWeight_plateau ch' hn₂,
    M₂.cover.eventually_isIsolatedCharts_bot hv₂ hL₂' M₂.cover.isWeight_psi
      M₂.cover.isWeight_plateau ch' hn₂,
    M₂.cover.eventually_isIsolatedCharts_bot hv₂ hL₂ M₂.cover.isWeight_plateau
      M₂.cover.isWeight_plateau ch' hn₂,
    M₂.cover.eventually_isIsolatedCharts_bot hv₂ hL₂' M₂.cover.isWeight_psi
      M₂.cover.isWeight_psi ch' hn₂] with r₀ hend h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, h4, fun m x hx hxr q hq w hw => ?_, h5, h6, h7, h8,
    fun m x hx hxr q hq w hw => ?_⟩
  · have h := hend.1 m x hx hxr (p₁, q) ⟨M₁.isOpen_params.2.1, hq⟩ w hw
    rwa [M₁.lead_eq_pathLead, M₁.zero_eq_pathZero] at h
  · have h := hend.2 m x hx hxr (p₂, q) ⟨M₂.isOpen_params.2.1, hq⟩ w hw
    rwa [M₂.lead_eq_pathLead, M₂.zero_eq_pathZero] at h

end BorderedFloer.Isotopy
