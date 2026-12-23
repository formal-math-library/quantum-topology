/-
Two Riemannian metrics on an orbifold with the same frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.EndSlice

/-!
# The same frames

Two descriptions of a Riemannian orbifold by frames and gauges are identified by the identity.  Then
other metrics, smooth families of metrics and the volumes are the same for both.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.carryMetric`: a metric.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.isSmoothFamily_carryMetric`: smooth
  families of metrics.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.volume_eq`: the volumes.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T T' : MetricFrame I M n}

/-- Fields of matrices which depend smoothly on a parameter. -/
private theorem contMDiffOn_turn (h : T'.IsIdentification T (.refl M)) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {A : Λ → M → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k i j, ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : Λ × Cover I M =>
      (T.cover.turn k z.2 * A z.1 (proj z.2) * (T.cover.turn k z.2)ᵀ) i j)
        (univ ×ˢ T.cover.source k)) (k : T'.cover.Index) (i j : Fin n) :
    ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : Λ × Cover I M =>
      (T'.cover.turn k z.2 * A z.1 (proj z.2) * (T'.cover.turn k z.2)ᵀ) i j)
        (univ ×ˢ T'.cover.source k) := by
  have h1 : (MetricBundle.trivial T ℝ).forms.forms.IsSmoothFamily univ
      fun (l : Λ) x => tensor (A l x) := fun k => by
    refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2
      fun i => (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn
        (contMDiffOn_pi_space.2 (hA k i)))).congr fun z _ => ?_
    exact read_tensor k (fun y => A z.1 (proj y)) z.2
  have h2 := (h.trivial (V := ℝ)).forms.forms.contMDiffOn_read h1 k
  refine (((PiLp.proj 2 (fun _ : Fin n => ℝ) j : _ →L[ℝ] ℝ).contMDiff.comp
    (PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i : _ →L[ℝ] _).contMDiff
      ).comp_contMDiffOn (h2.mono fun z hz => ⟨hz.1, mem_univ _, hz.2⟩)).congr fun z _ => ?_
  exact (congrArg (fun p : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ => p i j)
    (read_tensor k (fun y => A z.1 (proj y)) z.2)).symm

namespace IsIdentification

/-- A metric over `T` as one over `T'`, which has the same frames. -/
def carryMetric (h : T'.IsIdentification T (.refl M)) (G : T.Stretch) : T'.Stretch where
  toFun := G.toFun
  det_pos := G.det_pos
  contMDiffOn k i j := (contMDiffOn_turn h (A := fun _ : ℝ => G.toFun) (fun k i j =>
    (G.contMDiffOn k i j).comp contMDiffOn_snd fun _ hz => hz.2) k i j).comp
      (contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞
        fun y : Cover I M => ((0 : ℝ), y)).contMDiffOn fun _ hy => ⟨mem_univ _, hy⟩

/-- Smooth families of metrics. -/
theorem isSmoothFamily_carryMetric (h : T'.IsIdentification T (.refl M)) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch} (hG : IsSmoothFamily G) :
    IsSmoothFamily fun l => h.carryMetric (G l) :=
  contMDiffOn_turn h (A := fun l => (G l).toFun) hG

/-- The volumes agree. -/
theorem volume_eq [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (h : T'.IsIdentification T (.refl M)) : T'.volume = T.volume := by
  simpa using h.map_restrict

end IsIdentification

end FurtherProofs.Orbifold.MetricFrame
