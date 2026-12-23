/-
Connections on a part of the cylinder over a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.LocalMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm

/-!
# Connections on a part of a cylinder

## Main definitions

* `FurtherProofs.PropertyP.IsConnectionOver J q S B`: the one-form `B` on the cylinder `ℝ × N` is a
  connection over the times in `S`.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.isConnectionPath`: the slices are a path of
  connections.
* `FurtherProofs.PropertyP.IsConnectionOver.continuousAt_curvature`: the curvature is continuous.
* `FurtherProofs.PropertyP.integrable_restrict_prod`: continuous functions are integrable over
  compact intervals of times.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {S : Set ℝ}

variable (J) in
/-- The one-form with components `B` on the cylinder `ℝ × N` is a connection over the times in `S`:
smooth there, with imaginary values, twisted. -/
structure IsConnectionOver (q : G → ℍ[ℝ]) (S : Set ℝ) (B : Fin 4 → ℝ × N → ℍ[ℝ]) : Prop where
  contMDiffAt (i : Fin 4) (p : ℝ × N) (hp : p.1 ∈ S) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) p
  re_eq_zero (i : Fin 4) (p : ℝ × N) (hp : p.1 ∈ S) : (B i p).re = 0
  smul (i : Fin 4) (g : G) (t : ℝ) (y : N) (ht : t ∈ S) :
    B i (t, g • y) = q g * B i (t, y) * (q g)⁻¹

/-- The slices of a connection on a part of the cylinder are a smooth path of connections. -/
theorem IsConnectionOver.isConnectionPath (hB : IsConnectionOver J q S B) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφS : ∀ t, φ t ∈ S) :
    IsConnectionPath J q fun t (i : Fin 3) y => B i.succ (φ t, y) where
  isConnection t i := ⟨fun y => (hB.contMDiffAt i.succ (φ t, y) (hφS t)).comp y
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt, fun y => hB.re_eq_zero i.succ (φ t, y) (hφS t),
    fun g y => hB.smul i.succ g (φ t) y (hφS t)⟩
  contMDiff i z := (hB.contMDiffAt i.succ (φ z.1, z.2) (hφS z.1)).comp z
    (f := fun z : ℝ × N => (φ z.1, z.2))
      ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

/-- The curvature of a connection over an open set of times is continuous there. -/
theorem IsConnectionOver.continuousAt_curvature [FiniteDimensional ℝ E] [IsManifold J ∞ N]
    {f : Fin 3 → (y : N) → TangentSpace J y} (hB : IsConnectionOver J q S B)
    (hf : IsLocalFrameOn J E ∞ f univ) (hS : IsOpen S) {p : ℝ × N} (hp : p.1 ∈ S) (i k : Fin 4) :
    ContinuousAt (curvature (isLocalFrameOn_cylinderFrame hf) B i k) p := by
  obtain ⟨φ, hφ, hφS, hφp⟩ := InstantonKnot.exists_contDiff_eventuallyEq_id hS hp
  have h1 : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : ℝ × N => B l (φ z.1, z.2) :=
    fun l z => (hB.contMDiffAt l (φ z.1, z.2) (hφS z.1)).comp z (f := fun z : ℝ × N => (φ z.1, z.2))
      ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  have h2 : ∀ l, (fun z : ℝ × N => B l (φ z.1, z.2)) =ᶠ[𝓝 p] B l := fun l => by
    filter_upwards [continuous_fst.continuousAt.eventually hφp] with z hz
    rw [hz, id]
  refine (contMDiff_curvature (isLocalFrameOn_cylinderFrame hf) h1
    i k).continuous.continuousAt.congr ?_
  filter_upwards [eventually_all.2 fun l => (h2 l).eventuallyEq_nhds] with z hz
  exact curvature_congr _ hz i k

/-- A function on the cylinder over a compact manifold that is continuous over a compact interval of
times is integrable there. -/
theorem integrable_restrict_prod [FiniteDimensional ℝ E] [IsManifold J ∞ N] [CompactSpace N]
    [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
    {f : Fin 3 → (y : N) → TangentSpace J y} (hf : IsLocalFrameOn J E ∞ f univ) {F : ℝ × N → ℝ}
    {a b : ℝ} (hF : ∀ p : ℝ × N, p.1 ∈ Icc a b → ContinuousAt F p) :
    Integrable F ((volume.restrict (Ioc a b)).prod (frameVolume f)) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have h1 : IntegrableOn F (Icc a b ×ˢ univ) (volume.prod (frameVolume f)) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
      fun p hp => (hF p hp.1).continuousWithinAt
  have h2 := h1.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2

end FurtherProofs.PropertyP
