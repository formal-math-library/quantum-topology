/-
Moving finitely many points of a Riemann surface by diffeomorphisms.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MarkMoves

/-!
# Moving points by their coordinates

Finitely many distinct points of a Riemann surface are moved to all nearby positions by a smooth
family of orientation preserving diffeomorphisms whose parameters are the changes of the
coordinates of the points.

## Main definitions

* `FurtherTheory.FloerNaturality.IsPushFamily`: such families.

## Main results

* `FurtherTheory.FloerNaturality.exists_isPushFamily`: there is one.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis Metric

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*} [Fintype ι]

/-- The diffeomorphisms `Φ v` move the points `m i` by changing their coordinates by `v i`, for
all `v` of norm less than `ρ`. -/
structure IsPushFamily (m : ι → S) (ρ : ℝ)
    (Φ : (ι → ℂ) → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ι → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : (ι → ℂ) × S => Φ q.1 q.2
  zero : ∀ x, Φ 0 x = x
  isOrientationPreservingOn : ∀ v, IsOrientationPreservingOn (Φ v) univ
  mem_target : ∀ v ∈ ball (0 : ι → ℂ) ρ, ∀ i,
    chartAt ℂ (m i) (m i) + v i ∈ (chartAt ℂ (m i)).target
  apply_eq : ∀ v ∈ ball (0 : ι → ℂ) ρ, ∀ i,
    Φ v (m i) = (chartAt ℂ (m i)).symm (chartAt ℂ (m i) (m i) + v i)

/-- Distinct points are moved by a smooth family of diffeomorphisms. -/
theorem exists_isPushFamily [RiemannSurface S] {m : ι → S} (hm : Injective m) :
    ∃ (ρ : ℝ) (Φ : (ι → ℂ) → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S), 0 < ρ ∧ IsPushFamily m ρ Φ := by
  obtain ⟨G, hG, hGm⟩ := StableMappingClass.Recon.exists_markFamily (I := 𝓘(ℝ, ℂ)) hm
    fun _ => BoundarylessManifold.isInteriorPoint
  choose Φ hΦ _ using hG.exists_diffeomorph
  have hΦG : ∀ v x, Φ v x = G v x := fun v x => congrFun (hΦ v) x
  set q : (ι → ℂ) → ι → S := fun v i =>
    (chartAt ℂ (m i)).symm (chartAt ℂ (m i) (m i) + v i)
  have hadd : ∀ i, ContinuousAt (fun v : ι → ℂ => chartAt ℂ (m i) (m i) + v i) 0 := fun i =>
    (continuous_const.add (continuous_apply i)).continuousAt
  have htarget : ∀ᶠ v in 𝓝 (0 : ι → ℂ), ∀ i,
      chartAt ℂ (m i) (m i) + v i ∈ (chartAt ℂ (m i)).target := eventually_all.2 fun i =>
    (hadd i).eventually_mem ((chartAt ℂ (m i)).open_target.mem_nhds (by simp))
  have hq : Tendsto q (𝓝 0) (𝓝 m) := tendsto_pi_nhds.2 fun i => by
    have h1 := ((chartAt ℂ (m i)).continuousAt_symm (mem_chart_target ℂ (m i))).tendsto
    rw [(chartAt ℂ (m i)).left_inv (mem_chart_source ℂ (m i))] at h1
    refine h1.comp ?_
    simpa using (hadd i).tendsto
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (htarget.and (hq.eventually hGm))
  refine ⟨ρ, Φ, hρ, ?_, fun x => (hΦG 0 x).trans (hG.zero x), fun v => ?_,
    fun v hv => (hball v hv).1, fun v hv i => ?_⟩
  · exact hG.contMDiff.congr fun q => hΦG q.1 q.2
  · have hline : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ι → ℂ).prod 𝓘(ℝ, ℂ)) ∞
        fun q : ℝ × S => (q.1 • v, q.2) :=
      ((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h1 := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy (fun s : ℝ => Φ (s • v))
      ((hG.contMDiff.comp hline).congr fun q => hΦG (q.1 • v) q.2)
      (fun x => by rw [zero_smul, hΦG, hG.zero]) 1
    rwa [one_smul] at h1
  · obtain ⟨h1, h2⟩ := hball v hv
    refine (hΦG v (m i)).trans ((congrArg (fun w => G w (m i)) (funext fun j => ?_)).trans (h2 i))
    simp [q, (chartAt ℂ (m j)).right_inv (h1 j)]

end FurtherTheory.FloerNaturality
