/-
The turns of the horizontal lines of a band against a field on the surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FloerAnalysis.ISO.BandField
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SpinClass.GraphTurns

/-!
# Horizontal lines against a field

The velocity of the horizontal line of a band at some height turns a number of times against a
field without zeros along the line.  Lines between which the field has no zeros turn alike, and the
line at height zero is the core.

## Main definitions

* `FurtherProofs.FloerNaturality.LineTurns`: the turns of a horizontal line.

## Main results

* `FurtherProofs.FloerNaturality.lineTurns_iff`: lines with no zeros between them turn alike.
* `FurtherProofs.FloerNaturality.LineTurns.winds_velocity`: the turns of the core.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
  FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The horizontal line of the band `G` at height `h` turns `n` times against the field `Y`. -/
def LineTurns (G : ℝ × ℝ → S) (Y : S → ℂ) (h : ℝ) (n : ℤ) : Prop :=
  Winds (fun t => bandDeriv G (t, h) (1, 0) / Y (G (t, h))) n

/-- The turns depend on the values of the field on the line. -/
theorem LineTurns.congr {G : ℝ × ℝ → S} {Y Y' : S → ℂ} {h : ℝ} {n : ℤ} (H : LineTurns G Y h n)
    (e : ∀ t, Y' (G (t, h)) = Y (G (t, h))) : LineTurns G Y' h n :=
  (congrArg (Winds · n) (funext fun t => by rw [e t])).mpr H

variable [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G) {Y : S → ℂ} {O : Set S}
  (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O))
  (hY0 : ∀ p ∈ O, Y p ≠ 0)
include hG hY hY0

/-- The velocities of the lines over the field are continuous. -/
theorem continuousOn_bandDeriv_div :
    ContinuousOn (fun p : ℝ × ℝ => bandDeriv G p (1, 0) / Y (G p)) (G ⁻¹' O) := by
  intro p₀ hp₀
  set ψ := chartAt ℂ (G p₀)
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (G p₀)
  have hGc := hG.contMDiff.continuous
  have hmem : G ⁻¹' O ∩ G ⁻¹' ψ.source ∈ 𝓝[G ⁻¹' O] p₀ := inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (hGc.continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds (mem_chart_source ℂ _))))
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hD : ContinuousAt (fun p => fderiv ℝ (fun x => ψ (G x)) p (1, 0)) p₀ :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G p₀))).continuousAt_fderiv
      one_ne_zero).clm_apply continuousAt_const
  have hC : ContinuousWithinAt (fun p => TransverseField.component Y ψ (G p))
      (G ⁻¹' O ∩ G ⁻¹' ψ.source) p₀ :=
    ((hY ψ hψ).comp hGc.continuousOn fun p hp => ⟨hp.2, hp.1⟩) p₀ ⟨hp₀, mem_chart_source ℂ _⟩
  have hd : ∀ p, G p ∈ ψ.source → deriv (ψ ∘ (chartAt ℂ (G p)).symm) (chartAt ℂ (G p) (G p)) ≠ 0 :=
    fun p hp => ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ
      (mem_chart_source ℂ _) hp
  have key : ∀ p, G p ∈ ψ.source → bandDeriv G p (1, 0) / Y (G p) =
      fderiv ℝ (fun x => ψ (G x)) p (1, 0) / TransverseField.component Y ψ (G p) := fun p hp => by
    rw [(hG.hasFDerivAt_chartAt hψ hp).fderiv]
    exact (mul_div_mul_left _ _ (hd p hp)).symm
  exact (hD.continuousWithinAt.div hC (mul_ne_zero (hd p₀ (mem_chart_source ℂ _))
    (hY0 _ hp₀))).congr (fun p hp => key p hp.2) (key p₀ (mem_chart_source ℂ _))

omit [RiemannSurface S] hY in
/-- They do not vanish. -/
theorem bandDeriv_div_ne_zero {p : ℝ × ℝ} (hp : |p.2| < 1) (hpO : G p ∈ O) :
    bandDeriv G p (1, 0) / Y (G p) ≠ 0 :=
  div_ne_zero (fun e => by
    have := hG.bandDeriv_injective hp (e.trans (map_zero _).symm)
    simp at this) (hY0 _ hpO)

/-- **Lines with no zeros between them turn alike.** -/
theorem lineTurns_iff {h h' : ℝ} (hh : |h| < 1) (hh' : |h'| < 1)
    (hO : ∀ t, ∀ l ∈ Icc (0 : ℝ) 1, G (t, (1 - l) * h + l * h') ∈ O) {n : ℤ} :
    LineTurns G Y h n ↔ LineTurns G Y h' n := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hb : ∀ l ∈ Icc (0 : ℝ) 1, |(1 - l) * h + l * h'| < 1 := fun l hl =>
    abs_lt.2 ((convex_Ioo (-1 : ℝ) 1) (abs_lt.1 hh) (abs_lt.1 hh') (sub_nonneg.2 hl.2) hl.1
      (sub_add_cancel 1 l))
  have h := winds_iff_of_homotopy (n := n) (G := fun l t =>
    bandDeriv G (t, (1 - l) * h + l * h') (1, 0) / Y (G (t, (1 - l) * h + l * h')))
    ((continuousOn_bandDeriv_div hG hY hY0).comp
      (f := fun z : ℝ × ℝ => (z.2, (1 - z.1) * h + z.1 * h')) (by fun_prop)
      fun z hz => hO z.2 z.1 hz.1)
    (fun l hl t => bandDeriv_div_ne_zero hG hY0 (hb l hl) (hO t l hl))
    fun l _ t => by
      have e := hG.bandDeriv_periodic_int 1 t ((1 - l) * h + l * h')
      have e' := hG.periodic t ((1 - l) * h + l * h')
      simp only [Int.cast_one, one_mul] at e
      simp only [e, e']
  simpa [LineTurns] using h

/-- A line off the zeros turns some number of times. -/
theorem exists_lineTurns {h : ℝ} (hh : |h| < 1) (hO : ∀ t, G (t, h) ∈ O) :
    ∃ n, LineTurns G Y h n := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  refine exists_winds ((continuousOn_bandDeriv_div hG hY hY0).comp_continuous
    (f := fun t : ℝ => (t, h)) (by fun_prop) hO)
    (fun t => bandDeriv_div_ne_zero hG hY0 hh (hO t)) fun t => ?_
  have e := hG.bandDeriv_periodic_int 1 t h
  simp only [Int.cast_one, one_mul] at e
  simp only [e, hG.periodic]

omit hY hY0 in
/-- **The turns of the core.** -/
theorem LineTurns.winds_velocity {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ))
    (hcG : ∀ s, G (s, 0) = c (Circle.exp s)) {n : ℤ} (h : LineTurns G Y 0 n) :
    Winds (fun θ => velocity c (Circle.exp θ) / Y (c (Circle.exp θ))) n := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  refine (congrArg (Winds · n) (funext fun θ => ?_)).mp h
  rw [hcG, hG.velocity_eq hc (q := fun s => (s, 0)) ((hasDerivAt_id θ).prodMk
    (hasDerivAt_const θ (0 : ℝ))) (Eventually.of_forall fun s => (hcG s).symm)]

end FurtherProofs.FloerNaturality
