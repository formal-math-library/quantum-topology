/-
A reparametrisation of the line chart which is smooth only off the line.
-/
import Mathlib.Tactic
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# A reparametrisation of the line chart which is not smooth along the line

The double cover `(x₀, z) ↦ (x₀, z²)` of space branched along a line, and its composite with
`z ↦ |z|² z`, are both smooth charts off the line with the same orbits.  The change from the first
to the second is `z ↦ z / |z| ^ (2/3)`, smooth off the line and continuous along it.  So no bifold
atlas has both: this separates smooth lifts of changes of charts from continuous ones.

* `GaugeAnalysis.WebsExamples.radialChart_eq`: the second chart is the first after `z ↦ |z|² z`.
* `GaugeAnalysis.WebsExamples.not_lift_radialChart`: no smooth lift from the first to the second.
* `GaugeAnalysis.WebsExamples.not_bifoldAtlas_radialChart`: no atlas has the two as charts.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics InstantonWeb InstantonWeb.FlatModel

namespace GaugeAnalysis.WebsExamples

/-- The chart `(x₀, z) ↦ (x₀, z²)` around a line. -/
def squareChart (x : Coord 3) : Coord 3 := pt (x 0) (x 1 ^ 2 - x 2 ^ 2) (2 * x 1 * x 2)

/-- The chart `(x₀, z) ↦ (x₀, (|z|² z)²)`. -/
def radialChart (x : Coord 3) : Coord 3 :=
  pt (x 0) ((x 1 ^ 2 + x 2 ^ 2) ^ 2 * (x 1 ^ 2 - x 2 ^ 2))
    ((x 1 ^ 2 + x 2 ^ 2) ^ 2 * (2 * x 1 * x 2))

/-- The second chart is the first one after the smooth bijection `z ↦ |z|² z` of the normal
planes. -/
theorem radialChart_eq (x : Coord 3) : radialChart x =
    squareChart (pt (x 0) ((x 1 ^ 2 + x 2 ^ 2) * x 1) ((x 1 ^ 2 + x 2 ^ 2) * x 2)) :=
  coord_ext fun k => by fin_cases k <;> simp [radialChart, squareChart] <;> ring

/-- A map which is differentiable at the origin does not change the first chart into the
second. -/
theorem not_lift_radialChart {ψ : Coord 3 → Coord 3} (hd : DifferentiableAt ℝ ψ 0) (h0 : ψ 0 = 0) :
    ¬ ∀ᶠ r in 𝓝 0, radialChart (ψ r) = squareChart r := by
  intro h
  set c : ℝ → Coord 3 := fun s => s • EuclideanSpace.single (1 : Fin 3) 1 with hc
  set f : ℝ → ℝ := fun s => ψ (c s) 1 ^ 2 + ψ (c s) 2 ^ 2 with hf
  have hc0 : c 0 = 0 := by simp [c]
  have hcd : DifferentiableAt ℝ c 0 := differentiableAt_id.smul_const _
  have hfd : DifferentiableAt ℝ f 0 := by
    have hk : ∀ k : Fin 3, DifferentiableAt ℝ (fun s => ψ (c s) k) 0 := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp (0 : ℝ)
        ((hc0 ▸ hd : DifferentiableAt ℝ ψ (c 0)).comp 0 hcd)
    exact ((hk 1).pow 2).add ((hk 2).pow 2)
  have hf0 : f 0 = 0 := by simp [f, hc0, h0]
  have hev : ∀ᶠ s in 𝓝 0, f s ^ 6 = (s ^ 4) ^ 1 := by
    filter_upwards [(hcd.continuousAt.tendsto.mono_right (hc0 ▸ le_refl _)).eventually h] with s hs
    have h1 := congrArg (fun x : Coord 3 => x 1) hs
    have h2 := congrArg (fun x : Coord 3 => x 2) hs
    simp only [radialChart, squareChart, pt_one, pt_two] at h1 h2
    have hc1 : c s 1 = s := by simp [c]
    have hc2 : c s 2 = 0 := by simp [c]
    rw [hc1, hc2] at h1 h2
    calc f s ^ 6 = ((f s) ^ 2 * (ψ (c s) 1 ^ 2 - ψ (c s) 2 ^ 2)) ^ 2 +
          ((f s) ^ 2 * (2 * ψ (c s) 1 * ψ (c s) 2)) ^ 2 := by simp only [f]; ring
      _ = (s ^ 4) ^ 1 := by
        simp only [f]
        rw [h1, h2]
        ring
  obtain ⟨C, hC, hbound⟩ := hfd.hasFDerivAt.isBigO_sub.exists_pos
  rw [IsBigOWith] at hbound
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, C ^ 6 * s ^ 2 < 1 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually (eventually_lt_nhds one_pos)
  obtain ⟨s, ⟨hs, h6, hlt⟩, hne⟩ := (((hbound.and (hev.and hsmall)).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).and self_mem_nhdsWithin).exists
  replace hne : s ≠ 0 := hne
  simp only [hf0, sub_zero, Real.norm_eq_abs] at hs
  have hle : f s ^ 6 ≤ C ^ 6 * s ^ 6 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hs 6
    rwa [mul_pow, (show Even 6 by decide).pow_abs, (show Even 6 by decide).pow_abs] at this
  have h4 : 0 < s ^ 4 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hlt h4]

/-- **No bifold atlas of space has both charts around a point of the line.** -/
theorem not_bifoldAtlas_radialChart {S : Set (Coord 3)}
    (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S) (i j : A.Index) (hi : (0 : Coord 3) ∈ A.domain i)
    (hj : (0 : Coord 3) ∈ A.domain j) (hi' : EqOn (A.chart i) squareChart (A.domain i))
    (hj' : EqOn (A.chart j) radialChart (A.domain j)) : False := by
  obtain ⟨U, ψ, hU, h0, hUi, hψ0, hmaps, hsmooth, hover⟩ := A.exists_lift i j 0 hi 0 hj (by
    rw [hi' hi, hj' hj]
    simp [squareChart, radialChart])
  refine not_lift_radialChart ((hsmooth.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp))
    hψ0 ?_
  filter_upwards [hU.mem_nhds h0] with r hr
  rw [← hj' (hmaps hr), hover r hr, hi' (hUi hr)]

end GaugeAnalysis.WebsExamples
