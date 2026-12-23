/-
The solid angle of a smooth closed curve is a smooth circle-valued map on the complement of the
curve.
-/
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Knot.LinkingPotential

/-!
# Smoothness of the solid angle

The solid angle under which a closed curve is seen from a point off the curve is defined modulo
`4π` (`GaussLinking.solidAngle`, `Knot.solidAngleAt`); it is continuous on the complement of the
curve.  For a smooth curve it is smooth there, in the sense of `AddCircle.HasSmoothLiftsOn`: near
every point of the complement it is the class of a smooth real function.  Indeed, on a ball where
one monopole potential is defined along the whole curve, the solid angle is the class of the
integral of that potential along the curve, and the integral of a smooth function over a segment
depends smoothly on parameters.

## Main results

* `GaussLinking.contDiffAt_monopole`: the monopole potential is smooth off its half-line.
* `GaussLinking.hasSmoothLiftsOn_solidAngle`, `Knot.hasSmoothLiftsOn_solidAngleAt`: the solid
  angle of a smooth closed curve is a smooth circle-valued map on the complement of the curve.
-/

open Set Filter Topology
open scoped ContDiff

namespace GaussLinking

/-- The monopole potential `monopole n r ξ` is a smooth function of `(r, ξ)` off the half-line
spanned by `-n`. -/
theorem contDiffAt_monopole (n : ℝ × ℝ × ℝ) {r ξ : ℝ × ℝ × ℝ}
    (h : 0 < Real.sqrt (dot3 r r) + dot3 n r) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => monopole n q.1 q.2) (r, ξ) := by
  have hr : 0 < dot3 r r := dot3_self_pos_of_pos h
  have h0 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dot3 q.1 q.1) (r, ξ) := by
    unfold dot3
    fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => Real.sqrt (dot3 q.1 q.1))
      (r, ξ) := h0.sqrt hr.ne'
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dot3 n q.1) (r, ξ) := by
    unfold dot3
    fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => det3 n q.1 q.2) (r, ξ) := by
    unfold det3
    fun_prop
  unfold monopole
  exact h3.div (h1.mul (h1.add h2)) (mul_pos (Real.sqrt_pos.2 hr) h).ne'

/-- **The solid angle is smooth.**  The solid angle under which a closed smooth curve `K` is seen,
which is defined modulo `4π`, is a smooth circle-valued map on the complement of the curve: near
every point off the curve it is the class of a smooth real function. -/
theorem hasSmoothLiftsOn_solidAngle {K : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hK : ContDiff ℝ ∞ K)
    (hp : Function.Periodic K T) :
    AddCircle.HasSmoothLiftsOn (solidAngle T K) {x | ∀ u, K u ≠ x} := by
  intro x₀ hx₀
  rcases eq_or_ne T 0 with rfl | hT
  · exact ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, contDiffOn_const, fun y _ => by
      rw [solidAngle_zero]; rfl⟩
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by exact_mod_cast le_top)
  obtain ⟨T', hT', hp'⟩ := exists_pos_periodic hT hp
  have hT0 : K T = K 0 := by simpa using hp 0
  -- a direction that is good at `x₀`, hence on a ball around `x₀`
  obtain ⟨n, hn, hg, -, -⟩ := exists_good_direction (x := fun u => K u - x₀)
    (hK1.sub contDiff_const) (fun u => sub_ne_zero.2 (hx₀ u)) dot3_e₁ dot3_e₁
  have hUn : {x | ∀ u, 0 < Real.sqrt (dot3 (K u - x) (K u - x)) + dot3 n (K u - x)} ∈ 𝓝 x₀ :=
    eventually_good_direction (c₂ := fun x : ℝ × ℝ × ℝ => x) hT' hK.continuous continuous_id
      hp' hg
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hUn
  -- the integral of the monopole potential over a period, rescaled to `[0, 1]`
  let ψ : ℝ × ℝ × ℝ → ℝ → ℝ := fun x s => monopole n (K (T * s) - x) (deriv K (T * s))
  have hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Metric.ball x₀ ε ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨x, s⟩ ⟨hx, -⟩
    have hinner : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℝ =>
        (K (T * q.2) - q.1, deriv K (T * q.2)) := by
      have hd : ContDiff ℝ ∞ (deriv K) := (contDiff_infty_iff_deriv.1 hK).2
      have hlin : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℝ => T * q.2 :=
        contDiff_const.mul contDiff_snd
      exact ((hK.comp hlin).sub contDiff_fst).prodMk (hd.comp hlin)
    have hcomp := (contDiffAt_monopole n (ξ := deriv K (T * s)) (hball hx (T * s))).comp (x, s)
      hinner.contDiffAt
    exact hcomp.contDiffWithinAt
  have hsmooth : ContDiffOn ℝ ∞ (fun x => T * ∫ s in (0 : ℝ)..1, ψ x s) (Metric.ball x₀ ε) :=
    contDiffOn_const.mul (contDiffOn_intervalIntegral_of_convex (convex_ball x₀ ε)
      Metric.isOpen_ball.uniqueDiffOn hψ)
  refine ⟨Metric.ball x₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    fun x => T * ∫ s in (0 : ℝ)..1, ψ x s, hsmooth, fun y hy => ?_⟩
  rw [solidAngle_eq_coe hK1 hT0 hn (hball hy)]
  congr 1
  have := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u => monopole n (K u - y) (deriv K u)) (a := 0) (b := 1) T
  rw [mul_zero, mul_one, smul_eq_mul] at this
  exact this

end GaussLinking

namespace Knot

open GaussLinking

/-- **The solid angle of a smooth closed curve is smooth.**  The solid angle under which a closed
smooth curve `C` of period `2π` in Euclidean 3-space is seen, which is defined modulo `4π`, is a
smooth circle-valued map on the complement of the curve. -/
theorem hasSmoothLiftsOn_solidAngleAt {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C (2 * Real.pi)) :
    AddCircle.HasSmoothLiftsOn (solidAngleAt C) (range C)ᶜ := by
  intro x₀ hx₀
  obtain ⟨U, hU, hxU, g, hg, hgΩ⟩ := hasSmoothLiftsOn_solidAngle
    (K := fun u => coords3 (C u)) (T := 2 * Real.pi) (coords3.contDiff.comp hC)
    (fun u => congrArg coords3 (hp u)) (coords3 x₀) fun u h => hx₀ ⟨u, coords3_injective h⟩
  exact ⟨coords3 ⁻¹' U, hU.preimage coords3.continuous, hxU, g ∘ coords3,
    hg.comp coords3.contDiff.contDiffOn (mapsTo_preimage _ _), fun y hy => hgΩ _ hy⟩

end Knot
