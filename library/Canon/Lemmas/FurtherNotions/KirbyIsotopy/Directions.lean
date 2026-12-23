/-
Charts of directions, and the boxes they give in the tubes of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Directions
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Tube

/-!
# Boxes in the tubes of the 1-handles

A chart of the sphere of directions, whose domain is the plane, gives a box in the tube of a
1-handle: its pages are parts of the spheres round the centre of a foot.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsDirectionChart N P`: the plane parametrises an open set of
  directions.

## Main results

* `FurtherNotions.RelativeHandlebody.IsDirectionChart.isBox`: the box.
-/

open Set Function Filter Metric Topology TopologicalSpace FurtherNotions.KirbyFullness
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The map `N` parametrises an open set of unit vectors by the plane, and `P` is a smooth left
inverse. -/
structure IsDirectionChart (N : E2 → Space) (P : Space → E2) : Prop where
  contDiff : ContDiff ℝ ∞ N
  norm_eq : ∀ x, ‖N x‖ = 1
  contDiffAt : ∀ x, ContDiffAt ℝ ∞ P (N x)
  leftInverse : LeftInverse P N

namespace IsDirectionChart

variable {N : E2 → Space} {P : Space → E2} (h : IsDirectionChart N P)
include h

/-- The point at the distance `r` in a direction of the chart has the norm `r`. -/
theorem norm_smul_eq {r : ℝ} (hr : 0 < r) (x : E2) : ‖r • N x‖ = r := by
  rw [norm_smul, h.norm_eq, mul_one, Real.norm_of_nonneg hr.le]

/-- A point determines its distance from the origin and its place in the chart of directions. -/
theorem eq_of_smul_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {x x' : E2}
    (e : r • N x = r' • N x') : r = r' ∧ x = x' := by
  have h1 : r = r' := by rw [← h.norm_smul_eq hr x, e, h.norm_smul_eq hr']
  subst h1
  exact ⟨rfl, h.leftInverse.injective (smul_right_injective _ hr.ne' e)⟩

/-- Polar coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_smul {z : ℝ × E2} (hz : 0 < z.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ (fun z : ℝ × E2 => z.1 • N z.2) z := by
  have hf : ContDiff ℝ ∞ fun z : ℝ × E2 => z.1 • N z.2 :=
    contDiff_fst.smul (h.contDiff.comp contDiff_snd)
  have hne : z.1 • N z.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_smul_eq hz]; exact hz.ne')
  have hdir : ∀ {y : ℝ × E2}, 0 < y.1 → ‖y.1 • N y.2‖⁻¹ • y.1 • N y.2 = N y.2 := fun hy => by
    rw [h.norm_smul_eq hy, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
  let G : Space → ℝ × E2 := fun v => (‖v‖, P (‖v‖⁻¹ • v))
  have hG : DifferentiableAt ℝ G (z.1 • N z.2) := by
    have h1 : DifferentiableAt ℝ (fun v : Space => ‖v‖) (z.1 • N z.2) :=
      (contDiffAt_norm ℝ hne).differentiableAt (n := 1) (by simp)
    refine h1.prodMk (DifferentiableAt.comp (z.1 • N z.2) (g := P) ?_ ?_)
    · rw [hdir hz]
      exact (h.contDiffAt z.2).differentiableAt (by simp)
    · exact (h1.inv (norm_ne_zero_iff.2 hne)).smul differentiableAt_id
  have hGf : G ∘ (fun y : ℝ × E2 => y.1 • N y.2) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
    show (_, P (‖y.1 • N y.2‖⁻¹ • y.1 • N y.2)) = y
    rw [hdir hy, h.leftInverse, h.norm_smul_eq hy]
  have hfd := (hf.differentiable (by simp) z).hasFDerivAt
  have hi : Injective (fderiv ℝ (fun z : ℝ × E2 => z.1 • N z.2) z) := by
    have h2 := (hG.hasFDerivAt.comp z hfd).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq hGf)
    refine LeftInverse.injective (g := fderiv ℝ G (z.1 • N z.2)) fun v => ?_
    exact congrArg (fun L : ℝ × E2 →L[ℝ] ℝ × E2 => L v) h2
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun _ => hf.contDiffAt) hfd ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi

/-- **Boxes in a tube.**  A chart of directions gives a box in the tube of a handle. -/
theorem isBox {R : Region} {x₀ : R.Front} {φ : AttachingMap} (hφ : φ ∈ R.feet) {J : Set ℝ}
    (hJ : IsOpen J) (hN : ∀ r ∈ J, ∀ x, r • N x ∈ R.collar φ) (h0 : ∀ r ∈ J, 0 < r) :
    IsBox (𝓡 3) J univ fun z : ℝ × E2 => R.tube x₀ φ (z.1 • N z.2) where
  isOpen_fst := hJ
  isOpen_snd := isOpen_univ
  isPreconnected := isPreconnected_univ
  isLocalDiffeomorphAt z hz := (h.isLocalDiffeomorphAt_smul (h0 _ hz.1)).comp (𝓡 3) R.Front
    (Region.isLocalDiffeomorphAt_tube hφ (hN _ hz.1 _))
  injOn z hz z' hz' e := by
    obtain ⟨h1, h2⟩ := h.eq_of_smul_eq (h0 _ hz.1) (h0 _ hz'.1)
      (Region.injOn_tube hφ (hN _ hz.1 _) (hN _ hz'.1 _) e)
    exact Prod.ext h1 h2

end IsDirectionChart

/-- A chart of the directions in a cone is a chart of directions. -/
theorem _root_.FurtherNotions.KirbyFullness.IsDirections.isDirectionChart {N : E2 → Space}
    {P : Space → E2} {D : Set Space} (h : IsDirections N P D) : IsDirectionChart N P where
  contDiff := h.contDiff
  norm_eq := h.norm_eq
  contDiffAt x := h.contDiffAt _ (by simpa using h.smul_mem x 1 one_pos)
  leftInverse x := by simpa using h.apply_smul x 1 one_pos

/-- **Stereographic projection.**  The directions other than `p` have a chart. -/
theorem exists_isDirectionChart {p : Space} (hp : ‖p‖ = 1) :
    ∃ N P, IsDirectionChart N P ∧ (∀ v, ‖v‖ = 1 → v ≠ p → N (P v) = v) ∧
      ∀ x, inner ℝ p (N x) * (‖x‖ ^ 2 + 4) = ‖x‖ ^ 2 - 4 := by
  obtain ⟨N, P, h, hN⟩ := exists_isDirections_ne hp
  refine ⟨N, P, h.isDirectionChart, fun v hv hvp => ?_, hN⟩
  simpa [hv] using h.norm_smul_apply v
    (((inner_lt_one_iff_real_of_norm_eq_one hp hv).2 hvp.symm).trans_eq hv.symm)

/-- **Central projection.**  The directions in the upper half-space (`σ = 1`) and in the lower
half-space (`σ = -1`) have a chart. -/
theorem exists_isDirectionChart_half {σ : ℝ} (hσ : |σ| = 1) :
    ∃ N P, IsDirectionChart N P ∧ (∀ x, 0 < σ * N x 2) ∧
      (∀ v, ‖v‖ = 1 → 0 < σ * v 2 → N (P v) = v) ∧ ∀ x, N x 2 ^ 2 * (‖x‖ ^ 2 + 1) = 1 := by
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have h := isDirections_central hσ2
  refine ⟨_, _, h.isDirectionChart, fun x => by simpa using h.smul_mem x 1 one_pos,
    fun v hv hv2 => by simpa [hv] using h.norm_smul_apply v hv2, fun x => ?_⟩
  have h1 : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity
  show ((√(1 + x 0 ^ 2 + x 1 ^ 2))⁻¹ * σ) ^ 2 * _ = 1
  rw [mul_pow, hσ2, mul_one, inv_pow, Real.sq_sqrt h1.le, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, add_comm _ (1 : ℝ), ← add_assoc, inv_mul_cancel₀ h1.ne']

end FurtherNotions.RelativeHandlebody

end
