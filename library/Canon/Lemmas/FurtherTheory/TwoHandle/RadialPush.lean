/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneIsotopy.Radial
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Pushing a solid cylinder away from a vertical segment

Let `w` be a point of the plane and `0 < r < R`, `0 < s ≤ 1`, `0 < c < c'`.  There is an isotopy of
`ℝ² × ℝ` which keeps the heights, moves every point away from the vertical line over `w`, along a
horizontal ray, and is the identity outside the solid cylinder of radius `R` about this line
between the heights `-c'` and `c'`.  At the end, every point between the heights `-c` and `c` which
was at a distance more than `s * r` from the line is at a distance more than `r`.

## Main results

* `FurtherTheory.TwoHandle.exists_push`: this isotopy, with the family of its inverses.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

/-- The factor of the radial isotopy is at most `1`. -/
theorem radialFactor_le_one {c r R : ℝ} (hc1 : c ≤ 1) (hrR : r ^ 2 < R ^ 2) (t u : ℝ) :
    PlaneIsotopy.radialFactor c r R t u ≤ 1 :=
  (PlaneIsotopy.monotone_radialFactor hc1 hrR t (le_max_left u (R ^ 2))).trans_eq
    (PlaneIsotopy.radialFactor_of_le hrR t (le_max_right u (R ^ 2)))

/-- The radial scaling isotopy of the plane, `PlaneIsotopy.exists_radial_isotopy`, moves every point
towards the origin. -/
theorem exists_radial_shrink {c r R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hrR : r < R) :
    ∃ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
        (ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ q, (G q).1 = q.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ t, ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, G (t, x) = (t, x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, G (1, x) = (1, c • x)) ∧
      ∀ t x, ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (G (t, x)).2 = a • x := by
  have hsq : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr.le (by norm_num)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective
    (h := fun t (x : EuclideanSpace ℝ (Fin 2)) => PlaneIsotopy.radialFactor c r R t (‖x‖ ^ 2) • x)
    (PlaneIsotopy.contDiff_radialFactor_smul c r R)
    (fun t => ⟨PlaneIsotopy.radial_injective hc (PlaneIsotopy.monotone_radialFactor hc1 hsq t)
        (PlaneIsotopy.le_radialFactor hc1 t),
      PlaneIsotopy.radial_surjective hc (PlaneIsotopy.continuous_radialFactor c r R t)
        (PlaneIsotopy.le_radialFactor hc1 t)⟩)
    (fun t x => PlaneIsotopy.exists_equiv_hasFDerivAt_of_le hc
      ((((PlaneIsotopy.contDiff_radialFactor_smul c r R).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x).hasFDerivAt fun y z =>
        PlaneIsotopy.le_norm_radial_sub (PlaneIsotopy.monotone_radialFactor hc1 hsq t)
          (PlaneIsotopy.le_radialFactor hc1 t) z y)
  refine ⟨G, fun q => ?_, fun x => ?_, fun t x hx => ?_, fun x hx => ?_, fun t x => ?_⟩
  · obtain ⟨t, x⟩ := q
    rw [hG]
  · rw [hG, PlaneIsotopy.radialFactor_zero, one_smul]
  · rw [hG, PlaneIsotopy.radialFactor_of_le hsq, one_smul]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact pow_le_pow_left₀ (hr.le.trans hrR.le) hx.le 2
  · rw [hG, PlaneIsotopy.radialFactor_one_of_le hsq]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  · exact ⟨PlaneIsotopy.radialFactor c r R t (‖x‖ ^ 2),
      hc.trans_le (PlaneIsotopy.le_radialFactor hc1 t _), radialFactor_le_one hc1 hsq t _,
      by rw [hG]⟩

/-- A smooth map of a product of normed spaces, regarded as a product of manifolds, is smooth. -/
theorem contDiff_of_contMDiff_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × V → ℝ × V}
    (h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ f) : ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- **Pushing away from a vertical segment.**  See the introduction of this file. -/
theorem exists_push (w : EuclideanSpace ℝ (Fin 2)) {s r R c c' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hc' : c < c') :
    ∃ T S : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ S ∧
      (∀ τ p, S (τ, T (τ, p)) = p) ∧ (∀ τ p, T (τ, S (τ, p)) = p) ∧ (∀ p, T (0, p) = p) ∧
      (∀ τ, ∀ p ∉ Metric.closedBall w R ×ˢ Icc (-c') c', T (τ, p) = p) ∧
      (∀ τ p, (T (τ, p)).2 = p.2) ∧
      (∀ τ p, ∃ a : ℝ, 1 ≤ a ∧ (T (τ, p)).1 - w = a • (p.1 - w)) ∧
      ∀ p, |p.2| ≤ c → s * r < ‖p.1 - w‖ → r < ‖(T (1, p)).1 - w‖ := by
  obtain ⟨G, hG1, hG0, hGR, hGr, hGa⟩ := exists_radial_shrink hs hs1 hr hrR
  have hGs1 : ∀ q, (G.symm q).1 = q.1 := fun q => by
    rw [← hG1 (G.symm q), G.apply_symm_apply]
  let μ : ContDiffBump (0 : ℝ) := ⟨c, c', hc, hc'⟩
  have hμ : ContDiff ℝ ∞ μ := μ.contDiff
  have hμ1 : ∀ z : ℝ, |z| ≤ c → μ z = 1 := fun z hz =>
    μ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hz)
  have hμ0 : ∀ z : ℝ, c' ≤ |z| → μ z = 0 := fun z hz =>
    μ.zero_of_le_dist (by simpa using hz)
  have hGc : ContDiff ℝ ∞ G := contDiff_of_contMDiff_prod G.contMDiff
  have hGsc : ContDiff ℝ ∞ G.symm := contDiff_of_contMDiff_prod G.symm.contMDiff
  have harg : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((q.1 * μ q.2.2, q.2.1 - w) : ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (contDiff_fst.mul (hμ.comp contDiff_snd.snd)).prodMk (contDiff_snd.fst.sub contDiff_const)
  have hpair : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), ((q.1, (G.symm q).2) : ℝ × _) = G.symm q ∧
      ((q.1, (G q).2) : ℝ × _) = G q := fun q =>
    ⟨Prod.ext (hGs1 q).symm rfl, Prod.ext (hG1 q).symm rfl⟩
  refine ⟨fun q => (w + (G.symm (q.1 * μ q.2.2, q.2.1 - w)).2, q.2.2),
    fun q => (w + (G (q.1 * μ q.2.2, q.2.1 - w)).2, q.2.2),
    (contDiff_const.add (hGsc.comp harg).snd).prodMk contDiff_snd.snd,
    (contDiff_const.add (hGc.comp harg).snd).prodMk contDiff_snd.snd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro τ ⟨x, z⟩
    simp only [add_sub_cancel_left]
    rw [(hpair (τ * μ z, x - w)).1, G.apply_symm_apply, add_sub_cancel]
  · rintro τ ⟨x, z⟩
    simp only [add_sub_cancel_left]
    rw [(hpair (τ * μ z, x - w)).2, G.symm_apply_apply, add_sub_cancel]
  · rintro ⟨x, z⟩
    have h : G.symm (0, x - w) = (0, x - w) := by rw [← hG0 (x - w), G.symm_apply_apply, hG0]
    simp only [zero_mul, h, add_sub_cancel]
  · rintro τ ⟨x, z⟩ hp
    have h : G.symm (τ * μ z, x - w) = (τ * μ z, x - w) := by
      by_cases hz : z ∈ Icc (-c') c'
      · have hx : x - w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun hx =>
          hp ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hx, hz⟩
        rw [← hGR (τ * μ z) (x - w) hx, G.symm_apply_apply, hGR _ _ hx]
      · have hz' : c' ≤ |z| := (not_le.1 fun h => hz (abs_le.1 h)).le
        rw [hμ0 z hz', mul_zero, ← hG0 (x - w), G.symm_apply_apply, hG0]
    simp only [h, add_sub_cancel]
  · exact fun _ _ => rfl
  · rintro τ ⟨x, z⟩
    obtain ⟨a, ha, ha1, h⟩ := hGa (τ * μ z) (G.symm (τ * μ z, x - w)).2
    rw [(hpair (τ * μ z, x - w)).1, G.apply_symm_apply] at h
    refine ⟨a⁻¹, (one_le_inv₀ ha).2 ha1, ?_⟩
    simp only [add_sub_cancel_left]
    change x - w = a • (G.symm (τ * μ z, x - w)).2 at h
    exact ((congrArg (a⁻¹ • ·) h).trans (by
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul])).symm
  · rintro ⟨x, z⟩ hz hx
    simp only [one_mul, hμ1 z hz, add_sub_cancel_left]
    by_contra hcon
    have h1 := hGr (G.symm (1, x - w)).2 (mem_closedBall_zero_iff.2 (not_lt.1 hcon))
    rw [(hpair (1, x - w)).1, G.apply_symm_apply] at h1
    have h2 : x - w = s • (G.symm (1, x - w)).2 := congrArg Prod.snd h1
    have h3 : ‖x - w‖ = s * ‖(G.symm (1, x - w)).2‖ := by
      conv_lhs => rw [h2]
      rw [norm_smul, Real.norm_of_nonneg hs.le]
    have h4 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hs.le
    exact absurd hx (not_lt.2 (h3.trans_le h4))

end FurtherTheory.TwoHandle
