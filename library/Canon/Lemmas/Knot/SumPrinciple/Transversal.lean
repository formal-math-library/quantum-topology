/-
Transversality to a surface does not depend on the flattening map.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transversality in two flattenings of a surface

Let `S` be a set of `ℝ³` and let `τ` and `G` be two maps that flatten `S` to the plane `x = 0`
near a point: `τ x ∈ S ↔ x 0 = 0` and `G y ∈ S ↔ y 0 = 0`, where `τ` is a local diffeomorphism.
If two curves `c` and `γ` have the same image curve, `G (γ s) = τ (c s)`, and `c` crosses the
plane `x = 0` with nonzero velocity in the first coordinate, then so does `γ`
(`Knot.deriv_apply_zero_ne_zero_of_flattening`).

This is how transversality of a knot to a sphere, given in one chart of the sphere, is read in
another presentation of the sphere.
-/

open scoped ContDiff Topology

namespace Knot

/-- Two flattenings `τ`, `G` of a set `S` to the plane `x = 0`, the first a local diffeomorphism
at `c t₀`, and two curves `c`, `γ` with `G (γ s) = τ (c s)` near `t₀`.  If `c` passes through the
plane at `t₀` with nonzero derivative of its first coordinate, so does `γ`. -/
theorem deriv_apply_zero_ne_zero_of_flattening
    {G τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {γ c : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ (c t₀)) (hτd : (fderiv ℝ τ (c t₀)).det ≠ 0)
    (hG : DifferentiableAt ℝ G (γ t₀))
    (hGS : ∀ᶠ y in 𝓝 (γ t₀), G y ∈ S ↔ y 0 = 0) (hτS : ∀ᶠ x in 𝓝 (c t₀), τ x ∈ S ↔ x 0 = 0)
    (hγ : DifferentiableAt ℝ γ t₀) (hc : DifferentiableAt ℝ c t₀)
    (hγc : ∀ᶠ s in 𝓝 t₀, G (γ s) = τ (c s)) (hc₀ : (c t₀) 0 = 0)
    (hcd : deriv (fun s => (c s) 0) t₀ ≠ 0) : deriv (fun s => (γ s) 0) t₀ ≠ 0 := by
  have hGy : G (γ t₀) = τ (c t₀) := hγc.self_of_nhds
  -- the local inverse of `τ`
  set f' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (fderiv ℝ τ (c t₀)).toContinuousLinearEquivOfDetNeZero hτd with hf'def
  have hf' : HasFDerivAt τ (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (c t₀) := by
    rw [hf'def, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hτ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := hτ.localInverse hf' hn with hσdef
  have hσ : ContDiffAt ℝ ∞ σ (τ (c t₀)) := hτ.to_localInverse hf' hn
  have hleft : ∀ᶠ x in 𝓝 (c t₀), σ (τ x) = x :=
    (hτ.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  have hright : ∀ᶠ q in 𝓝 (τ (c t₀)), τ (σ q) = q :=
    (hτ.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hσp : σ (τ (c t₀)) = c t₀ := hleft.self_of_nhds
  have hσG : DifferentiableAt ℝ σ (G (γ t₀)) := by
    rw [hGy]
    exact hσ.differentiableAt (by simp)
  -- the first coordinate of the point in the chart `τ`
  set h : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => (σ (G y)) 0 with hh
  have hproj : ∀ v : EuclideanSpace ℝ (Fin 3),
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v 0 := fun _ => rfl
  have hhd : DifferentiableAt ℝ h (γ t₀) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp
      (γ t₀) (hσG.comp (γ t₀) hG)
  have hσGc : Filter.Tendsto (fun y => σ (G y)) (𝓝 (γ t₀)) (𝓝 (c t₀)) := by
    have h1 : ContinuousAt (fun y => σ (G y)) (γ t₀) := (hσG.comp (γ t₀) hG).continuousAt
    have h2 : σ (G (γ t₀)) = c t₀ := by rw [hGy, hσp]
    rw [← h2]
    exact h1
  have hGc : Filter.Tendsto G (𝓝 (γ t₀)) (𝓝 (τ (c t₀))) := by
    rw [← hGy]
    exact hG.continuousAt
  -- along the curve the chart coordinate is the first coordinate of `c`
  have hev : (fun s => h (γ s)) =ᶠ[𝓝 t₀] fun s => (c s) 0 := by
    filter_upwards [hγc, hc.continuousAt.eventually hleft] with s hs1 hs2
    show (σ (G (γ s))) 0 = (c s) 0
    rw [hs1, hs2]
  have hcomp : HasDerivAt (fun s => h (γ s)) (fderiv ℝ h (γ t₀) (deriv γ t₀)) t₀ :=
    hhd.hasFDerivAt.comp_hasDerivAt t₀ hγ.hasDerivAt
  have hval : fderiv ℝ h (γ t₀) (deriv γ t₀) = deriv (fun s => (c s) 0) t₀ := by
    rw [← hev.deriv_eq]
    exact hcomp.deriv.symm
  -- the chart coordinate vanishes on the plane near `γ t₀`
  have hzero : ∀ᶠ y in 𝓝 (γ t₀), y 0 = 0 → h y = 0 := by
    filter_upwards [hGS, hGc.eventually hright, hσGc.eventually hτS] with y hy1 hy2 hy3 hy0
    have h1 : τ (σ (G y)) ∈ S := by
      rw [hy2]
      exact hy1.2 hy0
    exact hy3.1 h1
  have hγ₀ : (γ t₀) 0 = 0 := by
    have h1 : G (γ t₀) ∈ S := by
      rw [hGy]
      exact hτS.self_of_nhds.2 hc₀
    exact hGS.self_of_nhds.1 h1
  have hker : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 → fderiv ℝ h (γ t₀) u = 0 := by
    intro u hu
    have hline : HasDerivAt (fun r : ℝ => γ t₀ + r • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (γ t₀)
    have h1 : HasDerivAt (fun r : ℝ => h (γ t₀ + r • u)) (fderiv ℝ h (γ t₀) u) 0 := by
      have hd : HasFDerivAt h (fderiv ℝ h (γ t₀)) (γ t₀ + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero]
        exact hhd.hasFDerivAt
      exact hd.comp_hasDerivAt 0 hline
    have hcont : Filter.Tendsto (fun r : ℝ => γ t₀ + r • u) (𝓝 0) (𝓝 (γ t₀)) := by
      have h2 : Continuous fun r : ℝ => γ t₀ + r • u := by fun_prop
      have h3 := h2.tendsto 0
      simpa using h3
    have hev0 : (fun r : ℝ => h (γ t₀ + r • u)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hcont.eventually hzero] with r hr
      refine hr ?_
      show (γ t₀ + r • u) 0 = 0
      simp [hγ₀, hu]
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
  -- split the velocity of `γ` into its first coordinate and a vector of the plane
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he₀
  set v : EuclideanSpace ℝ (Fin 3) := deriv γ t₀ with hv
  have hsplit : fderiv ℝ h (γ t₀) v = v 0 * fderiv ℝ h (γ t₀) e₀ := by
    have h1 : v = v 0 • e₀ + (v - v 0 • e₀) := by abel
    have h2 : (v - v 0 • e₀) 0 = 0 := by
      simp [he₀]
    calc fderiv ℝ h (γ t₀) v = fderiv ℝ h (γ t₀) (v 0 • e₀ + (v - v 0 • e₀)) := by rw [← h1]
      _ = v 0 * fderiv ℝ h (γ t₀) e₀ := by
        rw [map_add, map_smul, hker _ h2, add_zero, smul_eq_mul]
  have hv0 : v 0 ≠ 0 := by
    intro h0
    rw [hval] at hsplit
    rw [h0, zero_mul] at hsplit
    exact hcd hsplit
  have hcoord : HasDerivAt (fun s => (γ s) 0) (v 0) t₀ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t₀ hγ.hasDerivAt
  rw [hcoord.deriv]
  exact hv0

end Knot
