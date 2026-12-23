/-
The Gauss linking integral of the stereographic images of the great circle of the 3-sphere and of
its twisted parallels.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Analysis.GaussLinking.ParallelValue

/-!
# Stereographic projection of the great circle and of its twisted parallels

* `Knot.Link.exists_toSphere_eq`: a link of the 3-sphere that misses the pole is the image of a
  link of `ℝ³`, its stereographic projection.
* `Knot.linkingIntegral_stereoProj_greatCircle_parallel`: the stereographic images of the great
  circle `s ↦ (e^{is}, 0)` and of the curve `t ↦ (e^{it}, e^{ikt}) / √2` of the 3-sphere have Gauss
  linking integral `4πk`.
* `Knot.Link.exists_toSphere_eq_of_greatCircle_parallel`: the same for a link of the 3-sphere with
  these two components.
* `Knot.SphereTube.tubeFun_one`: the parallel of the `k` times twisted tube of the great circle is
  the curve `t ↦ (e^{it}, e^{ikt}) / √2`.

Nothing here depends on the definition of the linking number, nor on framed links.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric

noncomputable section

namespace Knot

/-- The coordinates of the stereographic image of the point `(cos s, sin s, 0, 0)` of the great
circle. -/
theorem coords3_stereoProj_greatCircle (s : ℝ) :
    coords3 (stereoProj !₂[Real.cos s, Real.sin s, 0, 0]) = GaussLinking.planeCircle s := by
  simp [stereoProj, coords3_apply, GaussLinking.planeCircle]

/-- The coordinates of the stereographic image of the point
`(cos t, sin t, cos (k t), sin (k t)) / √2` of the `k` times twisted parallel of the great
circle. -/
theorem coords3_stereoProj_parallel (k : ℤ) (t : ℝ) :
    coords3 (stereoProj ((√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]))
      = GaussLinking.parallelCurve k t := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hd : √2 - Real.sin (k * t) ≠ 0 := (GaussLinking.sqrt_two_sub_sin_pos _).ne'
  have hd' : 1 - (√2)⁻¹ * Real.sin (k * t) ≠ 0 := by
    intro h
    apply hd
    field_simp at h
    linarith
  simp only [stereoProj, coords3_apply, GaussLinking.parallelCurve, PiLp.smul_apply, smul_eq_mul,
    Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> field_simp

/-- The stereographic images of the great circle `s ↦ (cos s, sin s, 0, 0)` and of its `k` times
twisted parallel `t ↦ (cos t, sin t, cos (k t), sin (k t)) / √2` have Gauss linking integral
`4πk`. -/
theorem linkingIntegral_stereoProj_greatCircle_parallel (k : ℤ) :
    linkingIntegral (fun s => stereoProj !₂[Real.cos s, Real.sin s, 0, 0])
        (fun t => stereoProj
          ((√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)])) =
      4 * Real.pi * k := by
  have hH : linkingIntegral (hopfCurve 0) (hopfCurve 1) = -(4 * Real.pi) :=
    linkingIntegral_hopfCurve (by decide)
  rw [show 4 * Real.pi * (k : ℝ) = -k * linkingIntegral (hopfCurve 0) (hopfCurve 1) by
    rw [hH]; ring]
  have h₀ : (fun s => coords3 (hopfCurve 0 s)) = GaussLinking.planeCircle := by
    funext s
    simp [coords3_apply, hopfCurve, GaussLinking.planeCircle]
  have h₁ : (fun t => coords3 (hopfCurve 1 t)) = fun t => (1 + Real.cos t, 0, Real.sin t) := by
    funext t
    simp [coords3_apply, hopfCurve]
  unfold linkingIntegral
  simp only [coords3_stereoProj_greatCircle, coords3_stereoProj_parallel]
  rw [h₀, h₁]
  exact GaussLinking.gaussLinking_planeCircle_parallelCurve k

namespace Link

variable {n : ℕ}

/-- A link of the 3-sphere that misses the pole is the image in the sphere of a link of `ℝ³`: the
link whose components are the stereographic projections of its components. -/
theorem exists_toSphere_eq (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : ∀ i t, L i t ≠ spherePole) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, k.toSphere = L ∧
      ∀ i t, k i t = stereoProj (L i t : EuclideanSpace ℝ (Fin 4)) := by
  have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
      stereoInv (stereoProj x) = x := fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
  have hσinj : Set.InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
      {spherePole}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy]
    exact congrArg stereoInv hxy
  have hσd := injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv
    contMDiffOn_stereoProj_coe hισ
  obtain ⟨K, -, hK⟩ := exists_isSmoothFamily_comp (n := 3) contMDiffOn_stereoProj_coe hσinj hσd
    (isSmoothFamily_const L) (fun _ => h)
  refine ⟨K 0, Link.ext fun i t => ?_, fun i t => hK 0 i t⟩
  rw [toSphere_apply, hK, hισ _ (h i t)]

/-- A link of the 3-sphere whose components are the great circle `t ↦ (cos t, sin t, 0, 0)` and
its `k` times twisted parallel `t ↦ (cos t, sin t, cos (k t), sin (k t)) / √2` is the image of a
link of `ℝ³` whose two components have Gauss linking integral `4πk`. -/
theorem exists_toSphere_eq_of_greatCircle_parallel (k : ℤ)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L 1 t : EuclideanSpace ℝ (Fin 4)) =
      (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]) :
    ∃ k₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, k₀.toSphere = L ∧
      linkingIntegral (k₀ 0) (k₀ 1) = 4 * Real.pi * k := by
  have hmiss : ∀ i t, L i t ≠ spherePole := by
    intro i t hp
    have h3 : (L i t : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
      rw [hp]
      simp [spherePole]
    fin_cases i
    · have h3' : (L 0 t : EuclideanSpace ℝ (Fin 4)) 3 = 1 := h3
      rw [h0] at h3'
      simp at h3'
    · have h3' : (L 1 t : EuclideanSpace ℝ (Fin 4)) 3 = 1 := h3
      rw [h1] at h3'
      have hd := GaussLinking.sqrt_two_sub_sin_pos (k * t)
      have h2 : (0 : ℝ) < √2 := by positivity
      simp only [PiLp.smul_apply, smul_eq_mul] at h3'
      have h3'' : (√2)⁻¹ * Real.sin (k * t) = 1 := by simpa using h3'
      field_simp at h3''
      linarith
  obtain ⟨k₀, hk₀, hproj⟩ := L.exists_toSphere_eq hmiss
  refine ⟨k₀, hk₀, ?_⟩
  have e0 : k₀ 0 = fun s => stereoProj !₂[Real.cos s, Real.sin s, 0, 0] := by
    funext s
    rw [hproj, h0]
  have e1 : k₀ 1 = fun t => stereoProj
      ((√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]) := by
    funext t
    rw [hproj, h1]
  rw [e0, e1]
  exact linkingIntegral_stereoProj_greatCircle_parallel k

end Link

namespace SphereTube

/-- The point at the parameter `t` of the parallel of the `k` times twisted tube of the great
circle. -/
theorem tubeFun_one (k : ℤ) (t : ℝ) :
    tubeFun k (t, 1) =
      (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)] := by
  have hrho : rho (t, 1) = √2 := by
    unfold rho
    norm_num
  have htw : twist k (t, 1) = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) := by
    unfold twist
    push_cast
    simp
  unfold tubeFun
  rw [hrho, htw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end SphereTube

end Knot
