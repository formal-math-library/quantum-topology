/-
The images of the shifted conormals of a knot.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereFraming

/-!
# The conormal of a knot, shifted along its tangent

The library describes a shifted conormal by its parametrisation as a solid torus.  As a subset of
`T^*S³` it is what its name says: the covectors that vanish on the knot, moved by a positive
multiple of the one-form dual to the unit tangent vector.

## Main results

* `SkeinCount.exists_isShiftedConormal_range_iff`: the images of the shifted conormals of a knot.
-/

open ConifoldTransition
open scoped Manifold RealInnerProductSpace

namespace SkeinCount

/-- **The images of the shifted conormals** of a knot `K` of the three-sphere are the subsets of
`T^*S³` obtained from its conormal, the covectors `p` over its points that vanish on its tangent
vectors, by adding `s` times the unit tangent vector for a constant `s > 0`. -/
theorem exists_isShiftedConormal_range_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : γ = fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)))
    (L : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :
    (∃ j, IsShiftedConormal γ j ∧ Set.range j = L) ↔ ∃ s : ℝ, 0 < s ∧
      L = {x | ∃ t p, ⟪γ t, p⟫ = 0 ∧ ⟪deriv γ t, p⟫ = 0 ∧
        x = (γ t, p + s • (‖deriv γ t‖⁻¹ • deriv γ t))} := by
  subst hγ
  set γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))
  have key {T N M : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T N M) (s : ℝ) :
      Set.range (displacedTorus γ T N M s) = {x | ∃ t p, ⟪γ t, p⟫ = 0 ∧ ⟪deriv γ t, p⟫ = 0 ∧
        x = (γ t, p + s • (‖deriv γ t‖⁻¹ • deriv γ t))} := by
    have hn (t : ℝ) := norm_ne_zero_iff.2 (hF.deriv_ne_zero t)
    have hT (t : ℝ) : ‖deriv γ t‖⁻¹ • deriv γ t = T t := by
      rw [inv_smul_eq_iff₀ (hn t)]
      exact hF.deriv_eq t
    have h1 (t : ℝ) : ⟪T t, T t⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖T t‖ = 1 from (hF.orthonormal t).1 1, one_pow]
    have h0 (t : ℝ) : ⟪γ t, T t⟫ = 0 := (hF.orthonormal t).2 (i := 0) (j := 1) (by decide)
    have hd (t : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : ⟪deriv γ t, p⟫ = 0 ↔ ⟪T t, p⟫ = 0 := by
      rw [← hT, real_inner_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero (hn t))]
    rw [hF.range_displacedTorus]
    ext ⟨q, w⟩
    simp only [displacedConormal, cotangentSphere, Set.mem_ofPred_eq, hd, hT]
    constructor
    · rintro ⟨⟨-, hw⟩, t, rfl, h⟩
      have h : ⟪T t, w⟫ = s := by
        rw [hF.inner_deriv] at h
        exact mul_right_cancel₀ (hn t) h
      exact ⟨t, w - s • T t, by rw [inner_sub_right, hw, real_inner_smul_right, h0]; simp,
        by rw [inner_sub_right, h, real_inner_smul_right, h1]; simp, by simp⟩
    · rintro ⟨t, p, hp, hp', h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨⟨(hF.orthonormal t).1 0, ?_⟩, t, rfl, ?_⟩
      · rw [inner_add_right, hp, real_inner_smul_right, h0]
        simp
      · rw [hF.inner_deriv, inner_add_right, hp', real_inner_smul_right, h1]
        ring
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨T, N, M, s, hs, hF, -, rfl⟩ := hj.exists_isKnotFrame
    exact ⟨s, hs, key hF s⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨T, N, M, hF⟩ := exists_isKnotFrame K
    have h (t) : LinearIndependent ℝ ![deriv γ t, N t] := by
      have h : ![T t, N t] = ![γ t, T t, N t, M t] ∘ ![1, 2] :=
        funext fun i => by fin_cases i <;> rfl
      have h := h ▸ (hF.orthonormal t).linearIndependent.comp ![1, 2] (by decide)
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [hF.deriv_eq, smul_smul] at hab
      simpa [hF.deriv_ne_zero t] using LinearIndependent.pair_iff.1 h _ b hab
    obtain ⟨T, N, M, hF, hd, -⟩ := exists_isKnotFrame_of_framing hF.contDiff_curve
      hF.contDiff_normal₁ hF.periodic_curve hF.periodic_normal₁ (fun t => (hF.orthonormal t).1 0)
      (fun t => (hF.orthonormal t).2 (i := 0) (j := 2) (by decide)) h hF.injective
    exact ⟨_, isShiftedConormal_displacedTorus hF hd hs, key hF s⟩

end SkeinCount
