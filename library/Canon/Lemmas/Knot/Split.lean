/-
Lemmas on split links in Euclidean three-space.
-/
import Canon.Knot.SplitLink
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Lemmas on split links

A split link (`Knot.Link.IsSplitLink`) has at least two components; a plane of `ℝ³` can be carried
to the coordinate plane `x₀ = 0` by an isometry; and a loop that winds once around a set cannot be
moved by a homeomorphism into a convex region that misses the image of this set.
-/

open scoped Manifold Real

namespace Knot

namespace Link

variable {n : ℕ}

/-- A split link has at least two components. -/
theorem IsSplitLink.two_le {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsSplitLink) : 2 ≤ n := by
  obtain ⟨L', p, r, S, -, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩ := hL
  by_contra hn
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
  exact hj (Subsingleton.elim i j ▸ hi)

/-- A link with at most one component (the empty link, a knot) is not split. -/
theorem not_isSplitLink_of_le_one
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≤ 1) :
    ¬ L.IsSplitLink := fun hL => by
  have := hL.two_le
  omega

/-- For every plane `{x | ⟪v, x⟫ = c}` of `ℝ³`, `v ≠ 0`, there is an isometry of `ℝ³` which carries
it to the coordinate plane `x₀ = 0`; more precisely the first coordinate of the image of `x` is
`(⟪v, x⟫ - c) / ‖v‖`. -/
theorem exists_homeomorph_apply_zero_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (c : ℝ) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ x, ρ x 0 = (inner ℝ v x - c) / ‖v‖ := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set u : EuclideanSpace ℝ (Fin 3) := (‖v‖⁻¹ : ℝ) • v with hu
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ) with he
  have hnorm : ‖e‖ = ‖u‖ := by
    rw [he, hu, EuclideanSpace.single, PiLp.norm_single, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv',
      norm_one]
  set R := (Submodule.span ℝ {e - u})ᗮ.reflection with hR
  have hRe : R e = u := Submodule.reflection_sub hnorm
  refine ⟨R.toHomeomorph.trans (Homeomorph.addRight (-(c / ‖v‖) • e)), fun x => ?_⟩
  have h1 : R x 0 = inner ℝ e (R x) := by
    rw [he, EuclideanSpace.inner_single_left]
    simp
  have h2 : inner ℝ e (R x) = inner ℝ (R e) x := by
    rw [← Submodule.reflection_reflection (K := (Submodule.span ℝ {e - u})ᗮ) x,
      ← hR, LinearIsometryEquiv.inner_map_map, Submodule.reflection_reflection]
  have h3 : inner ℝ u x = inner ℝ v x / ‖v‖ := by
    rw [hu, real_inner_smul_left]
    field_simp
  have h4 : (R.toHomeomorph.trans (Homeomorph.addRight (-(c / ‖v‖) • e))) x 0 =
      R x 0 - c / ‖v‖ := by
    simp [he]
    ring
  rw [h4, h1, h2, hRe, h3]
  field_simp

/-- A loop that winds once around a set cannot be moved off that set into a convex region by a
homeomorphism.  Let `γ` be a closed curve of period `2π` in a real topological vector space, `B` a
set and `f` a continuous complex function that vanishes only on `B` and restricts on the curve to
`t ↦ r * exp (i t)`.  Then no homeomorphism `h` of the space carries the curve into a convex set
`U` whose points all lie off `h '' B`. -/
theorem not_exists_homeomorph_convex_of_winding {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {γ : ℝ → E}
    (hγ : Continuous γ) (hper : Function.Periodic γ (2 * π)) {B : Set E} {f : E → ℂ}
    (hf : Continuous f) (hfB : ∀ x, f x = 0 → x ∈ B) {r : ℂ}
    (hwind : ∀ t : ℝ, f (γ t) = r * Complex.exp (t * Complex.I)) (h : E ≃ₜ E) {U : Set E}
    (hU : Convex ℝ U) (hγU : ∀ t, h (γ t) ∈ U) (hBU : ∀ x ∈ B, h x ∉ U) : False := by
  refine Complex.not_exists_circle_contraction_of_continuousOn r
    (fun p : ℝ × ℝ => f (h.symm ((1 - p.1) • h (γ (2 * π * p.2)) + p.1 • h (γ 0)))) ?_ ?_ ?_ ?_ ?_
  · exact Continuous.continuousOn (by fun_prop)
  · intro s hs t h0
    have hmem : (1 - s) • h (γ (2 * π * t)) + s • h (γ 0) ∈ U :=
      hU (hγU _) (hγU _) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have := hBU _ (hfB _ h0)
    rw [Homeomorph.apply_symm_apply] at this
    exact this hmem
  · intro s _ t
    have : γ (2 * π * (t + 1)) = γ (2 * π * t) := by
      rw [mul_add, mul_one]
      exact hper _
    simp only [this]
  · intro t
    simp only [sub_zero, one_smul, zero_smul, add_zero, Homeomorph.symm_apply_apply]
    rw [hwind]
    congr 2
    push_cast
    ring
  · intro t
    simp only [sub_self, zero_smul, one_smul, zero_add]

end Link

end Knot
