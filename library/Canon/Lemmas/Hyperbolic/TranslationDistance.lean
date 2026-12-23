/-
The complex lengths of an end and the distances by which its holonomies move points.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.AffineMatrix

/-!
# Complex lengths and translation distances

An isometry of hyperbolic 3-space with complex length `u` along an axis moves the points of the axis
by `|re u|` and no point by less.

## Main results

* `Hyperbolic.UpperHalfSpace.abs_re_le_dist_axial`: the least distance of a loxodromic map.
* `Hyperbolic.DevelopingPair.IsComplexLength.exists_dist_eq_and_forall_le`: the same for the
  holonomies of an end.
-/

open Complex Matrix

namespace Hyperbolic

open UpperHalfSpace

/-- The map `axial u` moves every point of `H³` by at least the distance `|re u|`. -/
theorem UpperHalfSpace.abs_re_le_dist_axial (u : ℂ) (p : UpperHalfSpace) :
    |u.re| ≤ dist p (axial u p) := by
  have hp := p.t_pos
  have he := Real.exp_pos u.re
  have h1 : Real.cosh u.re ≤ Real.cosh (dist p (axial u p)) := by
    rw [cosh_dist, axial, mk_t, mk_z, Real.cosh_eq, Real.exp_neg]
    have h2 := Complex.normSq_nonneg (p.z - exp u * p.z)
    have h3 : (Real.exp u.re + (Real.exp u.re)⁻¹) / 2 =
        1 + (p.t - Real.exp u.re * p.t) ^ 2 / (2 * p.t * (Real.exp u.re * p.t)) := by
      field_simp
      ring
    rw [h3]
    gcongr
    linarith
  have h4 := Real.cosh_le_cosh.1 h1
  rwa [abs_of_nonneg dist_nonneg] at h4

/-- **The real part of the complex length is the translation distance.** If the end is not a
cusp, the holonomy of `m ^ a * l ^ b` moves every point of `H³` by at least the distance
`|re (L (a, b))|`, and some point, on the axis, by exactly this distance. -/
theorem DevelopingPair.IsComplexLength.exists_dist_eq_and_forall_le {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (hcusp : ¬ P.IsCuspEnd m l) (a b : ℤ) :
    (∃ p, dist p (P.hol (m ^ a * l ^ b) p) = |(L (a, b)).re|) ∧
      ∀ q, |(L (a, b)).re| ≤ dist q (P.hol (m ^ a * l ^ b) q) := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, _, _, _, _, _, _, hs⟩⟩ := h
  · exact absurd h hcusp
  refine ⟨⟨g • .mk 0 1 one_pos, ?_⟩, fun q => ?_⟩
  · have h1 : axial (L (a, b)) (.mk 0 1 one_pos) =
        .mk 0 (Real.exp (L (a, b)).re) (Real.exp_pos _) :=
      UpperHalfSpace.ext (mul_zero _) (mul_one _)
    rw [(hs a b).1, dist_smul, h1, dist_mk_mk_of_z_eq 0 one_pos, div_one, Real.log_exp]
  · obtain ⟨x, rfl⟩ : ∃ x, g • x = q := ⟨g⁻¹ • q, smul_inv_smul g q⟩
    rw [(hs a b).1 x, dist_smul]
    exact abs_re_le_dist_axial _ x

end Hyperbolic
