/-
The circle without a point, and collars of round spheres.
-/
import Canon.Lemmas.Manifold3.RoundSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The circle without a point, and collars of round spheres

* `Published2.SphereSystem.nonempty_homeomorph_circle`: the complement of a point of the circle is
  homeomorphic to the line.
* `Published2.SphereSystem.exists_collar_sphere`: a collar of a round sphere in Euclidean space.
-/

open Set Topology Real Metric

namespace Published2.SphereSystem

/-- The complement of the point one of the circle is homeomorphic to the line. -/
theorem nonempty_homeomorph_circle : Nonempty (({1}ᶜ : Set Circle) ≃ₜ ℝ) := by
  have h1 : IsOpenEmbedding fun t : ℝ => π + 2 * arctan t :=
    ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addLeft π)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  have h2 : ∀ t, 0 < π + 2 * arctan t ∧ π + 2 * arctan t < 2 * π := fun t =>
    ⟨by linarith [neg_pi_div_two_lt_arctan t], by linarith [arctan_lt_pi_div_two t]⟩
  -- a multiple of the period that is smaller than the period is zero
  have h0 : ∀ m : ℤ, |m * (2 * π)| < 2 * π → m = 0 := fun m hm => by
    rw [abs_mul, abs_of_pos two_pi_pos, mul_lt_iff_lt_one_left two_pi_pos] at hm
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
  have h3 : IsOpenEmbedding fun t : ℝ => Circle.exp (π + 2 * arctan t) := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalHomeomorph_circleExp.comp h1.isLocalHomeomorph) fun s t hst => h1.injective ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
    have h4 : m = 0 := h0 m (abs_lt.2 ⟨by linarith [h2 s, h2 t], by linarith [h2 s, h2 t]⟩)
    simpa [h4] using hm
  have h4 : range (fun t : ℝ => Circle.exp (π + 2 * arctan t)) = {1}ᶜ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩ ht
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ht.trans Circle.exp_zero.symm)
      have h5 : m = 0 := h0 m (abs_lt.2 ⟨by linarith [h2 t], by linarith [h2 t]⟩)
      simp only [h5, Int.cast_zero, zero_mul, add_zero] at hm
      exact (h2 t).1.ne' hm
    · intro hz
      -- an angle of `z` between zero and the period
      obtain ⟨a, ha, ha', rfl⟩ : ∃ a, 0 < a ∧ a < 2 * π ∧ Circle.exp a = z := by
        have h5 := Complex.neg_pi_lt_arg (z : ℂ)
        have h6 := Complex.arg_le_pi (z : ℂ)
        have h7 := Circle.exp_arg z
        rcases lt_trichotomy (Complex.arg z) 0 with h | h | h
        · exact ⟨Complex.arg z + 2 * π, by linarith, by linarith, by rw [Circle.periodic_exp, h7]⟩
        · exact (hz (by rw [← h7, h, Circle.exp_zero]; rfl)).elim
        · exact ⟨Complex.arg z, h, by linarith [pi_pos], h7⟩
      refine ⟨tan ((a - π) / 2), congrArg Circle.exp ?_⟩
      rw [arctan_tan (by linarith) (by linarith)]
      ring
  exact ⟨(Homeomorph.setCongr h4).symm.trans h3.isEmbedding.toHomeomorph.symm⟩

/-- A round sphere in Euclidean space is the middle level of an open embedding of the product of the
unit sphere and the line. -/
theorem exists_collar_sphere (a : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding c ∧ range (fun x => c (x, 0)) = sphere a r := by
  obtain ⟨c, hc, hc0, -⟩ :=
    Manifold3.RoundSphere.exists_isOpenEmbedding_radial (EuclideanSpace ℝ (Fin 3))
  refine ⟨fun p => a + r • c p, ((Homeomorph.smulOfNeZero r hr.ne').trans
    (Homeomorph.addLeft a)).isOpenEmbedding.comp hc, ?_⟩
  ext y
  simp only [hc0, Real.exp_zero, one_smul, mem_sphere_iff_norm]
  constructor
  · rintro ⟨x, rfl⟩
    simp [norm_smul, abs_of_pos hr]
  · intro hy
    exact ⟨⟨r⁻¹ • (y - a), by simp [norm_smul, hy, abs_of_pos hr, hr.ne']⟩,
      by simp [smul_smul, hr.ne']⟩

end Published2.SphereSystem
