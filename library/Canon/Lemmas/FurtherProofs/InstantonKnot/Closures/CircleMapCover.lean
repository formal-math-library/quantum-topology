/-
The double cover of a map to the circle counts the points of a transverse curve in a fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Covers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface.CircleParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Double covers of maps to the circle

The double cover of a map `θ` to the circle, with the angle `2 π g`, has the twisted function
`2 |sin (π g)| = |θ - 1|`.  Its zeros are the fibre over `1`, and they are regular along transverse
curves.  So the value of the cover on such a curve is the parity of the number of its points in the
fibre.

## Main results

* `InstantonKnot.exists_pathTransport_of_isCircleMap`: the double cover of a map to the circle.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open CircleLattice (turn)
open FurtherProofs.PropertyP (IsCircleMap)

namespace FurtherProofs.InstantonKnot

/-- The distance of a turn from `1`, with a sign that changes at the whole numbers, is a sine. -/
theorem neg_one_zpow_floor_mul_norm_turn_sub_one (t : ℝ) :
    (((-1 : ℤˣ) ^ ⌊t⌋ : ℤˣ) : ℤ) * ‖turn t - 1‖ = 2 * Real.sin (Real.pi * t) := by
  have h1 : ‖turn t - 1‖ = |2 * Real.sin (Real.pi * t)| := by
    rw [turn, show (2 * Real.pi * t * .I : ℂ) = .I * ((2 * Real.pi * t : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    congr 3
    ring
  have h2 : Real.sin (Real.pi * t) = (-1) ^ ⌊t⌋ * Real.sin (Real.pi * Int.fract t) := by
    rw [← Real.sin_add_int_mul_pi]
    congr 1
    linear_combination Real.pi * (Int.fract_add_floor t).symm
  have h3 : 0 ≤ Real.sin (Real.pi * Int.fract t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (Int.fract_nonneg t))
      (mul_le_of_le_one_right Real.pi_pos.le (Int.fract_lt_one t).le)
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg h3]
  rcases Int.even_or_odd ⌊t⌋ with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow]

/-- **The double cover of a map to the circle.**  Its value on a transverse curve is the parity of
the number of points in the fibre over `1`. -/
theorem exists_pathTransport_of_isCircleMap {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {θ : Y → ℂ} (hθ : IsCircleMap θ) :
    ∃ ρ : PathTransport Y ℤˣ,
      (∀ w, IsTransverseCurve (𝓡 3) θ w → HasSign ρ w ((-1) ^ (w ∩ {y | θ y = 1}).ncard)) ∧
        ∀ (x y : Y) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
          (∀ t : unitInterval, θ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
            ρ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋) := by
  obtain ⟨ρ, hρ⟩ := exists_pathTransport_floor hθ.contMDiff.continuous hθ.norm_eq_one
  refine ⟨ρ, fun w hw => ?_, fun x y p φ hφ h =>
    hρ x y p (fun t => φ t) (hφ.comp continuous_subtype_val) h⟩
  -- near each point, an angle `g` and the potential `(-1) ^ ⌊g⌋`
  have key : ∀ x, ∃ (V : Set Y) (g : Y → ℝ), IsOpen V ∧ x ∈ V ∧
      (∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
      ρ.IsPotentialOn V (fun y => (-1) ^ ⌊g y⌋) ∧
      (∀ y, ((((-1 : ℤˣ) ^ ⌊g y⌋ : ℤˣ) : ℤ) : ℝ) * ‖θ y - 1‖ = 2 * Real.sin (Real.pi * g y)) ∧
      ∀ y ∈ V, ∀ v, Manifold.angularForm (𝓡 3) θ y ![v] = mvfderiv (𝓡 3) g y v := fun x => by
    obtain ⟨g, V, hV, hxV, hg, hθg, hd⟩ := CircleLattice.exists_angle hθ.contMDiff hθ.norm_eq_one x
    refine ⟨V, g, hV, hxV, hg, fun a b p hp => ?_, fun y => ?_, hd⟩
    · rw [hρ a b p (fun t => g (p t)) (continuous_iff_continuousAt.2 fun t =>
        (hg _ (hp t)).continuousAt.comp p.continuous.continuousAt) fun t => hθg _, zpow_sub,
        mul_comm]
      simp
    · rw [hθg y]
      exact neg_one_zpow_floor_mul_norm_turn_sub_one _
  have hf : IsTwisted ρ fun y => ‖θ y - 1‖ := IsTwisted.of_forall_exists fun x => by
    obtain ⟨V, g, hV, hxV, hg, hu, hs, -⟩ := key x
    refine ⟨V, _, hV, hxV, hu, ?_⟩
    simp only [hs]
    exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      ).comp_contMDiffAt (hg x hxV)
  obtain ⟨n, c, hc, hdisj, rfl, hv⟩ := hw
  have hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => c k (Circle.exp t) := fun k =>
    (c k).contMDiff.comp contMDiff_circleExp
  have h := hf.hasSign (k := fun k => ⟨c k, (c k).contMDiff.continuous⟩) hc hdisj hs fun k t => by
    obtain ⟨V, g, hV, hxV, hg, hu, hgs, hd⟩ := key (c k (Circle.exp t))
    refine IsRegularAlong.of_exists (hs k).continuous.continuousAt hV hu hxV fun h0 h1 => ?_
    have h2 : HasFDerivAt (fun s : ℝ => g (c k (Circle.exp s))) (show ℝ →L[ℝ] ℝ from
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (c k (Circle.exp t))).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t)) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (((hg _ hxV).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        ((hs k).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h3 := hgs (c k (Circle.exp t))
    rw [show ‖θ (c k (Circle.exp t)) - 1‖ = 0 from h0, mul_zero] at h3
    have h4 := Real.sin_sq_add_cos_sq (Real.pi * g (c k (Circle.exp t)))
    simp only [hgs] at h1
    have h5 := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
      (((h2.const_mul Real.pi).sin.const_mul 2).fderiv.symm.trans h1)
    refine (hv k t).2 (sub_eq_zero.1 (norm_eq_zero.1 h0)) ?_
    have h6 := hd _ hxV (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ))
    rw [Matrix.vec_single_eq_const] at h6
    have h7 : Real.cos (Real.pi * g (c k (Circle.exp t))) ≠ 0 := fun h => by
      rw [h, (mul_eq_zero.1 h3.symm).resolve_left two_ne_zero] at h4
      norm_num at h4
    exact h6.trans ((mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left
      two_ne_zero)).resolve_left h7)).resolve_left Real.pi_ne_zero)
  simp only [norm_eq_zero, sub_eq_zero] at h
  exact h

end FurtherProofs.InstantonKnot
