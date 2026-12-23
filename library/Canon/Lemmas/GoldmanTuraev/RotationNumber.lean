/-
Rotation numbers from angles.
-/
import Canon.GoldmanTuraev.Operations
import Canon.Lemmas.GoldmanTuraev.Geometry.ZeroCount

/-!
# Rotation numbers from angles

Two continuous angles of one nonvanishing vector field change alike over an interval, so the
rotation number may be read from any of them.  A velocity has rotation number `0` over a period
exactly when it has a periodic angle.

## Main results

* `GoldmanTuraev.rotationNumber_eq`
* `GoldmanTuraev.hasRotationNumberZero_of_angle`, `GoldmanTuraev.exists_periodic_angle_of_zero`
-/

open scoped Manifold ContDiff
open Real Set

noncomputable section

namespace GoldmanTuraev

variable {v : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {a b : ℝ}

/-- A unit vector has norm `1`. -/
theorem norm_cos_sin (x : ℝ) : ‖(!₂[cos x, sin x] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- A positive multiple of a unit vector is its norm times the vector. -/
theorem eq_norm_smul_of_pos {x : EuclideanSpace ℝ (Fin 2)} {r t : ℝ} (hr : 0 < r)
    (e : x = r • !₂[cos t, sin t]) : x = ‖x‖ • !₂[cos t, sin t] ∧ x ≠ 0 := by
  have hn : ‖x‖ = r := by rw [e, norm_smul, norm_cos_sin, mul_one, Real.norm_of_nonneg hr.le]
  exact ⟨by rw [hn]; exact e, norm_pos_iff.1 (by rw [hn]; exact hr)⟩

/-- **The rotation number from any continuous angle.** -/
theorem rotationNumber_eq (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, v t ≠ 0)
    (hφ : IsAngleOn φ v (Icc a b)) : rotationNumber v a b = (φ b - φ a) / (2 * π) := by
  have h : ∃ ψ : ℝ → ℝ, ContinuousOn ψ (uIcc a b) ∧ ∀ u ∈ uIcc a b, ∃ r : ℝ, 0 < r ∧
      v u = r • (!₂[cos (ψ u), sin (ψ u)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [uIcc_of_le hab]
    exact ⟨φ, hφ.1, fun u hu => ⟨_, norm_pos_iff.2 (hne u hu), hφ.2 u hu⟩⟩
  have hψ : IsAngleOn h.choose v (Icc a b) := by
    have hs := h.choose_spec
    refine ⟨?_, fun u hu => ?_⟩
    · rw [← uIcc_of_le hab]
      exact hs.1
    · obtain ⟨r, hr, e⟩ := hs.2 u (by rwa [uIcc_of_le hab])
      exact (eq_norm_smul_of_pos hr e).1
  rw [rotationNumber, dif_pos h, IsAngleOn.sub_eq_sub hab hne hψ hφ]

variable {n : ℕ} {P : PlanarSurface n}

/-- A periodic angle makes the rotation number `0`. -/
theorem hasRotationNumberZero_of_angle {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    (hc : Continuous φ) (hper : ∀ u, φ (u + 2 * π) = φ u)
    (h : ∀ u, ∃ r : ℝ, 0 < r ∧ Goldman.circleVelocity α (Circle.exp u) =
      r • (!₂[cos (φ u), sin (φ u)] : EuclideanSpace ℝ (Fin 2))) :
    HasRotationNumberZero α := by
  have key : ∀ u, Goldman.circleVelocity α (Circle.exp u) =
      ‖Goldman.circleVelocity α (Circle.exp u)‖ • !₂[cos (φ u), sin (φ u)] ∧
      Goldman.circleVelocity α (Circle.exp u) ≠ 0 := fun u => by
    obtain ⟨r, hr, e⟩ := h u
    exact eq_norm_smul_of_pos hr e
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    exact (key u).2
  · rw [rotationNumber_eq two_pi_pos.le (fun t _ => (key t).2)
      ⟨hc.continuousOn, fun t _ => (key t).1⟩, ← zero_add (2 * π), hper, sub_self, zero_div]

/-- An immersed curve of rotation number `0` with an angle over one period has a periodic one. -/
theorem exists_periodic_angle_of_zero {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    (h : HasRotationNumberZero α)
    (hφ : IsAngleOn φ (fun u => Goldman.circleVelocity α (Circle.exp u)) (Icc 0 (2 * π))) :
    ∃ ψ : ℝ → ℝ, IsAngleOn ψ (fun u => Goldman.circleVelocity α (Circle.exp u)) univ ∧
      Function.Periodic ψ (2 * π) := by
  have he := h.2
  rw [rotationNumber_eq two_pi_pos.le (fun t _ => h.1 _) hφ, div_eq_zero_iff, sub_eq_zero] at he
  have hends : φ 0 = φ (2 * π) := (he.resolve_right two_pi_pos.ne').symm
  have hper : Function.Periodic (fun u => Goldman.circleVelocity α (Circle.exp u)) (2 * π) :=
    fun u => by simp only [Circle.exp_add_two_pi]
  refine ⟨fun u => φ (toIcoMod two_pi_pos 0 u), ⟨Continuous.continuousOn ?_, fun u _ => ?_⟩,
    fun u => congrArg φ (toIcoMod_periodic two_pi_pos 0 u)⟩
  · have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
    have hc := AddCircle.liftIco_continuous (f := φ) (p := 2 * π) (a := 0)
      (by rw [zero_add]; exact hends) (by rw [zero_add]; exact hφ.1)
    refine (hc.comp (AddCircle.continuous_mk' (2 * π))).congr fun u => ?_
    rw [Function.comp_apply]
    have e : ((toIcoMod two_pi_pos 0 u : ℝ) : AddCircle (2 * π)) = (u : AddCircle (2 * π)) := by
      rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
        sub_zero]
    show AddCircle.liftIco (2 * π) 0 φ (u : AddCircle (2 * π)) = _
    rw [← e, AddCircle.liftIco_coe_apply (toIcoMod_mem_Ico two_pi_pos 0 u)]
  · have hm := toIcoMod_mem_Ico two_pi_pos 0 u
    rw [zero_add] at hm
    have e := hφ.2 _ (Ico_subset_Icc_self hm)
    have hp : Goldman.circleVelocity α (Circle.exp (toIcoMod two_pi_pos 0 u)) =
        Goldman.circleVelocity α (Circle.exp u) := hper.sub_zsmul_eq _
    simp only [hp] at e
    exact e

end GoldmanTuraev

end
