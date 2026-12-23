/-
Fermi coordinates about the vertical axis are a homeomorphism onto hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.ConeModel
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Fermi coordinates as a homeomorphism

Fermi coordinates `ConeModel.fermi (w, ζ)` about the vertical axis of the upper half-space send
the pair `(w, ζ)` to the point at height `ζ` along the axis, at distance `|w|` from it, in the
direction of `w`.

* `Hyperbolic.Tube.continuous_fermi`: Fermi coordinates are continuous, also at the axis.
* `Hyperbolic.Tube.fermiHomeomorph`: they are a homeomorphism of `ℂ × ℝ` onto hyperbolic space
  (a continuous proper bijection: a point at distance at most `n` from the base point of the axis
  has `|w| ≤ n` and `|ζ| ≤ n`).
* `Hyperbolic.Tube.exists_isometry_fermi`: the screw motion `(w, ζ) ↦ (w e^{iφ}, ζ + s)` is an
  isometry of hyperbolic space, the Poincaré extension of `z ↦ e^{s + iφ} z`.
-/

open Metric Set Topology Real

noncomputable section

namespace Hyperbolic.Tube

open ConeModel

/-- The direction part of Fermi coordinates: `tanh |w| e^{i arg w} = tanh |w| (w / |w|)`. -/
theorem tanh_norm_mul_exp_arg (w : ℂ) :
    ((tanh ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.arg w * Complex.I) =
      ((tanh ‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hn : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by simpa using hw
    congr 1
    rw [eq_div_iff hn, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w

/-- The map `w ↦ tanh |w| e^{i arg w}` is continuous, also at the origin. -/
theorem continuous_tanh_norm_mul_exp_arg :
    Continuous fun w : ℂ => ((tanh ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.arg w * Complex.I) := by
  have htanh : Continuous fun w : ℂ => tanh ‖w‖ := by
    have h : (fun w : ℂ => tanh ‖w‖) = fun w : ℂ => sinh ‖w‖ / cosh ‖w‖ :=
      funext fun w => tanh_eq_sinh_div_cosh _
    rw [h]
    exact (continuous_sinh.comp continuous_norm).div (continuous_cosh.comp continuous_norm)
      fun w => (cosh_pos _).ne'
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw : w₀ = 0
  · subst hw
    rw [ContinuousAt]
    simp only [norm_zero, tanh_zero, Complex.ofReal_zero, zero_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : (fun w : ℂ => ‖((tanh ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.arg w * Complex.I)‖) =
        fun w : ℂ => |tanh ‖w‖| := by
      funext w
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, norm_eq_abs]
    rw [h]
    have h0 : Continuous fun w : ℂ => |tanh ‖w‖| := continuous_abs.comp htanh
    simpa using h0.tendsto (0 : ℂ)
  · have h : (fun w : ℂ => ((tanh ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.arg w * Complex.I)) =
        fun w : ℂ => ((tanh ‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) :=
      funext tanh_norm_mul_exp_arg
    rw [h]
    have hn : ((‖w₀‖ : ℝ) : ℂ) ≠ 0 := by simpa using hw
    exact (Complex.continuous_ofReal.comp htanh).continuousAt.mul
      (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt hn)

/-- Fermi coordinates are continuous. -/
theorem continuous_fermi : Continuous fermi := by
  have hz : Continuous fun p : ℂ × ℝ =>
      ((exp p.2 * tanh ‖p.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg p.1 * Complex.I) := by
    have h : (fun p : ℂ × ℝ =>
        ((exp p.2 * tanh ‖p.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg p.1 * Complex.I)) =
        fun p : ℂ × ℝ => ((exp p.2 : ℝ) : ℂ) *
          (((tanh ‖p.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg p.1 * Complex.I)) := by
      funext p
      push_cast
      ring
    rw [h]
    exact (Complex.continuous_ofReal.comp (continuous_exp.comp continuous_snd)).mul
      (continuous_tanh_norm_mul_exp_arg.comp continuous_fst)
  have ht : Continuous fun p : ℂ × ℝ => exp p.2 / cosh ‖p.1‖ :=
    (continuous_exp.comp continuous_snd).div (continuous_cosh.comp (continuous_norm.comp
      continuous_fst)) fun p => (cosh_pos _).ne'
  exact Continuous.subtype_mk (hz.prodMk ht) _

/-- A point at hyperbolic distance at most `n` from the base point of the axis has Fermi
coordinates `(w, ζ)` with `|w| ≤ n` and `|ζ| ≤ n`. -/
theorem norm_le_and_abs_le_of_dist_fermi_le {p : ℂ × ℝ} {n : ℝ}
    (h : dist (fermi p) (fermi ((0 : ℂ), (0 : ℝ))) ≤ n) : ‖p.1‖ ≤ n ∧ |p.2| ≤ n := by
  have hc : cosh (dist (fermi p) (fermi ((0 : ℂ), (0 : ℝ)))) = cosh p.2 * cosh ‖p.1‖ := by
    rw [cosh_dist_fermi, coshDist_axis_right, sub_zero]
  have h1 : cosh ‖p.1‖ ≤ cosh (dist (fermi p) (fermi ((0 : ℂ), (0 : ℝ)))) := by
    rw [hc]
    exact le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _)
  have h2 : cosh p.2 ≤ cosh (dist (fermi p) (fermi ((0 : ℂ), (0 : ℝ)))) := by
    rw [hc]
    exact le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)
  rw [cosh_le_cosh, abs_of_nonneg dist_nonneg] at h1 h2
  exact ⟨(le_abs_self _).trans (h1.trans h), h2.trans h⟩

/-- Fermi coordinates are a proper map. -/
theorem isProperMap_fermi : IsProperMap fermi := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_fermi, fun K hK => ?_⟩
  obtain ⟨n, hn⟩ := hK.isBounded.subset_closedBall (fermi ((0 : ℂ), (0 : ℝ)))
  have hcomp : IsCompact (closedBall (0 : ℂ) n ×ˢ closedBall (0 : ℝ) n) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine hcomp.of_isClosed_subset (hK.isClosed.preimage continuous_fermi) fun p hp => ?_
  obtain ⟨h1, h2⟩ := norm_le_and_abs_le_of_dist_fermi_le (mem_closedBall.1 (hn hp))
  exact ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 (by rwa [norm_eq_abs])⟩

/-- Fermi coordinates are a homeomorphism of `ℂ × ℝ` onto hyperbolic space. -/
def fermiHomeomorph : ℂ × ℝ ≃ₜ UpperHalfSpace :=
  IsHomeomorph.homeomorph fermi (isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨continuous_fermi, isProperMap_fermi.isClosedMap, fermi_bijective⟩)

/-- The homeomorphism `fermiHomeomorph` is the map `ConeModel.fermi`. -/
theorem fermiHomeomorph_apply (p : ℂ × ℝ) : fermiHomeomorph p = ConeModel.fermi p :=
  rfl

/-- Fermi coordinates of a point in terms of the point of the plane: the complex coordinate is
`e^ζ tanh |w| (w / |w|)`. -/
theorem fermi_z (p : ℂ × ℝ) :
    (fermi p).z = ((exp p.2 : ℝ) : ℂ) * (((tanh ‖p.1‖ : ℝ) : ℂ) * (p.1 / (‖p.1‖ : ℂ))) := by
  rw [fermi, fermiPolar_z, ← tanh_norm_mul_exp_arg]
  push_cast
  ring

/-- The height of a point in Fermi coordinates is `e^ζ / cosh |w|`. -/
theorem fermi_t (p : ℂ × ℝ) : (fermi p).t = exp p.2 / cosh ‖p.1‖ :=
  rfl

/-- Screw motions along the axis are isometries of `H³`: rotation by `φ` and translation by `s`
in Fermi coordinates. -/
theorem exists_isometry_fermi (φ s : ℝ) :
    ∃ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p : ℂ × ℝ,
      ConeModel.fermi (p.1 * (Circle.exp φ : ℂ), p.2 + s) = γ (ConeModel.fermi p) := by
  refine ⟨moebius (affineMatrix ((s : ℂ) + φ * Complex.I) 0), fun p => ?_⟩
  have hnorm : ‖p.1 * (Circle.exp φ : ℂ)‖ = ‖p.1‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hexp : Complex.exp ((s : ℂ) + φ * Complex.I) = ((exp s : ℝ) : ℂ) * (Circle.exp φ : ℂ) := by
    rw [Complex.exp_add, Circle.coe_exp]
    push_cast
    rfl
  apply UpperHalfSpace.ext
  · change _ = (affineMatrix ((s : ℂ) + φ * Complex.I) 0 • fermi p).z
    rw [affineMatrix_smul_z, fermi_z, fermi_z, hnorm, hexp, add_zero]
    simp only [exp_add]
    push_cast
    ring
  · change _ = (affineMatrix ((s : ℂ) + φ * Complex.I) 0 • fermi p).t
    rw [affineMatrix_smul_t, fermi_t, fermi_t, hnorm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, exp_add]
    ring

end Hyperbolic.Tube
