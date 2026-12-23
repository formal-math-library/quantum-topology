/-
A homeomorphism of the torus which moves the hole of an S-move.
-/
import Canon.Lemmas.Bordism.TorusPlug
import Canon.Lemmas.FurtherTheory.SMoveTorus.SquareMotion
import Canon.Lemmas.Manifold.GermExtension

/-!
# Moving the hole of the torus

The round hole of the torus of an S-move and the round hole which a disc plugs differ by a
homeomorphism of the torus.

* `FurtherTheory.SMoveTorus.exists_moveHole`: this homeomorphism.
-/

open Set Function Metric Topology AlgebraicTopology
open scoped Manifold unitInterval ContDiff
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- A motion of the open square which turns the disc of radius `1/10` about the origin by a half
turn and stretches it to the disc of radius `1/4`. -/
theorem exists_stretchMotion : ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily openSquare Θ ∧
    ∀ w : ℂ, ‖w‖ ≤ 1 → Θ 1 (-(1 / 10 : ℝ) • w) = w / 4 := by
  let c : ℝ → ℂ := fun s => (1 + 3 / 2 * s ^ 2 : ℝ) * Complex.exp ((s * Real.pi : ℝ) * Complex.I)
  have hc : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => 1 + 3 / 2 * s ^ 2 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun s : ℝ => s * Real.pi := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h1).mul
      (((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const).cexp)
  have hn : ∀ s, ‖c s‖ = 1 + 3 / 2 * s ^ 2 := fun s => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hc0 : ∀ s, c s ≠ 0 := fun s => norm_pos_iff.1 (by rw [hn]; positivity)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) (1 / 10), c s * y ∈ openSquare := by
    intro s hs y hy
    have h1 : ‖c s * y‖ ≤ 1 / 4 := by
      rw [norm_mul, hn]
      have := mem_closedBall_zero_iff.1 hy
      have h2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
      nlinarith [norm_nonneg y, sq_nonneg s]
    exact ⟨by linarith [Complex.abs_re_le_norm (c s * y)],
      by linarith [Complex.abs_im_le_norm (c s * y)]⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (K := closedBall (0 : ℂ) (1 / 10)) (W := univ) (O := openSquare) (V := ∅)
    (f := fun s y => c s * y) (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
    ((hc.comp contDiff_fst).mul contDiff_snd).contDiffOn (fun y _ => by simp [c])
    ((isOpen_lt (f := fun y : ℂ => |y.re|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun y : ℂ => |y.im|) (by fun_prop) continuous_const)) isOpen_empty
    (fun s y hy => hy.1.elim) (fun s _ => (mul_right_injective₀ (hc0 s)).injOn)
    (fun s _ y _ => by
      have e : fderiv ℝ (fun y => c s * y) y = (ContinuousLinearMap.mul ℝ ℂ (c s)) := by
        exact (ContinuousLinearMap.mul ℝ ℂ (c s)).fderiv
      rw [e]
      exact (mulLeft_bijective₀ _ (hc0 s)))
    fun s hs y hy => Or.inl (hmaps s hs y hy)
  refine ⟨Θ, hΘ, fun w hw => ?_⟩
  have hy : -(1 / 10 : ℝ) • w ∈ closedBall (0 : ℂ) (1 / 10) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
    linarith
  rw [hev.self_of_nhdsSet _ hy 1, hτ]
  simp only [c, one_mul, Complex.exp_pi_mul_I]
  rw [Complex.real_smul]
  push_cast
  ring

theorem torusPoint_add (y y' : ℂ) : torusPoint (y + y') = torusPoint y + torusPoint y' := by
  funext i
  fin_cases i <;> rfl

/-- A homeomorphism of the torus takes the hole of the torus of an S-move to the one which a disc
plugs. -/
theorem exists_moveHole : ∃ e : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2,
    (Manifold.FlatTorus.orientation 2).HomeomorphPreserves (Manifold.FlatTorus.orientation 2) e ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → e (holeDisc w) = TorusPlug.disc w := by
  obtain ⟨Θ, hΘ, hw⟩ := exists_stretchMotion
  obtain ⟨F, hF, hF0, hF1⟩ := exists_torusMotion hΘ
  let G : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 := fun t =>
    (F t).trans (Homeomorph.addRight (torusPoint ((t : ℝ) • TorusPlug.centre)))
  have hG : Continuous fun p : I × Manifold.FlatTorus 2 => G p.1 p.2 :=
    hF.add (continuous_torusPoint.comp ((continuous_subtype_val.comp continuous_fst).smul
      continuous_const))
  have hp := Surface.homeomorphPreserves_of_isotopy (o := Manifold.FlatTorus.orientation 2) hG
    (Homeomorph.ext fun q => ?_) (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  · refine ⟨G 1, hp, fun w hw' => ?_⟩
    have hs : -(1 / 10 : ℝ) • w ∈ closedSquare := by
      have := abs_le.1 ((Complex.abs_re_le_norm w).trans hw')
      have := abs_le.1 ((Complex.abs_im_le_norm w).trans hw')
      constructor <;> rw [abs_le] <;> constructor <;> simp <;> linarith
    show F 1 (torusPoint (-(1 / 10 : ℝ) • w)) + torusPoint (((1 : I) : ℝ) • TorusPlug.centre) = _
    rw [hF1 1 _ hs, show ((1 : I) : ℝ) = 1 from rfl, hw w hw', one_smul, ← torusPoint_add,
      add_comm, torusPoint_eq_proj]
    rfl
  · show F 0 q + torusPoint (((0 : I) : ℝ) • TorusPlug.centre) = q
    have h0 : torusPoint 0 = 0 := by simpa using torusPoint_add 0 0
    rw [hF0, show ((0 : I) : ℝ) = 0 from rfl, zero_smul, h0, add_zero]
    rfl

end FurtherTheory.SMoveTorus

end
