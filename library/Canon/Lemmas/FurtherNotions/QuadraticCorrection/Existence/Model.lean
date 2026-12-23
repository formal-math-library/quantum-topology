/-
Extension of positive complex structures over a handle.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.StructurePaths
import Canon.Lemmas.Surface.Circle

/-!
# Positive complex structures over a handle

The positive complex structures of `ℝ³ × ℝ` form a simply connected space, so a continuous family
of them over the part `D² × S¹` of the boundary of a handle `D² × D²` extends over the handle.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_handle_extension`: the extension.
-/

open Set Metric Filter Topology
open FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherNotions.QuadraticCorrection

/-- The direction of a complex number, `1` for zero. -/
private def dir (y : ℂ) : Circle := if h : y ≠ 0 then Circle.ofNonzero ⟨y, h⟩ else 1

private theorem continuousAt_dir {y : ℂ} (hy : y ≠ 0) : ContinuousAt dir y := by
  have h : ContinuousOn dir {z | z ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Circle.ofNonzero.continuous.congr fun z => (dif_pos z.2 : dir z = _).symm
  exact h.continuousAt (isOpen_ne.mem_nhds hy)

/-- **A continuous family of positive structures over `D² × S¹` extends over `D² × D²`.** -/
theorem exists_handle_extension
    {γ : closedBall (0 : ℂ) 1 × Circle → TubeVector →L[ℝ] TubeVector} (hγ : Continuous γ)
    (hsq : ∀ p v, γ p (γ p v) = -v) (hpos : ∀ p, IsPositiveTubeMap (γ p)) :
    ∃ Γ : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → TubeVector →L[ℝ] TubeVector,
      Continuous Γ ∧ (∀ p v, Γ p (Γ p v) = -v) ∧ (∀ p, IsPositiveTubeMap (Γ p)) ∧
        ∀ x u, Γ (x, Circle.toClosedBall u) = γ (x, u) := by
  -- the family as one over `ℝ³ × S¹`
  let s : closedBall (0 : ℂ) 1 → Vec3 := fun z => !₂[(z : ℂ).re, (z : ℂ).im, 0]
  let r : Vec3 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨(max 1 ‖Complex.equivRealProdCLM.symm (x 0, x 1)‖)⁻¹ •
        Complex.equivRealProdCLM.symm (x 0, x 1), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩
  have hs : Continuous s := by fun_prop
  have hr : Continuous r := by
    have h : Continuous fun x : Vec3 => (max 1 ‖Complex.equivRealProdCLM.symm (x 0, x 1)‖)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x => by positivity
    exact (h.smul (by fun_prop)).subtype_mk _
  have hrs : ∀ z, r (s z) = z := fun z => Subtype.ext <| by
    have h1 : Complex.equivRealProdCLM.symm (s z 0, s z 1) = (z : ℂ) := by
      simp [s, Complex.equivRealProdCLM_symm_apply]
    show (max 1 ‖Complex.equivRealProdCLM.symm (s z 0, s z 1)‖)⁻¹ •
      Complex.equivRealProdCLM.symm (s z 0, s z 1) = (z : ℂ)
    rw [h1, max_eq_left (mem_closedBall_zero_iff.1 z.2), inv_one, one_smul]
  obtain ⟨e₀, G, he₀, hG, hGsq, hG0, hG1⟩ := exists_path_to_standardStructure
    (M := fun p : LoopModel => γ (r p.1, p.2)) (hγ.comp (by fun_prop)) (fun p => hsq _)
    fun p => hpos _
  let τ : ℂ → ℝ := fun y => min 1 (2 * (1 - ‖y‖))
  let Γ : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → TubeVector →L[ℝ] TubeVector := fun p =>
    G (τ p.2) (s p.1, dir p.2)
  have hΓ : Continuous Γ := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : (p.2 : ℂ) = 0
    · refine (continuousAt_const (y := standardStructure e₀)).congr ?_
      have h1 : ∀ᶠ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 in 𝓝 p, ‖(q.2 : ℂ)‖ < 1 / 2 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hp])
      filter_upwards [h1] with q hq
      rw [← hG1 (s q.1, dir q.2)]
      exact congrArg (fun t => G t _) (min_eq_left (by linarith)).symm
    · exact hG.continuousAt.comp (f := fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
        (τ q.2, (s q.1, dir q.2))) (ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk
          (by fun_prop) ((continuousAt_dir hp).comp (f := fun q : closedBall (0 : ℂ) 1 ×
            closedBall (0 : ℂ) 1 => (q.2 : ℂ)) (by fun_prop))))
  have hbd : ∀ x u, Γ (x, Circle.toClosedBall u) = γ (x, u) := fun x u => by
    have h1 : τ u = 0 := by simp [τ, Circle.norm_coe]
    have h2 : dir u = u := (dif_pos u.coe_ne_zero).trans (Circle.ofNonzero_toNonzero u)
    show G (τ u) (s x, dir u) = _
    rw [h1, h2, hG0, hrs]
  have hc := (convex_closedBall (0 : ℂ) 1).isPreconnected
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1 hc
  exact ⟨Γ, hΓ, fun p => hGsq _ _, isPositiveTubeMap_of_preconnected hΓ (fun p => hGsq _ _)
    (z₀ := (⟨0, mem_closedBall_self zero_le_one⟩, Circle.toClosedBall 1))
    (by rw [hbd]; exact hpos _), hbd⟩

end FurtherNotions.QuadraticCorrection

end
