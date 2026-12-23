/-
Smaller charts at the zeros of the combing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurnChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Smaller charts at the zeros of the combing

A chart which shows a zero of the combing of a framed diagram, and its index, can be made smaller.
So a framing may be changed away from the zero.

## Main results

* `FurtherProofs.KuperbergFramed.isZeroChart_comp_smul`: smaller charts.
* `FurtherProofs.KuperbergFramed.exists_isZeroChart_of_eventually`: framings which agree near the
  zero.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → M} {w : ℤ} {r : ℝ}

/-- The columns of a smaller chart. -/
theorem frameColumn_comp_smul (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ) (k : Fin 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    frameColumn F (fun v => χ (r • v)) k v = r • frameColumn F χ k (r • v) := by
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) => r • v) v
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ((hasFDerivAt_id v).const_smul r).hasMFDerivAt
  have h2 := ((hχ.mdifferentiableAt (x := r • v) (by simp)).hasMFDerivAt.comp v h1).mfderiv
  rw [frameColumn, frameColumn, ← map_smul]
  exact congrArg (F (χ (r • v))).symm ((DFunLike.congr_fun h2 _).trans (map_smul
    (mfderiv (𝓡 3) (𝓡 3) χ (r • v)) r _))

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Smaller charts at a zero of the combing** show the same index. -/
theorem isZeroChart_comp_smul (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsZeroChart o F h χ w) (hr : 0 < r) (hr1 : r ≤ 1) :
    IsZeroChart o F h (fun v => χ (r • v)) w := by
  obtain ⟨hS, hiso, b, hb, hper, hang⟩ := hχ
  have hdisc : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ v ∈ unitDisc, t • v ∈ unitDisc := fun ht ht1 v hv =>
    ⟨by rw [PiLp.smul_apply, hv.1, smul_zero], by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      nlinarith [hv.2, norm_nonneg v]⟩
  refine ⟨isSurfaceChart_comp_smul hS hr, fun v hv h1 =>
    (smul_eq_zero.1 (hiso _ (hdisc hr hr1 v hv) h1)).resolve_left hr.ne', ?_⟩
  let P : ℂ → ℂ := fun z =>
    ⟨frameColumn F χ 0 (planePoint z) 0, frameColumn F χ 1 (planePoint z) 0⟩
  have hE : ∀ k, Continuous fun z : ℂ => frameColumn F χ k (planePoint z) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      ((continuous_frameColumn hF hS.1 k).comp planePoint.continuous)
  have hP : Continuous P := continuous_complex_mk (hE 0) (hE 1)
  have hP0 : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z ∈ Metric.sphere (0 : ℂ) 1, P (t * z) ≠ 0 := by
    intro t ht ht1 z hz h1
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h2 : ‖(t * z : ℂ)‖ = t := by
      rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h3 := hiso _ ⟨planePoint_apply_two _, by rwa [norm_planePoint, h2]⟩
      (isCombingZero_of_frameColumn_eq_zero hF hh hS (planePoint_apply_two (t * z))
        (congrArg Complex.re h1) (congrArg Complex.im h1))
    rw [← norm_eq_zero, norm_planePoint, h2] at h3
    exact ht.ne' h3
  have hPw : HasWinding P w := HasWinding.of_isAngle hb hper fun s => by
    have h1 := hang s
    rwa [← planePoint_exp] at h1
  have hpos : ∀ t : unitInterval, 0 < 1 - (t : ℝ) * (1 - r) ∧ 1 - (t : ℝ) * (1 - r) ≤ 1 :=
    fun t => ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  have hPr : HasWinding (fun z => P (r * z)) w :=
    (HasWinding.homotopy (H := fun t z => P ((1 - (t : ℝ) * (1 - r) : ℝ) * z))
      (hP.comp (by fun_prop)).continuousOn (fun t z hz => hP0 _ (hpos t).1 (hpos t).2 z hz)
      (hPw.congr fun z _ => by simp)).congr fun z _ => by simp
  obtain ⟨a, ha, hper', hang'⟩ := hPr.exists_isAngle (hP0 r hr hr1)
  refine ⟨a, ha, hper', fun s => ?_⟩
  have h1 := (hang' s).smul hr
  have h2 : ∀ k, r * frameColumn F χ k (planePoint (r * Circle.exp s)) 0 =
      frameColumn F (fun v => χ (r • v)) k (planePoint (Circle.exp s)) 0 := fun k => by
    rw [frameColumn_comp_smul hS.1, ← map_smul, Complex.real_smul]
    rfl
  rw [← planePoint_exp]
  exact h2 0 ▸ h2 1 ▸ h1

/-- **A framing which agrees with the given one near a zero of the combing**, on the surface, has
the same zero there. -/
theorem exists_isZeroChart_of_eventually (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsZeroChart o F h χ w) (hGF : ∀ᶠ p in 𝓝[{p | h p = 0}] (χ 0), G p = F p) :
    ∃ χ', IsZeroChart o G h χ' w ∧ χ' 0 = χ 0 := by
  have h1 : Tendsto χ (𝓝[{v | v 2 = 0}] 0) (𝓝[{p | h p = 0}] (χ 0)) :=
    hχ.1.1.continuous.continuousWithinAt.tendsto_nhdsWithin fun v hv => apply_eq_zero_of_mem hχ.1 hv
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually hGF)
  set r := min (ε / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  obtain ⟨h2, h3, b, hb, hper, hang⟩ := isZeroChart_comp_smul hF hh hχ hr0 (min_le_right _ _)
  have h4 : ∀ v ∈ unitDisc, G (χ (r • v)) = F (χ (r • v)) := fun v hv => by
    refine hsub ⟨?_, by rw [mem_ofPred_eq, PiLp.smul_apply, hv.1, smul_zero]⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [hv.2, norm_nonneg v, min_le_left (ε / 2) 1]
  refine ⟨fun v => χ (r • v), ⟨h2, fun v hv h5 => h3 v hv ?_, b, hb, hper, fun s => ?_⟩, by simp⟩
  · simpa only [IsCombingZero, frameGradient, h4 v hv] using h5
  · rw [h4 _ ⟨by simp, ?_⟩]
    · exact hang s
    · rw [← planePoint_exp, norm_planePoint, Circle.norm_coe]

end FurtherProofs.KuperbergFramed

end
