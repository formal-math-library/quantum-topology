/-
The inequality of Kato and the embedding of Sobolev in dimension four.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevProduct

/-!
# The inequality of Kato

The length of a function with values in a Euclidean space changes no faster than the function moves
for any connection that preserves the scalar product.  So over compact sets of a framed manifold of
dimension four the function is bounded in `L⁴` by its covariant derivatives in square mean, with a
constant that does not depend on the connection.

## Main results

* `FurtherProofs.MonopoleKnot.exists_eLpNorm_four_le_of_inner_eq`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : M → V}

/-- The function `√(1 + ‖f‖²)` is smooth. -/
theorem contMDiff_sqrt_one_add (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => √(1 + ‖f x‖ ^ 2) := fun x =>
  (Real.contDiffAt_sqrt (by positivity)).contMDiffAt.comp x
    (((contDiff_const.add (contDiff_norm_sq ℝ)).contMDiff.comp hf) x)

/-- The derivatives of `√(1 + ‖f‖²)`. -/
theorem sqrt_mul_frameDeriv_sqrt (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (i : ι) (x : M) :
    √(1 + ‖f x‖ ^ 2) * frameDeriv e i (fun x => √(1 + ‖f x‖ ^ 2)) x =
      ⟪f x, frameDeriv e i f x⟫ := by
  have h3 := (contMDiff_sqrt_one_add hf).mdifferentiableAt (x := x) (by simp)
  have h4 := hf.mdifferentiableAt (x := x) (by simp)
  have h5 := frameDeriv_fun_mul e i h3 h3
  have h6 : frameDeriv e i (fun y => ⟪f y, f y⟫) x =
      ⟪frameDeriv e i f x, f x⟫ + ⟪f x, frameDeriv e i f x⟫ :=
    frameDeriv_fun_bilin e i (innerSL ℝ) h4 h4
  have h7 : MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪f y, f y⟫) x :=
    (contMDiff_bilin (innerSL ℝ) hf hf).mdifferentiableAt (by simp)
  have h8 : (fun y => √(1 + ‖f y‖ ^ 2) * √(1 + ‖f y‖ ^ 2)) = fun y => 1 + ⟪f y, f y⟫ :=
    funext fun y => by rw [Real.mul_self_sqrt (by positivity), real_inner_self_eq_norm_sq]
  rw [h8, frameDeriv_fun_add e i mdifferentiableAt_const h7, frameDeriv_fun_const, zero_add, h6,
    real_inner_comm] at h5
  linarith

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]

variable (V) in
/-- **The inequalities of Kato and Sobolev** in dimension four, over compact sets.  The functions
`g i` are covariant derivatives of `f` for a connection that preserves the scalar product. -/
theorem exists_eLpNorm_four_le_of_inner_eq (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K') :
    ∃ C : ℝ≥0, ∀ (f : M → V) (g : ι → M → V), ContMDiff I 𝓘(ℝ, V) ∞ f →
      (∀ i x, ⟪f x, frameDeriv e i f x⟫ = ⟪f x, g i x⟫) →
      eLpNorm f 4 ((frameVolume e).restrict K) ≤
        C * (1 + eLpNorm f 2 ((frameVolume e).restrict K') +
          ∑ i, eLpNorm (g i) 2 ((frameVolume e).restrict K')) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure ((frameVolume e).restrict K') :=
    isFiniteMeasure_restrict.2 hK'.measure_lt_top.ne
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le ℝ hE he hK hK' h
  set v := eLpNorm (fun _ : M => (1 : ℝ)) 2 ((frameVolume e).restrict K')
  have hv : v ≠ ⊤ := (memLp_const 1).2.ne
  refine ⟨C * (v.toNNReal + 1), fun f g hf hfg => ?_⟩
  set a := eLpNorm f 2 ((frameVolume e).restrict K')
  set b := ∑ i, eLpNorm (g i) 2 ((frameVolume e).restrict K')
  have h1 (x : M) : ‖f x‖ ≤ √(1 + ‖f x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 (i : ι) (x : M) :
      ‖frameDeriv e i (fun x => √(1 + ‖f x‖ ^ 2)) x‖ ≤ ‖g i x‖ := by
    have h3 : 0 < √(1 + ‖f x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine le_of_mul_le_mul_left ?_ h3
    calc √(1 + ‖f x‖ ^ 2) * ‖frameDeriv e i (fun x => √(1 + ‖f x‖ ^ 2)) x‖
        = |⟪f x, g i x⟫| := by
          rw [← hfg, ← sqrt_mul_frameDeriv_sqrt hf, abs_mul, abs_of_pos h3, Real.norm_eq_abs]
      _ ≤ ‖f x‖ * ‖g i x‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by gcongr; exact h1 x
  have h3 : eLpNorm (fun x => √(1 + ‖f x‖ ^ 2)) 2 ((frameVolume e).restrict K') ≤ v + a :=
    (eLpNorm_mono_real (g := fun x => 1 + ‖f x‖) fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg (f x)]).trans
      ((eLpNorm_add_le aestronglyMeasurable_const hf.continuous.aestronglyMeasurable.norm
        one_le_two).trans_eq (by rw [eLpNorm_norm]))
  calc eLpNorm f 4 ((frameVolume e).restrict K)
      ≤ eLpNorm (fun x => √(1 + ‖f x‖ ^ 2)) 4 ((frameVolume e).restrict K) :=
        eLpNorm_mono_real h1
    _ ≤ C * (v + a + b) := (hC _ (contMDiff_sqrt_one_add hf)).trans (by
        rw [sobolevSize_succ]
        gcongr
        · exact h3
        · exact Finset.sum_le_sum fun i _ => eLpNorm_mono (h2 i))
    _ ≤ _ := by
        push_cast
        rw [ENNReal.coe_toNNReal hv, mul_assoc]
        gcongr
        calc v + a + b ≤ v * 1 + v * (a + b) + (1 + (a + b)) := by
              rw [mul_one, add_assoc]
              exact add_le_add le_self_add le_add_self
          _ = _ := by ring

end FurtherProofs.MonopoleKnot
