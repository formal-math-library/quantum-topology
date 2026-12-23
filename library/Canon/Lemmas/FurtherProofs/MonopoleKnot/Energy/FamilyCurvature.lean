/-
The curvature of the spinors for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConnection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch

/-!
# The curvature of the spinors in a family of metrics

For the metrics of a smooth family the connections on the positive spinors are smooth in the
parameter and the point together.  So their curvature is bounded near each parameter and point.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.contMDiffOn_gaugeForm_stretch`: the connections.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_norm_curvatureMap_stretch_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

omit [FiniteDimensional ℝ E] in
/-- The difference of the Levi-Civita connections of two metrics, along the frame of a gauge. -/
theorem sum_turn_smul_gaugeStretchForm (G : T.Stretch) (k : T.Index) (i a b : Fin 4) (x : M) :
    (∑ j, T.turn k x i j • gaugeStretchForm G k j x) a b = (T.stretch G).leviCivita k i a b x -
      ∑ m, G.turned k x i m * T.leviCivita k m a b x := by
  have h1 := sum_mul_smul (G.turned k x) (T.turn k x) (fun l => T.connection k l x a b) i
  rw [G.turned_mul_turn, sum_mul_smul] at h1
  simp only [smul_eq_mul, T.sum_turn_mul_connection] at h1
  have h2 : ∑ j, T.turn k x i j * (T.stretch G).connection k j x a b = _ :=
    (T.stretch G).sum_turn_mul_connection k i a b x
  refine Eq.trans ?_ (congrArg₂ (· - ·) h2 h1)
  rw [← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, Matrix.smul_apply, gaugeStretchForm, Matrix.sub_apply, Matrix.sum_apply]
  rfl

namespace SpincBundle

variable (S : SpincBundle T) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)

include hG

/-- The connections on the positive spinors for the metrics of a smooth family. -/
theorem contMDiffOn_gaugeForm_stretch (k : T.Index) (i : Fin 4) (p : ℍ[ℝ]) :
    ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : Λ × M => (S.stretch (G z.1)).plus.gaugeForm k i z.2 p) (univ ×ˢ T.source k) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (N : Matrix (Fin 4) (Fin 4) ℝ) :
      leftPart N * p = ∑ a, ∑ b, N a b • (leftPart (Matrix.single a b 1) * p) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single N]
    simp only [map_sum, ← smul_mul_assoc, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one,
      Finset.sum_mul]
  have h2 (j : Fin 4) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : Λ × M => S.plus.gaugeForm k j z.2 p) (univ ×ˢ T.source k) := by
    simp only [MetricBundle.gaugeForm_apply]
    exact (S.plus.contMDiffOn_form k j p).comp contMDiffOn_snd fun z hz => hz.2
  have h3 (m a b : Fin 4) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞
      (fun z : Λ × M => T.leviCivita k m a b z.2) (univ ×ˢ T.source k) := fun z hz =>
    ((T.contMDiffAt_leviCivita hz.2 m a b).comp z contMDiffAt_snd).contMDiffWithinAt
  refine ((contMDiffOn_finsetSum (t := Finset.univ) fun j _ => (hG k i j).smul (h2 j)).sub
    (contMDiffOn_finsetSum (t := Finset.univ) fun a _ => contMDiffOn_finsetSum (t := Finset.univ)
      fun b _ => ((hG.contMDiffOn_leviCivita k i a b).sub (contMDiffOn_finsetSum (t := Finset.univ)
        fun m _ => (hG k i m).mul (h3 m a b))).smul (contMDiffOn_const
          (c := leftPart (Matrix.single a b 1) * p)))).congr fun z hz => ?_
  have h4 : leftPart (∑ j, T.turn k z.2 i j • gaugeStretchForm (G z.1) k j z.2) * p =
      ∑ j, T.turn k z.2 i j • (leftPart (gaugeStretchForm (G z.1) k j z.2) * p) := by
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  have h5 : ∑ j, (G z.1).turned k z.2 i j • S.plus.gaugeForm k j z.2 p =
      ∑ j, T.turn k z.2 i j • ∑ l, (G z.1).toFun z.2 j l • S.plus.form k l z.2 p := by
    simp only [MetricBundle.gaugeForm_apply]
    rw [← sum_mul_smul, ← sum_mul_smul, (G z.1).turned_mul_turn]
  rw [h1] at h4
  simp only [sum_turn_smul_gaugeStretchForm] at h4
  refine ((S.stretch (G z.1)).plus.gaugeForm_apply k i z.2 p).trans (Eq.trans ?_
    (congrArg₂ (· - ·) h5 h4).symm)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (congrArg _ (S.form_twist_left hz.2 j p)).trans
    (smul_sub _ _ _)

variable [BoundarylessManifold I M]

/-- **The curvature of the spinors** for the metrics of a smooth family is bounded near each
parameter and point. -/
theorem exists_norm_curvatureMap_stretch_le (l₀ : Λ) (x₀ : M) : ∃ C, ∀ᶠ z in 𝓝 (l₀, x₀),
    ∀ i j p, ‖(S.stretch (G z.1)).plus.curvatureMap i j z.2 p‖ ≤ C * ‖p‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x₀
  have hk : (univ ×ˢ T.source k : Set (Λ × M)) ∈ 𝓝 (l₀, x₀) :=
    (isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ _, T.mem_source_index x₀⟩
  let F (z : Λ × M) := (S.stretch (G z.1)).plus
  have h1 (i : Fin 4) : ContinuousAt (fun z => (F z).gaugeForm k i z.2) (l₀, x₀) :=
    continuousAt_clm_apply.2 fun p =>
      ((S.contMDiffOn_gaugeForm_stretch hG k i p).contMDiffAt hk).continuousAt
  have h2 (i j : Fin 4) : ContinuousAt (fun z => frameDeriv ((T.stretch (G z.1)).gauge k) i
      ((F z).gaugeForm k j) z.2) (l₀, x₀) := continuousAt_clm_apply.2 fun p => by
    refine ((hG.contMDiffOn_frameDeriv (S.contMDiffOn_gaugeForm_stretch hG k j p) i).contMDiffAt
      hk).continuousAt.congr ?_
    filter_upwards [hk] with z hz
    exact frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ ℍ[ℝ] p)
      (((F z).contMDiffAt_gaugeForm hz.2 j).mdifferentiableAt (by simp))
  have h3 (i j : Fin 4) : ContinuousAt (fun z => (F z).gaugeCurvature k i j z.2) (l₀, x₀) := by
    refine (((h2 i j).sub (h2 j i)).add (((h1 i).clm_comp (h1 j)).sub
      ((h1 j).clm_comp (h1 i)))).sub (tendsto_finsetSum _ fun m _ =>
        (((hG.contMDiffOn_bracket k i j m).contMDiffAt hk).continuousAt).smul (h1 m))
  refine ⟨∑ a, ∑ b, (‖(F (l₀, x₀)).gaugeCurvature k a b x₀‖ + 1), ?_⟩
  filter_upwards [hk, eventually_all.2 fun a => eventually_all.2 fun b =>
    (h3 a b).norm.eventually_lt_const (lt_add_one _)] with z hz h4 i j p
  have h5 : (fun a b => (F z).gaugeCurvature k a b z.2 ((F z).turn k z.2 p)) = PropertyP.rotated
      (T.turn k z.2) fun a b => (F z).turn k z.2 ((F z).curvatureMap a b z.2 p) :=
    funext fun a => funext fun b => ((F z).sum_turn_curvatureMap hz.2 a b p).symm
  have h6 := congrFun (congrFun (congrArg (PropertyP.rotated (T.turn k z.2).transpose) h5) i) j
  rw [PropertyP.rotated_rotated, T.transpose_mul_turn, PropertyP.rotated_one] at h6
  rw [← ((F z).turn k z.2).norm_map, ← h6, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (T.abs_turn_apply_le k z.2 a i)
    (abs_nonneg _) (T.abs_turn_apply_le k z.2 b j))).trans ?_
  refine (ContinuousLinearMap.le_of_opNorm_le _ (h4 a b).le _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]

end SpincBundle

end FurtherProofs.MonopoleKnot
