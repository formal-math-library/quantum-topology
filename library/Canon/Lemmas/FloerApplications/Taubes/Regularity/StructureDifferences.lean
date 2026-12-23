/-
The differences of structures near a given one, at near points.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.StructureBounds

/-!
# Differences of structures

All bounds for the compatible almost complex structures near a given one that the equation of a
moved holomorphic curve needs, in a chart.

## Main definitions

* `FarFloer.Taubes.chartCommutator J B x₀`: the change of the structure `J` under the field `B` of
  endomorphisms, in the chart at `x₀`.

## Main results

* `FarFloer.Taubes.exists_forall_structures_le`: the bounds.
-/

open EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

section Sums

variable {V G : Type*} [NormedAddCommGroup V] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {O K : Set V}

/-- **Finite sums** of continuous maps near compact sets. -/
theorem exists_forall_norm_sum_le {q : ℕ} {c : Fin q → V → G} (hO : IsOpen O)
    (hc : ∀ i, ContinuousOn (c i) O) (hK : IsCompact K) (hKO : K ⊆ O) : ∃ C, 0 ≤ C ∧
      (∀ y ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin q), ‖∑ i, ξ i • c i y‖ ≤ C * ‖ξ‖) ∧
      ∀ ε > 0, ∃ r > 0, ∀ y ∈ K, ∀ b ∈ ball y r, ∀ ξ : EuclideanSpace ℝ (Fin q),
        ‖∑ i, ξ i • c i b - ∑ i, ξ i • c i y‖ ≤ ε * ‖ξ‖ := by
  have hs (w : Fin q → G) (ξ : EuclideanSpace ℝ (Fin q)) :
      ‖∑ i, ξ i • w i‖ ≤ q * ‖w‖ * ‖ξ‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin q, ‖ξ‖ * ‖w‖) (by simp; ring))
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le ξ i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
  have h1 : ContinuousOn (fun y i => c i y) O := continuousOn_pi.2 hc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h1.mono hKO)
  refine ⟨q * max C 0, by positivity, fun y hy ξ => (hs _ ξ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hC y hy).trans (le_max_left _ _)) (Nat.cast_nonneg q))
      (norm_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨r, hr, h2⟩ := mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt _
    (fun y hy => h1.continuousAt (hO.mem_nhds (hKO hy)))
      (dist_mem_uniformity (show 0 < ε / (q + 1) by positivity)))
  refine ⟨r, hr, fun y hy b hb ξ => ?_⟩
  have h3 : dist (fun i => c i y) (fun i => c i b) < ε / (q + 1) :=
    h2 ((dist_comm y b).trans_lt hb) hy
  rw [dist_comm, dist_eq_norm] at h3
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine (hs (fun i => c i b - c i y) ξ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h3.le (Nat.cast_nonneg q)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

end Sums

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {K : Set Space} {q : ℕ}

/-- The change of the structure `J` under the field `B` of endomorphisms, in the chart at `x₀`. -/
def chartCommutator (J B : EndomorphismField (𝓡 3) M) (x₀ : M) (y : Space) : Space →L[ℝ] Space :=
  (chartEndomorphism B x₀ y).comp (chartEndomorphism J x₀ y) -
    (chartEndomorphism J x₀ y).comp (chartEndomorphism B x₀ y)

/-- The change of the structure is determined on the image of the structure. -/
theorem chartCommutator_complex_complex (hα : IsContactForm o α)
    {J B : EndomorphismField (𝓡 3) M} (hJ : IsCompatibleStructure α J) (hB : IsStructureField α B)
    {y : Space} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (u : Space) : chartCommutator J B x₀ y
      (chartEndomorphism J x₀ y (chartEndomorphism J x₀ y u)) = -chartCommutator J B x₀ y u := by
  have h1 (u : Space) : chartEndomorphism B x₀ y
      (chartEndomorphism J x₀ y (chartEndomorphism J x₀ y u)) = -chartEndomorphism B x₀ y u :=
    chartEndomorphism_complex_complex hα hJ hB.apply_reeb hy u
  simp only [chartCommutator, sub_apply, ContinuousLinearMap.comp_apply, h1, map_neg]
  abel

theorem continuousOn_chartCommutator {J B : EndomorphismField (𝓡 3) M}
    (hJ : IsCompatibleStructure α J) (hB : IsStructureField α B) :
    ContinuousOn (chartCommutator J B x₀) (extChartAt (𝓡 3) x₀).target := by
  have h1 : ContinuousOn (chartEndomorphism B x₀) (extChartAt (𝓡 3) x₀).target :=
    (hB.contDiffOn x₀).continuousOn
  have h2 : ContinuousOn (chartEndomorphism J x₀) (extChartAt (𝓡 3) x₀).target :=
    (hJ.1 x₀).continuousOn
  exact (h1.clm_comp h2).sub (h2.clm_comp h1)

/-- **Structures near a given one**, at near points. -/
theorem exists_forall_structures_le (hα : IsContactForm o α)
    (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J})
    {B : Fin q → EndomorphismField (𝓡 3) M} (hB : ∀ i, IsStructureField α (B i)) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) :
    let S (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) :=
      structureInChart α J.1 x₀
    let F := chartEndomorphism J.1 x₀
    let G (i : Fin q) := chartCommutator J.1 (B i) x₀
    ∃ (K' : Set Space) (C : ℝ), IsCompact K' ∧ K' ⊆ (extChartAt (𝓡 3) x₀).target ∧ 1 ≤ C ∧
      (∀ y ∈ K, ‖S J y‖ ≤ C ∧ ‖fderiv ℝ (S J) y‖ ≤ C ∧ ‖F y‖ ≤ C ∧
        ∀ ξ : EuclideanSpace ℝ (Fin q), ‖∑ i, ξ i • G i y‖ ≤ C * ‖ξ‖) ∧
      ∀ ε > 0, ∃ r > 0, ∀ᶠ J' in 𝓝 J, ∀ y ∈ K, ∀ a ∈ ball y r, ∀ b ∈ ball y r, b ∈ K' ∧
        ‖S J' a - S J y‖ ≤ ε ∧ ‖S J' b - S J' a - fderiv ℝ (S J) y (b - a)‖ ≤ ε * ‖b - a‖ ∧
        ‖F b - F y‖ ≤ C * ‖b - y‖ ∧ ∀ ξ : EuclideanSpace ℝ (Fin q),
          ‖∑ i, ξ i • G i b - ∑ i, ξ i • G i y‖ ≤ ε * ‖ξ‖ := by
  intro S F G
  have hO := isOpen_extChartAt_target (I := 𝓡 3) x₀
  have hS : ContDiffOn ℝ ∞ (S J) (extChartAt (𝓡 3) x₀).target :=
    contDiffOn_structureInChart hα J.2 x₀
  have hF : ContDiffOn ℝ ∞ F (extChartAt (𝓡 3) x₀).target := J.2.1 x₀
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn (hS.continuousOn.mono hKt)
  obtain ⟨C₂, h2⟩ := hK.exists_bound_of_continuousOn
    ((hS.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.mono hKt)
  obtain ⟨C₃, h3⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKt)
  obtain ⟨C₄, h4⟩ := hK.exists_bound_of_continuousOn
    ((hF.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.mono hKt)
  obtain ⟨C₅, hC₅, h5, h6⟩ := exists_forall_norm_sum_le hO
    (fun i => continuousOn_chartCommutator (x₀ := x₀) J.2 (hB i)) hK hKt
  obtain ⟨r₁, hr₁, h7⟩ := exists_forall_norm_sub_sub_fderiv_le hO hF hK hKt one_pos
  obtain ⟨r₂, hr₂, h8⟩ := hK.exists_cthickening_subset_open hO hKt
  set C := max 1 (max (max C₁ C₂) (max C₃ (max (C₄ + 1) C₅)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC {c : ℝ} (h : c ≤ max (max C₁ C₂) (max C₃ (max (C₄ + 1) C₅))) : c ≤ C :=
    h.trans (le_max_right _ _)
  refine ⟨cthickening r₂ K, C, hK.cthickening, h8, hC1, fun y hy => ⟨(h1 y hy).trans (hC ?_),
    (h2 y hy).trans (hC ?_), (h3 y hy).trans (hC ?_), fun ξ => (h5 y hy ξ).trans
      (mul_le_mul_of_nonneg_right (hC ?_) (norm_nonneg _))⟩, fun ε hε => ?_⟩
  · simp
  · simp
  · simp
  · simp
  obtain ⟨r₃, hr₃, h9⟩ := exists_forall_structureInChart_sub_le hα J hK hKt hε
  obtain ⟨r₄, hr₄, h10⟩ := h6 ε hε
  refine ⟨min (min r₁ r₂) (min r₃ r₄), by positivity, ?_⟩
  filter_upwards [h9] with J' hJ' y hy a ha b hb
  rw [mem_ball, lt_min_iff, lt_min_iff, lt_min_iff] at ha hb
  obtain ⟨h11, h12⟩ := hJ' y hy a ha.2.1 b hb.2.1
  refine ⟨mem_cthickening_of_dist_le b y _ _ hy hb.1.2.le, h11, h12, ?_, h10 y hy b hb.2.2⟩
  have h13 := (h7 y hy y (mem_ball_self hr₁) b hb.1.1).2
  have h14 := norm_add_le (F b - F y - fderiv ℝ F y (b - y)) (fderiv ℝ F y (b - y))
  rw [sub_add_cancel] at h14
  have h15 := ((fderiv ℝ F y).le_opNorm (b - y)).trans
    (mul_le_mul_of_nonneg_right (h4 y hy) (norm_nonneg _))
  have h16 := mul_le_mul_of_nonneg_right (show C₄ + 1 ≤ C from hC (by simp)) (norm_nonneg (b - y))
  linarith

end FarFloer.Taubes
