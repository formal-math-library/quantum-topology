/-
The equation of the curves near a curve with a transverse frame, in a chart.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.MovedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes

/-!
# The inequality in a chart

The inequality for two curves near a holomorphic curve with a transverse frame, with constants that
depend only on the bounds for the frame in a chart.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_forall_norm_variation_le`
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open GaugeAnalysis (curveDeriv_mul_I)
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {K : Set Space} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {q : ℕ}
  {B : Fin q → EndomorphismField (𝓡 3) M}

/-- The size of a motion of the curve in a chart. -/
theorem norm_motion_add_le {z : v.Domain}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {C N g : ℝ} (hg : 0 ≤ g)
    (he : IsBoundedAt x₀ v e C z)
    (he' : IsBoundedAt x₀ v (fun y => complexStructure α J (v.map y).2 (e y)) C z)
    (hτ : ∀ i, IsBoundedAt x₀ v (τ i) (C * g) z) {h : v.Domain → ℂ}
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) (κ : EuclideanSpace ℝ (Fin k)) (hN : 1 ≤ N)
    (hX : ‖chartVelocity x₀ v z (X z)‖ ≤ N) (hX' : ‖chartVelocity x₀ v z (I * X z)‖ ≤ N ^ 2)
    {D : ℂ →L[ℝ] ℝ × Space} (hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
      (chartSection x₀ v (motion α J v e τ h κ)) z D) :
    ‖chartSection x₀ v (motion α J v e τ h κ) z‖ + ‖D (X z)‖ + ‖D (I * X z)‖ ≤
      (2 + k) * C * (3 * N ^ 2) * (jetSize X h z + ‖κ‖ * g) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans he.norm_le
  obtain ⟨h1, D', hD', h2⟩ := exists_hasMFDerivAt_motion hg he he' hτ hh.hasMFDerivAt κ
  obtain rfl : D' = D := hasMFDerivAt_unique hD' hD
  have h3 := h2 (X z)
  have h4 := h2 (I * X z)
  set a := ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) (X z)‖
  set b := ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) (I * X z)‖
  set c := ‖h z‖ + g * ‖κ‖
  have hj : jetSize X h z + ‖κ‖ * g = c + a + b := by
    change ‖h z‖ + a + b + ‖κ‖ * g = ‖h z‖ + g * ‖κ‖ + a + b
    ring
  have hc : 0 ≤ c := by positivity
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hN2 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
  rw [hj]
  have h5 : 0 ≤ (2 + k) * C := by positivity
  have h6 : c + (a + c * ‖chartVelocity x₀ v z (X z)‖) +
      (b + c * ‖chartVelocity x₀ v z (I * X z)‖) ≤ 3 * N ^ 2 * (c + a + b) := by
    have h7 := mul_le_mul_of_nonneg_left (hX.trans hN2) hc
    have h8 := mul_le_mul_of_nonneg_left hX' hc
    have h9 := mul_nonneg (show 0 ≤ N ^ 2 - 1 by linarith) hc
    have h10 := mul_nonneg (show 0 ≤ N ^ 2 - 1 by linarith) (add_nonneg ha hb)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 h5
  linarith

private theorem mul_add_add_le {N ε ε₁ C s j y x θ b g : ℝ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hε : 0 ≤ ε₁)
    (h : ε₁ ≤ ε / (7000 * N ^ 8 * C)) (hs : s ≤ C * (j + y * g)) (ht : 0 ≤ j + y * g)
    (hx : 0 ≤ x * g) (hθ : 0 ≤ θ * g) :
    7000 * N ^ 8 * (ε₁ * (s + x * g) + θ * g + N * (b * g)) ≤
      ε * (j + (y + x) * g) + 7000 * N ^ 9 * (θ + b) * g := by
  have hP : 0 < 7000 * N ^ 8 := by positivity
  obtain ⟨P, hP'⟩ : ∃ P, P = 7000 * N ^ 8 := ⟨_, rfl⟩
  have h9 : 7000 * N ^ 9 = P * N := by rw [hP']; ring
  rw [h9]
  rw [← hP'] at h hP ⊢
  rw [le_div_iff₀ (by positivity)] at h
  have h1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hP.le hε)
  have h2 := mul_le_mul_of_nonneg_right h ht
  have h3 := mul_le_mul_of_nonneg_right h hx
  have h4 := mul_le_mul_of_nonneg_left hC (mul_nonneg (mul_nonneg hP.le hε) hx)
  have h5 := mul_le_mul_of_nonneg_left hN (mul_nonneg hP.le hθ)
  linarith

/-- **The inequality in a chart.** -/
theorem IsTransverseFrame.exists_forall_norm_variation_le (hα : IsContactForm o α)
    (hE : IsLocalAddition E) {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : ∀ i, IsSmoothAlong v (τ i) v.interior)
    (hB : ∀ i, IsStructureField α (B i)) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) (C : ℝ) :
    ∃ (K' : Set Space) (C' : ℝ), IsCompact K' ∧ K' ⊆ (extChartAt (𝓡 3) x₀).target ∧ 0 ≤ C' ∧
      ∀ ε > 0, ∃ δ > 0, ∃ U ∈ 𝓝 J, ∀ J' ∈ U, ∀ J'' ∈ U, ∀ (ξ : EuclideanSpace ℝ (Fin q)) (θ : ℝ),
        0 ≤ θ → (∀ y ∈ K', ‖chartEndomorphism J''.1 x₀ y - chartEndomorphism J'.1 x₀ y -
          ∑ i, ξ i • chartCommutator J.1 (B i) x₀ y‖ ≤ θ) →
        ∀ (g : v.Domain → ℝ) (h' h'' : v.Domain → ℂ) (κ' κ'' : EuclideanSpace ℝ (Fin k)) (b : ℝ),
          IsSmallFunction α J.1 v (δ • g) h' → ‖κ'‖ ≤ δ →
          IsSmallFunction α J.1 v (δ • g) h'' → ‖κ''‖ ≤ δ →
          IsNearlyHolomorphic α J'.1 (moved E v (motion α J.1 v e τ h' κ')) X (b • g) →
          IsNearlyHolomorphic α J''.1 (moved E v (motion α J.1 v e τ h'' κ'')) X (b • g) →
          ∀ z ∈ immersedPart v, 0 < g z → g z ≤ 1 → IsBoundedFrameAt α J.1 x₀ K v e X τ C (g z) z →
            0 ≤ b ∧ ‖surfaceOperator v X T (h'' - h') z +
              ∑ i, (κ'' - κ') i • sectionVariation α J.1 v e X (τ i) z +
              ∑ i, ξ i • structureVariation α J.1 v e X (B i) z‖ ≤
                ε * (jetSize X (h'' - h') z + (‖κ'' - κ'‖ + ‖ξ‖) * g z) + C' * (θ + b) * g z := by
  obtain ⟨K', C₁, hK', hK't, hC₁, h1, h2⟩ := exists_forall_structures_le hα J hB hK hKt
  obtain ⟨C₂, hC₂, h3⟩ := exists_forall_addition_le isOpen_additionDomain
    (contDiffOn_chartAddition (x₀ := x₀) (E := E)) hK (fun y hy => mem_additionDomain hE (hKt hy))
      fun y hy => fderiv_chartAddition hE hy.1.1
  obtain ⟨C₃, hC₃, h4, h5⟩ := exists_metricLength_le_chart hα J (hK.union hK')
    (union_subset hKt hK't)
  set Cf := max C 1
  set C₄ := 2 * C₁ * Cf
  set C₅ := (2 + k) * C₄ * (2 + C₃)
  set N := Cf + 2 * C₁ + C₂ + C₃ + C₄
  have hCf : 1 ≤ Cf := le_max_right _ _
  have hC₄ : 1 ≤ C₄ := by nlinarith
  have hN : 1 ≤ N := by linarith
  have hCN : Cf ≤ N := by linarith
  have hC₁N : 2 * C₁ ≤ N := by linarith
  have hC₁N' : C₁ ≤ N := by linarith
  have hC₂N : C₂ ≤ N := by linarith
  have hC₃N : C₃ ≤ N := by linarith
  refine ⟨K', 7000 * N ^ 9, hK', hK't, by positivity, fun ε hε => ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set C₆ := (2 + k) * C₄ * (3 * N ^ 2)
  have hC₆' : 1 ≤ C₆ := by
    have h6 : 1 ≤ N ^ 2 := one_le_pow₀ hN
    have h7 : 1 ≤ (2 + k) * C₄ := one_le_mul_of_one_le_of_one_le (by linarith) hC₄
    exact one_le_mul_of_one_le_of_one_le h7 (by linarith)
  have hC₆ : 0 < C₆ := one_pos.trans_le hC₆'
  have hC₅ : 0 < C₅ := by positivity
  set ε₁ := min (24 * N ^ 3)⁻¹ (ε / (7000 * N ^ 8 * C₆))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨r₁, hr₁, h6⟩ := h2 ε₁ hε₁
  obtain ⟨r₂, hr₂, h7⟩ := h3 ε₁ hε₁
  set r := min r₁ r₂
  have hr : 0 < r := by positivity
  set ε₂ := min ε₁ (r / 4)
  have hε₂ : 0 < ε₂ := by positivity
  refine ⟨ε₂ / C₅, by positivity, _, h6.and h5, fun J' hJ' J'' hJ'' ξ θ hθ hθ' g h' h'' κ' κ'' b
    hh' hκ' hh'' hκ'' hw' hw'' z hz hg hg1 hf => ?_⟩
  have hx := hf.mem_source
  have := hv.isCurve.2.1
  have hhz := hv.isCurve.2.2.2.2.2.1 z hz.1
  have hvz := (hv.isCurve.2.2.2.2.1.contMDiffAt (isOpen_punctured.mem_nhds hz.1)).mdifferentiableAt
    (by simp)
  have ho := (isOpen_immersedPart hα hv.isCurve).mem_nhds hz
  have hh'z := (hh'.contMDiffOn.contMDiffAt ho).mdifferentiableAt (by simp)
  have hh''z := (hh''.contMDiffOn.contMDiffAt ho).mdifferentiableAt (by simp)
  obtain ⟨k₁, k₂, k₃, k₄⟩ := h1 _ hf.mem
  have hC : C ≤ Cf := le_max_left _ _
  have hC₁₄ : Cf ≤ C₄ := by nlinarith
  have he := hf.isBoundedAt.mono (hC.trans hC₁₄)
  have he' : IsBoundedAt x₀ v (fun y => complexStructure α J.1 (v.map y).2 (e y)) C₄ z :=
    (hf.isBoundedAt.mono hC).complexStructure hvz hx (((contDiffOn_structureInChart hα J.2
      x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hKt hf.mem))).differentiableAt
        (by simp)) k₁ k₂
  have hτ' (i : Fin k) : IsBoundedAt x₀ v (τ i) (C₄ * g z) z :=
    (hf.isBoundedAt_family i).mono (mul_le_mul_of_nonneg_right (hC.trans hC₁₄) hg.le)
  have hm := h4 _ hx (Or.inl hf.mem)
  have hε₂' : (2 + k) * C₄ * (2 + C₃) * (ε₂ / C₅) ≤ ε₂ := (mul_div_cancel₀ ε₂ hC₅.ne').le
  have hδ : 0 ≤ ε₂ / C₅ := by positivity
  obtain ⟨n', D', hD', n₁'⟩ := exists_hasMFDerivAt_motion_le hg.le he he' hτ' hm hh' hz hh'z hδ
    hκ' hε₂' (zero_le_one.trans hC₃)
  obtain ⟨n'', D'', hD'', n₁''⟩ := exists_hasMFDerivAt_motion_le hg.le he he' hτ' hm hh'' hz hh''z
    hδ hκ'' hε₂' (zero_le_one.trans hC₃)
  have hN3 : 24 * N ^ 3 * ε₁ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have h₁₂ : ε₂ ≤ ε₁ := min_le_left _ _
  have hr₂' : ε₂ * g z < r / 2 := by
    have h8 : ε₂ ≤ r / 4 := min_le_right _ _
    linarith [mul_le_of_le_one_right hε₂.le hg1]
  have hεg := mul_le_mul_of_nonneg_right h₁₂ hg.le
  refine And.imp_right (fun h8 => h8.trans ?_) <| hf.norm_variation_le (K' := K') (N := N)
    (ε := ε₁) (r := r) hα hE hv hτ hB hz hg hg1 hKt hK't hN (hC.trans hCN) hε₁.le hN3 hθ ξ
    ⟨k₁.trans hC₁N', k₂.trans hC₁N', k₃.trans hC₁N',
      (k₄ ξ).trans (mul_le_mul_of_nonneg_right hC₁N' (norm_nonneg _))⟩
    (fun a ha b hb => ?_) (fun ξ₁ hξ₁ ξ₂ hξ₂ => ?_) hθ' (fun x hx hxK w => ⟨?_, ?_⟩) hh'z hh''z hD'
    hD'' (n'.trans hεg) (n''.trans hεg) (n'.trans_lt hr₂') (n''.trans_lt hr₂')
    (fun a => (n₁' a).trans (mul_le_mul_of_nonneg_right hεg (norm_nonneg _)))
    (fun a => (n₁'' a).trans (mul_le_mul_of_nonneg_right hεg (norm_nonneg _))) hw' hw''
  · obtain ⟨h8, h9, h10, h11, h12⟩ := hJ'.1 _ hf.mem a (ball_subset_ball (min_le_left _ _) ha) b
      (ball_subset_ball (min_le_left _ _) hb)
    refine ⟨h8, h9, h10, ?_, h12 ξ⟩
    refine (mul_le_mul_of_nonneg_left h11 zero_le_two).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC₁N (norm_nonneg _)
  · have hb : r / 2 ≤ r₂ := by linarith [min_le_right r₁ r₂]
    obtain ⟨h8, h9, h10⟩ := h7 _ hf.mem ξ₁ (ball_subset_ball hb hξ₁) ξ₂ (ball_subset_ball hb hξ₂)
    refine ⟨h8, h9, fun a b => (h10 a b).trans ?_⟩
    gcongr
  · exact (hJ'.2 x hx (Or.inr hxK) w).trans (mul_le_mul_of_nonneg_right hC₃N (Real.sqrt_nonneg _))
  · exact (hJ''.2 x hx (Or.inr hxK) w).trans (mul_le_mul_of_nonneg_right hC₃N (Real.sqrt_nonneg _))
  · have hX' : ‖chartVelocity x₀ v z (I * X z)‖ ≤ N ^ 2 := by
      have h8 : chartVelocity x₀ v z (I * X z) = structureInChart α J.1 x₀
          (extChartAt (𝓡 3) x₀ (v.map z).2) (chartVelocity x₀ v z (X z)) :=
        ((chartStructure_lineChange hx _ _).trans
          (congrArg _ (curveDeriv_mul_I hα J.2 hhz (X z)).symm)).symm
      rw [h8, sq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (k₁.trans hC₁N')
        (hf.norm_chartVelocity_le.trans (hC.trans hCN)) (norm_nonneg _) (zero_le_one.trans hN))
    have h9 := norm_motion_add_le hg.le he he' hτ' (hh''z.sub hh'z) (κ'' - κ') hN
      (hf.norm_chartVelocity_le.trans (hC.trans hCN)) hX' ((hD''.sub hD').congr_of_eventuallyEq
        (.of_forall fun y => chartSection_motion_sub y))
    have hj : 0 ≤ jetSize X (h'' - h') z := by unfold jetSize; positivity
    exact mul_add_add_le hN hC₆' hε₁.le (min_le_right _ _) h9 (by positivity)
      (mul_nonneg (norm_nonneg ξ) hg.le) (mul_nonneg hθ hg.le)

end FarFloer.Taubes
