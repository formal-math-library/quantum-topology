/-
The small zeros of the equation with gauge fixing near a solution are solutions, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SmoothZeros

/-!
# Small zeros near a solution over orbifolds

Near a solution with a gap the small zeros of the equation with gauge fixing are sums of the
solution and of smooth forms.  These sums are solutions.

## Main result

* `FurtherProofs.Orbifold.Problem.IsSliceMap.eventually_exists_isSolution`: the solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm zeroRadius zeroRadius_pos)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Problem.IsSliceMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] {P : Problem F.theory Λ Φ}
  {Q : Λ → Perturbation F} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {l₀ : Λ} {A : M → FormSpace} {K : Set M} {C D : ℝ≥0}
  {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
include W

/-- **Small zeros are solutions** near a solution with a gap. -/
theorem eventually_exists_isSolution [J.Boundaryless] [T2Space M] (hΨ : P.IsSliceMap (l₀, A) Ψ)
    (hQ : ∀ l, (Q l).toFun = P.term l) (hG : MetricFrame.IsSmoothFamily P.metric) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1) (hz : P.IsSolution (l₀, A)) (hC : F.HasGap A C)
    (hD : ∀ᶠ l in 𝓝 l₀, (Q l).majorant.bound ≤ D) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∃ w, F.imaginaryForms.IsJet x.2.1 w ∧
      P.IsSolution (l₀ + x.1, A + fun p => toForm (w p)) ∧
        F.theory.fixing (P.metric l₀) A (fun p => toForm (w p)) = 0 := by
  have hA : F.theory.IsField A := hz.isField
  have hτ := W.isEndSystem
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  have hS := F.imaginaryForms.isEmbedded hS
  have hL (x : M) : ‖F.theory.equation (P.metric l₀) A x‖ ≤ (Q l₀).bound := by
    have h2 : F.theory.equation (P.metric l₀) A x = -(Q l₀).toFun A x := by
      rw [hQ]
      exact eq_neg_of_add_eq_zero_left (congrFun hz.equation_eq_zero x)
    rw [h2, norm_neg]
    exact NNReal.coe_le_coe.2 (enorm_le_coe.1 ((Q l₀).enorm_le x hA.1))
  obtain ⟨C', hC'⟩ := QuaternionBundle.exists_isSliceBound hK (h1 l₀) hA hR hS hC hL
  obtain ⟨C'', hC''⟩ := hC'.exists_eventually_stretch hG hK h1 l₀ hA.1
  obtain ⟨B, hB⟩ := MetricBundle.exists_eventually_isJetField_forms hG hK h1 l₀ F.toMetricBundle
  set N := max C'' (B * (D * (B * B)))
  have hN : 0 < zeroRadius N := zeroRadius_pos N
  have hl : Tendsto (fun x : Λ × F.imaginaryForms.jets => l₀ + x.1) (𝓝 0) (𝓝 l₀) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h2 : ∀ᶠ x : Λ × F.imaginaryForms.jets in 𝓝 0,
      B * eLpNorm (P.equation (l₀ + x.1, A)) 2 T.volume ≤ zeroRadius N := by
    have h3 : Tendsto (fun x : Λ × F.imaginaryForms.jets => B * ‖(Ψ (x.1, 0)).1‖ₑ) (𝓝 0) (𝓝 0) := by
      have h4 : Continuous fun x : Λ × F.imaginaryForms.jets => ‖(Ψ (x.1, 0)).1‖ₑ :=
        (continuous_fst.comp (hΨ.continuous.comp (by fun_prop))).enorm
      refine ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp h4).tendsto' _ _
        ((congrArg (fun y : Lp (ImaginaryForm 4) 2 T.volume × Φ => B * ‖y.1‖ₑ)
          (hΨ.apply_zero hz)).trans ?_)
      rw [Prod.fst_zero, enorm_zero, mul_zero]
    filter_upwards [h3.eventually_le_const (ENNReal.coe_pos.2 hN)] with x hx
    refine (mul_le_mul_right ?_ _).trans hx
    have h5 := hΨ.eLpNorm_equation_le hQ hA.1 x.1 (J := 0) (w := 0) .zero
    rwa [show (A + fun x => toForm ((0 : M → ImaginaryForm 4) x)) = A from
      (congrArg (A + ·) (funext fun x => map_zero toForm)).trans (add_zero _)] at h5
  have h3 : ∀ᶠ x : Λ × F.imaginaryForms.jets in 𝓝 0, 4 * (B : ℝ) ^ 2 * ‖x.2‖ < zeroRadius N := by
    have h4 : Continuous fun x : Λ × F.imaginaryForms.jets => 4 * (B : ℝ) ^ 2 * ‖x.2‖ := by fun_prop
    exact (h4.tendsto' 0 0 (by simp)).eventually_lt_const hN
  filter_upwards [h2, h3, hl.eventually (hC''.and (hB.and hD))] with x h4 h5 ⟨h6, ⟨hY, hZ⟩, h7⟩ h0
  exact hΨ.exists_isSolution hA (hQ _) hK (h1 _) (h1 _) hτ
    (F' := fun k => (W.toEnd k).bundle.toMetricBundle) (fun k => (W.toEnd k).isIdentification) hY hZ
    (h6.mono (le_max_left _ _)) (Q (l₀ + x.1)).intertwinesUpTo
    (le_trans (by gcongr) (le_max_right C'' (B * (D * (B * B))))) h4 hS h5.le h0

end FurtherProofs.Orbifold.Problem.IsSliceMap
