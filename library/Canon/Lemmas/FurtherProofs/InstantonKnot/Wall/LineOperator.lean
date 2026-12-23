/-
Forms with values in a line bundle of constant curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Regularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.QuarterTurns

/-!
# Forms with values in a line bundle of constant curvature

The deformation operator `(d*, d⁺)` acts on the one-forms with values in a line bundle of constant
curvature over the product of a surface and a plane.  The formula of Weitzenböck and the lower bound
of the Laplacian determine its kernel and bound its adjoint from below.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.neg_integral_inner_divergence_le`: the lower bound of
  the Laplacian.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.integral_le`: the two together.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.integral_le_forms`: one-forms.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.integral_le_values`: the adjoint.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The lower bound of the Laplacian**: for a parallel linear map `A` of the one-forms of norm at
most one. -/
theorem MetricBundle.neg_integral_inner_divergence_le {n : ℕ} {T : MetricFrame I M n} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : MetricBundle T W}
    {A : (PiLp 2 fun _ : Fin n => W) →ₗ[ℝ] PiLp 2 fun _ : Fin n => W}
    (hA : IsParallel G.forms G.forms A) (h1 : ∀ a, ‖A a‖ ≤ ‖a‖) {u : M → W} (hu : G.IsSmooth u)
    (hc : HasCompactSupport u) :
    -∫ x, ⟪u x, G.divergence (fun y => A (G.gradient u y)) x⟫ ∂T.volume ≤
      ∫ x, ‖G.gradient u x‖ ^ 2 ∂T.volume := by
  have hg := isSmooth_gradient hu
  have hi {a : M → PiLp 2 fun _ : Fin n => W} (ha : G.forms.IsSmooth a) :
      Integrable (fun x => ⟪G.gradient u x, a x⟫) T.volume :=
    (hg.contMDiff_inner ha).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by
        rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  rw [G.integral_inner_divergence hu (hA.isSmooth hg) (.inl hc), neg_neg]
  simp only [← real_inner_self_eq_norm_sq]
  refine integral_mono (hi (hA.isSmooth hg)) (hi hg) fun x => (real_inner_le_norm _ _).trans ?_
  rw [real_inner_self_eq_norm_mul_norm]
  exact mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg _)

variable {T : MetricFrame I M 4} {κ : ℝ}

open MetricBundle in
/-- **The lower bound of an operator of Dirac type** on the product of a surface and a plane, for a
bundle with the curvature `X` on the surface and `Y` on the plane. -/
theorem IsParallelSymbol.integral_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] {G : MetricBundle T W} {G' : MetricBundle T W'}
    {γ : Fin 4 → W →L[ℝ] W'} (h : IsParallelSymbol G G' γ) (hγ : PropertyP.IsDiracSymbol γ)
    (hT : T.IsSurfaceTimesPlane κ) {L L' : W →ₗ[ℝ] W} (hL : IsParallel G G L)
    (hL' : IsParallel G G L') (h1 : ∀ p, ‖L p‖ ≤ ‖p‖) (h1' : ∀ p, ‖L' p‖ ≤ ‖p‖) {X Y : W →ₗ[ℝ] W}
    (hR : ∀ i j x p, G.curvatureMap i j x p =
      planeForm 0 1 i j • X p + planeForm 2 3 i j • Y p) {q : W → ℝ}
    (hq : ∀ p, q p ≤ ⟪p, L (X p) + L' (Y p)⟫ - ⟪γ 0 p, γ 1 (X p)⟫ - ⟪γ 2 p, γ 3 (Y p)⟫)
    {u : M → W} (hu : G.IsSmooth u) (hc : HasCompactSupport u) :
    ∫ x, q (u x) ∂T.volume ≤ ∫ x, ‖∑ i, γ i (G.deriv i u x)‖ ^ 2 ∂T.volume := by
  by_cases hq' : Integrable (fun x => q (u x)) T.volume
  swap
  · rw [integral_undef hq']
    exact integral_nonneg fun _ => sq_nonneg _
  have hm := hu.memLp 2 hc
  have hi (B : W →L[ℝ] W) : Integrable (fun x => ⟪u x, B (u x)⟫) T.volume :=
    integrable_inner_of_memLp hm (B.comp_memLp' hm)
  have hA := hT.isParallel_quarterTurns hL hL'
  set B : W →L[ℝ] W := (L ∘ₗ X + L' ∘ₗ Y).toContinuousLinearMap
  set C : W →L[ℝ] W := ContinuousLinearMap.adjoint (γ 0) ∘L γ 1 ∘L X.toContinuousLinearMap +
    ContinuousLinearMap.adjoint (γ 2) ∘L γ 3 ∘L Y.toContinuousLinearMap
  have hB (x : M) : G.divergence (fun y => quarterTurns L L' (G.gradient u y)) x = -B (u x) := by
    have h2 : X (u x) = G.extDeriv (G.gradient u) 0 1 x := by
      simp [G.extDeriv_gradient (hu.isSmoothAt x), hR, planeForm]
    have h3 : Y (u x) = G.extDeriv (G.gradient u) 2 3 x := by
      simp [G.extDeriv_gradient (hu.isSmoothAt x), hR, planeForm]
    simp only [divergence, hA.deriv ((isSmooth_gradient hu).isDiffAt x)]
    simp [B, h2, h3, extDeriv, Fin.sum_univ_four, quarterTurns]
    abel
  have hC (x : M) : ⟪u x, ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (G.extDeriv (G.gradient u) j i x))⟫ = 2 * ⟪u x, C (u x)⟫ := by
    have h2 := hγ.inner_add_inner 0 1 (u x) (X (u x))
    have h3 := hγ.inner_add_inner 2 3 (u x) (Y (u x))
    simp [C, G.extDeriv_gradient (hu.isSmoothAt x), hR, planeForm, Fin.sum_univ_four,
      inner_add_right, ContinuousLinearMap.adjoint_inner_right, Matrix.single_apply] at h2 h3 ⊢
    linarith
  have h2 := neg_integral_inner_divergence_le hA (norm_quarterTurns_le h1 h1') hu hc
  have h3 := integral_mono hq' ((hi B).sub (hi C)) fun x =>
    (hq (u x)).trans_eq (by
      simp [B, C, inner_add_right, ContinuousLinearMap.adjoint_inner_right, sub_sub])
  rw [integral_sub' (hi B) (hi C)] at h3
  simp only [hB, inner_neg_right, integral_neg] at h2
  rw [h.integral_norm_sq hγ hu hc]
  simp only [hC, integral_const_mul]
  linarith

namespace MetricBundle.HasConstantCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {n : V →ₗ[ℝ] V} {c₁ c₂ : ℝ} (hF : F.HasConstantCurvature n c₁ c₂)
  (hT : T.IsSurfaceTimesPlane κ) {u : M → PiLp 2 fun _ : Fin 4 => V}
include hF hT

/-- **The operator `(d*, d⁺)` on one-forms with values in a line bundle.** -/
theorem integral_le_forms (hc : 0 ≤ c₁ + c₂) (hu : F.forms.IsSmooth u)
    (hu' : HasCompactSupport u) :
    ∫ x, ((κ - c₁) * (‖u x 0‖ ^ 2 + ‖u x 1‖ ^ 2) + (c₁ + c₂) * ‖u x 2 + n (u x 3)‖ ^ 2) ∂T.volume ≤
      ∫ x, ‖∑ k, valueSymbol V k (F.forms.deriv k u x)‖ ^ 2 ∂T.volume := by
  have h0 : IsParallel F F (0 : V →ₗ[ℝ] V) := ⟨by simp, by simp⟩
  have hL := (hT.isParallel_quarterTurns h0 ⟨by simp, by simp⟩).comp
    (hT.isParallel_quarterTurns h0 hF.isParallel) (L' := quarterTurns 0 .id)
  refine F.isParallelSymbol_valueSymbol.integral_le isDiracSymbol_valueSymbol hT hL
    hF.isParallel.forms (fun p => ?_) (fun p => ?_) (X := c₁ • mapForm 4 n - κ • quarterTurns .id 0)
    (Y := -(c₂ • mapForm 4 n)) (fun i j x p => ?_) (fun p => ?_) hu hu'
    (q := fun p => (κ - c₁) * (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2) + (c₁ + c₂) * ‖p 2 + n (p 3)‖ ^ 2)
  · exact (norm_quarterTurns_le (by simp) (by simp) _).trans
      (norm_quarterTurns_le (by simp) (fun p => (hF.norm_apply p).le) p)
  · simp [PiLp.norm_eq_of_L2, hF.norm_apply]
  · simpa [sub_eq_add_neg] using hF.forms_curvatureMap hT i j x p
  · have h1 := (real_inner_comm _ _).trans (hF.inner_apply (p 0) (p 1))
    have h2 := (real_inner_comm _ _).trans (hF.inner_apply (p 2) (p 3))
    have h3 := mul_nonneg hc (sq_nonneg ‖p 0 - n (p 1)‖)
    rw [norm_sub_sq_real, hF.norm_apply] at h3
    simp only [PiLp.inner_apply, norm_add_sq_real, hF.norm_apply]
    simp [Fin.sum_univ_four, quarterTurns, valueSymbol_apply, symbolMatrix, hF.apply_apply,
      inner_add_right, inner_sub_right, real_inner_smul_right, h1, h2]
    linarith

/-- **The adjoint operator** is bounded below. -/
theorem integral_le_values (hκ : 0 ≤ κ) (hc : c₁ ≤ c₂) (hu : F.values.IsSmooth u)
    (hu' : HasCompactSupport u) : c₁ * ∫ x, ‖u x‖ ^ 2 ∂T.volume ≤
      ∫ x, ‖∑ k, ContinuousLinearMap.adjoint (valueSymbol V k) (F.values.deriv k u x)‖ ^ 2
        ∂T.volume := by
  have h := F.isParallelSymbol_valueSymbol.adjoint.integral_le isDiracSymbol_valueSymbol.adjoint hT
    (L := 0) ⟨by simp, by simp⟩ hF.isParallel.values (by simp) (fun p => ?_)
    (X := c₁ • mapForm 4 n - κ • quarterTurns 0 .id) (Y := -(c₂ • mapForm 4 n))
    (fun i j x p => ?_) (fun p => ?_) hu hu' (q := fun p => c₁ * ‖p‖ ^ 2)
  · rw [← integral_const_mul]
    simpa using h
  · simp [PiLp.norm_eq_of_L2, hF.norm_apply]
  · simpa [sub_eq_add_neg] using hF.values_curvatureMap hT i j x p
  · have h1 := (real_inner_comm _ _).trans (hF.inner_apply (p 0) (p 1))
    have h2 := (real_inner_comm _ _).trans (hF.inner_apply (p 2) (p 3))
    have h3 := mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖p 0 - n (p 1)‖)
    have h4 := mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖p 2 + n (p 3)‖)
    have h5 := mul_nonneg hκ (add_nonneg (sq_nonneg ‖p 2‖) (sq_nonneg ‖p 3‖))
    rw [norm_sub_sq_real, hF.norm_apply] at h3
    rw [norm_add_sq_real, hF.norm_apply] at h4
    have h6 (i : Fin 4) (hi : i ≠ 0) :
        ContinuousLinearMap.adjoint (valueSymbol V i) = -valueSymbol V i := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact adjoint_valueSymbol_succ j
    simp only [h6 1 (by decide), h6 2 (by decide), h6 3 (by decide), valueSymbol_zero,
      ContinuousLinearMap.adjoint_id, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_four, quarterTurns, valueSymbol_apply, symbolMatrix, hF.apply_apply,
      inner_add_right, inner_sub_right, real_inner_smul_right, h1, h2]
    linarith

end MetricBundle.HasConstantCurvature

end FurtherProofs.InstantonKnot
