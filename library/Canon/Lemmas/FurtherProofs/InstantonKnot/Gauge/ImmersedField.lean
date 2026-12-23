/-
Vector fields which are given by their images under an immersion.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt

/-!
# Vector fields with bounded derivatives

The derivative of an immersion carries a vector field to a field of vectors in the ambient space.
If these vectors are given by a function on the ambient space with bounded derivatives, then the
field has bounded covariant derivatives.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_le_of_immersion`: the bounds.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Vectors are bounded by their products with vectors which span. -/
private theorem exists_norm_le_sum_inner {M : Type*} [TopologicalSpace M] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {g : ι → M → V} {x : M} (hg : ∀ j, ContinuousAt (g j) x)
    (h : ∀ q, (∀ j, ⟪q, g j x⟫ = 0) → q = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, ∀ q, ‖q‖ ≤ K * ∑ j, |⟪q, g j y⟫| := by
  obtain ⟨K, hK, hL⟩ := LinearMap.exists_antilipschitzWith
    (LinearMap.pi fun j => (innerSL ℝ (g j x)).toLinearMap) (LinearMap.ker_eq_bot'.2 fun q hq =>
      h q fun j => (real_inner_comm _ _).trans (congrFun hq j))
  have h1 (q : V) : ‖q‖ ≤ K * ∑ j, |⟪q, g j x⟫| := by
    have h2 := hL.le_mul_dist q 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun j => ?_
    refine (congrArg abs (real_inner_comm _ _)).trans_le
      (Finset.single_le_sum (f := fun j => |⟪q, g j x⟫|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))
  have h2 : Tendsto (fun y => K * ∑ j, ‖g j x - g j y‖) (𝓝 x) (𝓝 0) := by
    have h3 : ContinuousAt (fun y => K * ∑ j, ‖g j x - g j y‖) x :=
      continuousAt_const.mul (tendsto_finsetSum _ fun j _ => (continuousAt_const.sub (hg j)).norm)
    simpa [ContinuousAt] using h3
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy q
  have h3 : K * ∑ j, |⟪q, g j x⟫| ≤ K * ∑ j, |⟪q, g j y⟫| + (K * ∑ j, ‖g j x - g j y‖) * ‖q‖ := by
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) K.2
    have h4 : ⟪q, g j x⟫ = ⟪q, g j y⟫ + ⟪q, g j x - g j y⟫ := by rw [inner_sub_right]; ring
    rw [h4]
    refine (abs_add_le _ _).trans (add_le_add_right ((abs_real_inner_le_norm _ _).trans_eq
      (mul_comm _ _)) _)
  nlinarith [h1 q, norm_nonneg q]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : M → Z}

open MetricBundle

/-- The derivatives along the frame of a map to a vector space. -/
theorem frameDeriv_postcomp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {β : Z → W}
    {y : M} (hβ : DifferentiableAt ℝ β (F y)) (hF : MDifferentiableAt I 𝓘(ℝ, Z) F y) {ι : Type*}
    (s : ι → (y : M) → TangentSpace I y) (i : ι) :
    frameDeriv s i (β ∘ F) y = fderiv ℝ β (F y) (frameDeriv s i F y) :=
  congrArg (fun L : TangentSpace I y →L[ℝ] W => L (s i y))
    (hβ.hasFDerivAt.hasMFDerivAt.comp y hF.hasMFDerivAt).mfderiv

variable [IsManifold I ∞ M]

private theorem eventually_mdifferentiableAt (hF : ContMDiffAt I 𝓘(ℝ, Z) ∞ F x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, Z) F y := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
    (hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))).mono fun y hy => hy.mdifferentiableAt one_ne_zero

variable [CompleteSpace E] [FiniteDimensional ℝ Z] {n : ℕ} {T : MetricFrame I M n}

/-- The derivatives of a smooth map along the frame are bounded near each point. -/
private theorem exists_norm_frameDeriv_le (hF : ContMDiffAt I 𝓘(ℝ, Z) ∞ F x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 x, ∀ i, ‖frameDeriv T.frame i F y‖ ≤ B := by
  let l (j : Fin (finrank ℝ Z)) : Z →L[ℝ] ℝ := ((finBasis ℝ Z).coord j).toContinuousLinearMap
  let s (j : Fin (finrank ℝ Z)) := (trivial T ℝ).gradient (l j ∘ F)
  have hs (j) : (trivial T ℝ).forms.IsSmoothAt (s j) x :=
    IsSmoothAt.gradient (isSmoothAt_trivial.2 ((l j).contMDiff.contMDiffAt.comp x hF))
  refine ⟨∑ j, (‖s j x‖ + 1) * ‖finBasis ℝ Z j‖, by positivity, ?_⟩
  filter_upwards [eventually_all.2 fun j => (hs j).continuousAt_norm.eventually_lt_const
    (lt_add_one _), eventually_mdifferentiableAt hF] with y hy hyF i
  rw [← (finBasis ℝ Z).sum_repr (frameDeriv T.frame i F y)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  gcongr
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le (s j y) i).trans (hy j).le)
  rw [gradient_apply, deriv_trivial, frameDeriv_postcomp (l j).differentiableAt hyF, (l j).fderiv]
  rfl

variable {β : Z → Z} {c : M → PiLp 2 fun _ : Fin n => ℝ} {D : Set M} {C : ℝ}

/-- **Vector fields with bounded derivatives.**  The derivative of the immersion `F` carries the
field `c` to `β`, which is bounded with its derivative. -/
theorem exists_norm_le_of_immersion (hF : ContMDiffAt I 𝓘(ℝ, Z) ∞ F x)
    (hFx : Function.Injective (mfderiv I 𝓘(ℝ, Z) F x))
    (h : ∀ᶠ y in 𝓝 x, y ∈ D → (trivial T ℝ).forms.IsDiffAt c y ∧
      (∀ᶠ z in 𝓝 y, ∑ i, c z i • frameDeriv T.frame i F z = β (F z)) ∧ ‖β (F y)‖ ≤ C ∧
        DifferentiableAt ℝ β (F y) ∧ ‖fderiv ℝ β (F y)‖ ≤ C) :
    ∃ C' : ℝ, ∀ᶠ y in 𝓝 x, y ∈ D → ‖c y‖ ≤ C' ∧ ∀ i, ‖(trivial T ℝ).forms.deriv i c y‖ ≤ C' := by
  let l (j : Fin (finrank ℝ Z)) : Z →L[ℝ] ℝ := ((finBasis ℝ Z).coord j).toContinuousLinearMap
  let s (j : Fin (finrank ℝ Z)) := (trivial T ℝ).gradient (l j ∘ F)
  have hs (j) : (trivial T ℝ).forms.IsSmoothAt (s j) x :=
    IsSmoothAt.gradient (isSmoothAt_trivial.2 ((l j).contMDiff.contMDiffAt.comp x hF))
  have hFd := eventually_mdifferentiableAt hF
  have hl {y : M} (hy : MDifferentiableAt I 𝓘(ℝ, Z) F y) (j) {ι : Type _}
      (e : ι → (y : M) → TangentSpace I y) (i) :
      frameDeriv e i (l j ∘ F) y = l j (frameDeriv e i F y) := by
    rw [frameDeriv_postcomp (l j).differentiableAt hy, (l j).fderiv]
  have hsl {y : M} (hy : MDifferentiableAt I 𝓘(ℝ, Z) F y) (q : PiLp 2 fun _ : Fin n => ℝ) (j) :
      ⟪q, s j y⟫ = l j (∑ i, q i • frameDeriv T.frame i F y) := by
    simp only [s, PiLp.inner_apply, gradient_apply, deriv_trivial, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (q i * ·) (hl hy j _ i))
  set k := T.index x
  have hk : x ∈ T.source k := T.mem_source_index x
  obtain ⟨K, hK, hK'⟩ := exists_norm_le_sum_inner (x := x)
    (g := fun j => (trivial T ℝ).forms.read k (s j))
    (fun j => ContMDiffAt.continuousAt (hs j)) fun q hq => by
      have h1 : ∑ i, q i • frameDeriv (T.gauge k) i F x = 0 := by
        refine (finBasis ℝ Z).ext_elem fun j => ?_
        rw [map_zero, Finsupp.zero_apply]
        refine Eq.trans ?_ (hq j)
        change l j _ = _
        rw [map_sum, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : (trivial T ℝ).forms.read k (s j) x i = l j (frameDeriv (T.gauge k) i F x) := by
          rw [forms_read_gradient hk (isDiffAt_trivial.2 ((l j).mdifferentiableAt.comp x
            hFd.self_of_nhds)) i, gaugeForm_apply]
          simp only [trivial_form, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
          exact hl hFd.self_of_nhds j _ i
        rw [h2, map_smul]
        exact mul_comm _ _
      have h2 : mfderiv I 𝓘(ℝ, Z) F x (∑ i, q i • T.gauge k i x) = 0 :=
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)).trans h1
      exact PiLp.ext (Fintype.linearIndependent_iff.1
        ((T.isLocalFrameOn_gauge k).linearIndependent hk) q (hFx (h2.trans (map_zero _).symm)))
  obtain ⟨B, hB⟩ : ∃ B : Fin (finrank ℝ Z) → ℝ, ∀ᶠ y in 𝓝 x, ∀ j i,
      ‖(trivial T ℝ).forms.deriv i (s j) y‖ ≤ B j := by
    refine ⟨fun j => ‖(trivial T ℝ).forms.gradient (s j) x‖ + 1, eventually_all.2 fun j => ?_⟩
    filter_upwards [(hs j).gradient.continuousAt_norm.eventually_lt_const (lt_add_one _)]
      with y hy i using (PiLp.norm_apply_le _ i).trans hy.le
  obtain ⟨A, hA, hA'⟩ := exists_norm_frameDeriv_le (T := T) hF
  set C₁ := K * ∑ j, ‖l j‖ * C
  refine ⟨max C₁ (K * ∑ j, (‖l j‖ * (C * A) + C₁ * B j)), ?_⟩
  filter_upwards [h, hK', hB, hA', hFd.eventually_nhds, (T.isOpen_source k).mem_nhds hk,
    eventually_all.2 fun j => (hs j).eventually_isDiffAt] with y hy hyK hyB hyA hyF hyk hys hyD
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy hyD
  have h6 (q : PiLp 2 fun _ : Fin n => ℝ) : ‖q‖ ≤ K * ∑ j, |⟪q, s j y⟫| := by
    simpa [MetricBundle.read] using hyK ((trivial T ℝ).forms.turn k y q)
  have h7 (j) : (fun z => ⟪c z, s j z⟫) =ᶠ[𝓝 y] (l j ∘ β) ∘ F := by
    filter_upwards [h2, hyF] with z hz hzF
    rw [hsl hzF, hz]
    rfl
  have h8 : ‖c y‖ ≤ C₁ := by
    refine (h6 _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hK)
    exact (congrArg abs (h7 j).self_of_nhds).trans_le ((l j).le_opNorm_of_le h3)
  refine ⟨h8.trans (le_max_left _ _), fun i => le_trans ?_ (le_max_right _ _)⟩
  refine (h6 _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hK)
  have h9 := frameDeriv_inner (i := i) h1 (hys j)
  have h10 : frameDeriv T.frame i (fun z => ⟪c z, s j z⟫) y =
      l j (fderiv ℝ β (F y) (frameDeriv T.frame i F y)) := by
    refine (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.frame i y)) (h7 j).mfderiv_eq).trans
      ((frameDeriv_postcomp ((l j).differentiableAt.comp _ h4) hyF.self_of_nhds _ i).trans ?_)
    rw [fderiv_comp _ (l j).differentiableAt h4, (l j).fderiv]
    rfl
  rw [eq_sub_of_add_eq h9.symm, h10]
  refine (abs_sub _ _).trans (add_le_add ((l j).le_opNorm_of_le ?_) ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h5 (hyA i) (norm_nonneg _) ((norm_nonneg _).trans h5))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h8 (hyB j i) (norm_nonneg _)
      ((norm_nonneg _).trans h8))

end FurtherProofs.InstantonKnot
