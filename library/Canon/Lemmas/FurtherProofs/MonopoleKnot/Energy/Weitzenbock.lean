/-
The formula of Weitzenböck for pairs, integrated over a compact part.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SmoothEquation

/-!
# The spinors of monopoles on compact parts

The formula of Weitzenböck for the product of a cut-off function and the spinor of a pair bounds the
integral of its covariant derivative.  So it bounds the integral of the fourth power of the length of
the spinor by that of the left side of the Seiberg-Witten equations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.integral_norm_gradient_smul_le`: the formula.
* `FurtherProofs.MonopoleKnot.SpincBundle.integral_norm_spinor_pow_four_le`: the spinor.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The Clifford multiplication with a vector is a multiple of an isometry. -/
theorem norm_clifford (v : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) : ‖clifford v p‖ = ‖v‖ * ‖p‖ := by
  have h := inner_clifford_add_inner v v p p
  simp only [real_inner_self_eq_norm_sq] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}

namespace SpincBundle

variable (S : SpincBundle T) {χ : M → ℝ} {u : M → PairSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The curvature term in the formula of Weitzenböck is a smooth section. -/
private theorem isSmooth_curvatureTerm {f : M → ℍ[ℝ]} (hf : S.plus.IsSmooth f) :
    S.plus.IsSmooth fun x => ∑ i, ContinuousLinearMap.adjoint (cliffordSymbol i)
      (∑ j, cliffordSymbol j (S.plus.extDeriv (S.plus.gradient f) i j x)) := by
  have h := S.isParallelSymbol_cliffordSymbol
  have h1 := (isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hf)
  have h2 := (((isParallelSymbol_iff.1 h.adjoint).isSmooth
    (MetricBundle.isSmooth_gradient h1)).neg.sub (MetricBundle.isSmooth_iff.2 fun x =>
      isSmoothAt_laplacian (hf.isSmoothAt x))).const_smul 2
  refine (congrArg S.plus.IsSmooth (funext fun x => ?_)).mp h2
  have h3 := sum_adjoint_deriv h isDiracSymbol_cliffordSymbol (hf.isSmoothAt x)
  have h4 : -symbolMap (fun i => -ContinuousLinearMap.adjoint (cliffordSymbol i))
      (S.minus.gradient (fun y => symbolMap cliffordSymbol (S.plus.gradient f y)) x) =
        ∑ i, ContinuousLinearMap.adjoint (cliffordSymbol i) (S.minus.deriv i
          (fun y => ∑ j, cliffordSymbol j (S.plus.deriv j f y)) x) := by
    simp
  simp only [ContinuousLinearMap.coe_coe, h4, h3, add_sub_cancel_left, smul_smul, map_sum,
    MetricBundle.extDeriv_gradient (hf.isSmoothAt x)]
  norm_num

/-- **The formula of Weitzenböck** for the product of the spinor of a pair and a function with
compact support. -/
theorem integral_norm_gradient_smul_le (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ)
    {C : ℝ} (hC : ∀ x ∈ tsupport χ, ∀ i j p, ‖S.plus.curvatureMap i j x p‖ ≤ C * ‖p‖)
    (hu : S.pairs.IsSmooth u) :
    ∫ x, ‖(S.twist (MetricBundle.isSmooth_prod.1 hu).1).plus.gradient
        (fun y => χ y • (u y).snd) x‖ ^ 2 ∂T.volume ≤
      ∫ x, (2 * (χ x ^ 2 * ‖(S.equation u x).snd‖ ^ 2) +
        2 * (‖(MetricBundle.trivial T ℝ).gradient χ x‖ ^ 2 * ‖(u x).snd‖ ^ 2) +
          χ x ^ 2 * ((32 * C + 2 * ‖(S.equation u x).fst‖) * ‖(u x).snd‖ ^ 2 -
            ‖(u x).snd‖ ^ 4) / 2) ∂T.volume := by
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hu
  set S' := S.twist ha with hS'
  set φ : M → ℍ[ℝ] := fun x => (u x).snd
  set f : M → ℍ[ℝ] := fun x => χ x • φ x
  have hφ' : S'.plus.IsSmooth φ := hφ
  have hf : S'.plus.IsSmooth f := hφ'.smul hχ
  have hcf : HasCompactSupport f := hc.mono fun x hx h => hx (by simp [f, h])
  have h1 := S'.isParallelSymbol_cliffordSymbol.integral_norm_sq isDiracSymbol_cliffordSymbol hf hcf
  set D : M → ℍ[ℝ] := fun x => ∑ i, cliffordSymbol i (S'.plus.deriv i f x)
  set P : M → ℝ := fun x => ⟪f x, ∑ i, ContinuousLinearMap.adjoint (cliffordSymbol i)
    (∑ j, cliffordSymbol j (S'.plus.extDeriv (S'.plus.gradient f) i j x))⟫
  set d := (MetricBundle.trivial T ℝ).gradient χ
  -- the Dirac operator
  have h2 (x : M) : D x = χ x • (S.equation u x).snd + clifford (d x) (φ x) := by
    have h3 : ∑ i, cliffordSymbol i (S'.plus.deriv i φ x) = (S.equation u x).snd := by
      simp only [hS', plus_deriv_twist]
      rfl
    rw [← h3, clifford_eq_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MetricBundle.deriv_smul (hχ.mdifferentiable (by simp) x) (hφ'.isDiffAt x), map_add,
      map_smul, map_smul, MetricBundle.gradient_apply, MetricBundle.deriv_trivial, add_comm]
  have h4 (x : M) : ‖D x‖ ^ 2 ≤ 2 * (χ x ^ 2 * ‖(S.equation u x).snd‖ ^ 2) +
      2 * (‖d x‖ ^ 2 * ‖φ x‖ ^ 2) := by
    have h5 : ‖D x‖ ≤ |χ x| * ‖(S.equation u x).snd‖ + ‖d x‖ * ‖φ x‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_clifford, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (add_sq_le.trans_eq ?_)
    rw [mul_pow, mul_pow, sq_abs]
    ring
  -- the curvature
  have h5 (x : M) : P x ≤ χ x ^ 2 * ((32 * C + 2 * ‖(S.equation u x).fst‖) * ‖φ x‖ ^ 2 -
      ‖φ x‖ ^ 4) := by
    have h : P x = χ x ^ 2 * ∑ i, ∑ j, ⟪cliffordSymbol j (S'.plus.curvatureMap i j x (φ x)),
        cliffordSymbol i (φ x)⟫ := by
      simp only [P, f, MetricBundle.extDeriv_gradient (hf.isSmoothAt x), inner_sum,
        ContinuousLinearMap.adjoint_inner_right, map_smul, real_inner_smul_left,
        real_inner_smul_right, Finset.mul_sum, real_inner_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    by_cases hx : x ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_left (S.sum_inner_curvatureMap_le ha le_rfl (hC x hx))
        (by positivity)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi {g : M → ℝ} (hg : Continuous g) (h0 : ∀ x ∉ tsupport χ, g x = 0) :
      Integrable g T.volume := hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hc h0)
  have iP : Integrable P T.volume :=
    hi (hf.contMDiff_inner (S'.isSmooth_curvatureTerm hf)).continuous fun x hx => by
      simp [P, f, image_eq_zero_of_notMem_tsupport hx]
  have hd0 (x : M) (hx : x ∉ tsupport χ) : d x = 0 :=
    MetricBundle.gradient_eq_zero_of_notMem_tsupport hx
  have iD : Integrable (fun x => ‖D x‖ ^ 2) T.volume := by
    have hD : S'.minus.IsSmooth D :=
      (congrArg S'.minus.IsSmooth (funext fun x => symbolMap_apply _ _)).mp
        ((isParallelSymbol_iff.1 S'.isParallelSymbol_cliffordSymbol).isSmooth
          (MetricBundle.isSmooth_gradient hf))
    exact hi (hD.continuous_norm.pow 2) fun x hx => by
      simp [h2, hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
  have iR : Integrable (fun x => 2 * (χ x ^ 2 * ‖(S.equation u x).snd‖ ^ 2) +
      2 * (‖d x‖ ^ 2 * ‖φ x‖ ^ 2) + χ x ^ 2 * ((32 * C + 2 * ‖(S.equation u x).fst‖) * ‖φ x‖ ^ 2 -
        ‖φ x‖ ^ 4) / 2) T.volume := by
    have hE := MetricBundle.isSmooth_prod.1 (S.isSmooth_equation hu)
    have hd := (MetricBundle.isSmooth_gradient
      (MetricBundle.isSmooth_trivial (T := T).2 hχ)).continuous_norm
    have c1 := hE.1.continuous_norm
    have c2 := hE.2.continuous_norm
    have c3 := hφ.continuous_norm
    have c4 := hχ.continuous
    refine hi (by fun_prop) fun x hx => ?_
    simp [hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
  refine Eq.trans_le ?_ (integral_mono (iD.add (iP.div_const 2)) iR fun x => ?_)
  · refine (eq_sub_iff_add_eq.1 h1).symm.trans ?_
    rw [← integral_div]
    exact (integral_add iD (iP.div_const 2)).symm
  · have := h4 x
    have := h5 x
    simp only [Pi.add_apply]
    linarith

/-- **The spinor of a pair on a compact part** is bounded in `L⁴` by the left side of the
Seiberg-Witten equations in `L²`. -/
theorem integral_norm_spinor_pow_four_le (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ)
    {C : ℝ} (hC : ∀ x ∈ tsupport χ, ∀ i j p, ‖S.plus.curvatureMap i j x p‖ ≤ C * ‖p‖)
    (hu : S.pairs.IsSmooth u) :
    ∫ x, χ x ^ 4 * ‖(u x).snd‖ ^ 4 ∂T.volume ≤
      8 * ∫ x, χ x ^ 4 * ‖S.equation u x‖ ^ 2 ∂T.volume +
        ∫ x, (1024 * ‖(MetricBundle.trivial T ℝ).gradient χ x‖ ^ 4 +
          4096 * C ^ 2 * χ x ^ 4) ∂T.volume := by
  set d := (MetricBundle.trivial T ℝ).gradient χ
  have hχ2 : ContMDiff I 𝓘(ℝ) ∞ fun x => χ x ^ 2 := hχ.pow 2
  have hs : tsupport (fun x => χ x ^ 2) ⊆ tsupport χ :=
    closure_mono fun x (hx : χ x ^ 2 ≠ 0) h => hx (by simp [h])
  have hd2 (x : M) : (MetricBundle.trivial T ℝ).gradient (fun x => χ x ^ 2) x =
      (2 * χ x) • d x := by
    have h := hχ.mdifferentiable (by simp) x
    ext i
    simp only [sq]
    refine (MetricBundle.deriv_smul (F := MetricBundle.trivial T ℝ) h
      (MetricBundle.isDiffAt_trivial.2 h)).trans ?_
    simp only [d, MetricBundle.deriv_trivial, PiLp.smul_apply, MetricBundle.gradient_apply,
      smul_eq_mul]
    ring
  set R : M → ℝ := fun x => 8 * (χ x ^ 4 * ‖(S.equation u x).snd‖ ^ 2) +
    32 * (χ x ^ 2 * ‖d x‖ ^ 2 * ‖(u x).snd‖ ^ 2) + 2 * χ x ^ 4 *
      ((32 * C + 2 * ‖(S.equation u x).fst‖) * ‖(u x).snd‖ ^ 2 - ‖(u x).snd‖ ^ 4)
  have h1 : 0 ≤ ∫ x, R x ∂T.volume := by
    have h := mul_nonneg zero_le_four ((integral_nonneg fun x => sq_nonneg _).trans
      (S.integral_norm_gradient_smul_le hχ2 (hc.mono' (subset_closure.trans hs))
        (fun x hx => hC x (hs hx)) hu))
    rw [← integral_const_mul] at h
    refine h.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [hd2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, R]
    ring
  have hd := (MetricBundle.isSmooth_gradient
    (MetricBundle.isSmooth_trivial (T := T).2 hχ)).continuous_norm
  obtain ⟨he1, he2⟩ := MetricBundle.isSmooth_prod.1 (S.isSmooth_equation hu)
  have c1 := he1.continuous_norm
  have c2 := he2.continuous_norm
  have c3 := (MetricBundle.isSmooth_prod.1 hu).2.continuous_norm
  have c4 := (S.isSmooth_equation hu).continuous_norm
  have c5 := hχ.continuous
  have hi {g : M → ℝ} (hg : Continuous g) (h0 : ∀ x ∉ tsupport χ, g x = 0) :
      Integrable g T.volume := hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hc h0)
  have hd0 (x : M) (hx : x ∉ tsupport χ) : d x = 0 :=
    MetricBundle.gradient_eq_zero_of_notMem_tsupport hx
  have i1 : Integrable (fun x => χ x ^ 4 * ‖S.equation u x‖ ^ 2) T.volume :=
    hi (by fun_prop) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have i2 : Integrable (fun x => 1024 * ‖d x‖ ^ 4 + 4096 * C ^ 2 * χ x ^ 4) T.volume :=
    hi (by fun_prop) fun x hx => by simp [hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
  have i3 : Integrable (fun x => χ x ^ 4 * ‖(u x).snd‖ ^ 4) T.volume :=
    hi (by fun_prop) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have i4 : Integrable R T.volume :=
    hi (by fun_prop) fun x hx => by simp [R, hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
  have h2 := integral_mono (i3.add i4) ((i1.const_mul 8).add i2) fun x => by
    simp only [Pi.add_apply, R]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h7 := mul_nonneg (pow_nonneg (sq_nonneg (χ x)) 2)
      (sq_nonneg (2 * ‖(S.equation u x).fst‖ - ‖(u x).snd‖ ^ 2 / 2))
    have h8 := mul_nonneg (pow_nonneg (sq_nonneg (χ x)) 2)
      (sq_nonneg (32 * C - ‖(u x).snd‖ ^ 2 / 4))
    have h9 := sq_nonneg (χ x ^ 2 * ‖(u x).snd‖ ^ 2 - 64 * ‖d x‖ ^ 2)
    nlinarith
  simp only [Pi.add_apply] at h2
  rw [integral_add i3 i4, integral_add (i1.const_mul 8) i2, integral_const_mul] at h2
  linarith

end SpincBundle

end FurtherProofs.MonopoleKnot
