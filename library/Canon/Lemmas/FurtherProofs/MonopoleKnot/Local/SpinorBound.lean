/-
The a priori bound of the spinors of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Twist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.MaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The bound of the spinors

For a solution `(a, φ)` of the Seiberg-Witten equations the formula of Weitzenböck gives
`|φ|⁴ ≤ Δ |φ|² + C |φ|²`, where `C` does not depend on the solution.  So the spinors of all
solutions near a compact set are bounded there by one constant.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.norm_pow_four_le`: the inequality.
* `FurtherProofs.MonopoleKnot.exists_norm_spinor_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The action of a two-form on a positive spinor depends on the self-dual part. -/
theorem sum_mul_inner_cliffordSymbol {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ i j, w i j = -w j i)
    (p : ℍ[ℝ]) :
    ∑ i, ∑ j, w i j * ⟪cliffordSymbol j (phase Complex.I p), cliffordSymbol i p⟫ =
      4 * ∑ k, PropertyP.selfDual w k * spinorSquare p k := by
  have h0 (i : Fin 4) : w i i = 0 := by linarith [hw i i]
  have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, h0, hw 1 0, hw 2 0, hw 3 0, hw 2 1, hw 3 1,
    hw 3 2, cliffordSymbol_apply, clifford_apply, phase_apply, Quaternion.inner_def,
    PropertyP.selfDual, spinorSquare]
  simp [h]
  rw [hw 3 1]
  ring

theorem sum_spinorSquare_sq (p : ℍ[ℝ]) : ∑ k, spinorSquare p k ^ 2 = ‖p‖ ^ 4 / 4 := by
  have h : ‖p‖ ^ 4 = (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) ^ 2 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self]
    ring
  rw [h, Fin.sum_univ_three]
  simp [spinorSquare]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature of a bundle is bounded near each point. -/
theorem exists_norm_curvatureMap_le (F : MetricBundle T V) (x : M) :
    ∃ C, ∀ᶠ y in 𝓝 x, ∀ i j p, ‖F.curvatureMap i j y p‖ ≤ C * ‖p‖ := by
  set k := T.index x
  set b := stdOrthonormalBasis ℝ V
  set f : V → M → V := fun v y => (F.turn k y).symm v
  have hf (v : V) {y : M} (hy : y ∈ T.source k) : F.IsSmoothAt (f v) y :=
    (MetricBundle.isSmoothAt_iff hy).2 (contMDiffAt_const (c := v) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (F.turn k z).apply_symm_apply v))
  set N : V → M → ℝ := fun v y => ‖F.forms.gradient (F.gradient (f v)) y‖
  have h1 (m) : ∀ᶠ y in 𝓝 x, N (b m) y < N (b m) x + 1 :=
    (hf (b m) (T.mem_source_index x)).gradient.gradient.continuousAt_norm.eventually_lt
      continuousAt_const (by simp [N])
  refine ⟨∑ m, 2 * (N (b m) x + 1), ?_⟩
  filter_upwards [eventually_all.2 h1, (T.isOpen_source k).mem_nhds (T.mem_source_index x)]
    with y hy hk i j p
  have h2 : p = ∑ m, ⟪b m, F.turn k y p⟫ • f (b m) y := by
    apply (F.turn k y).injective
    simp only [map_sum, map_smul, f, LinearIsometryEquiv.apply_symm_apply]
    exact (b.sum_repr' _).symm
  have h3 (m) : ‖F.curvatureMap i j y (f (b m) y)‖ ≤ 2 * (N (b m) x + 1) := by
    rw [← MetricBundle.extDeriv_gradient (hf (b m) hk)]
    have h (i j : Fin n) : ‖F.forms.deriv i (F.gradient (f (b m))) y j‖ ≤ N (b m) y :=
      (PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le
        (F.forms.gradient (F.gradient (f (b m))) y) i)
    refine (norm_sub_le _ _).trans ?_
    linarith [h i j, h j i, hy m]
  conv_lhs => rw [h2]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  refine mul_le_mul (h3 m) ?_ (norm_nonneg _) (by positivity)
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [b.norm_eq_one, one_mul, LinearIsometryEquiv.norm_map]

/-- The curvature is antisymmetric. -/
theorem curvatureMap_swap (F : MetricBundle T V) (i j : Fin n) (x : M) (p : V) :
    F.curvatureMap i j x p = -F.curvatureMap j i x p := by
  set k := T.index x
  set f : M → V := fun y => (F.turn k y).symm (F.turn k x p)
  have hf : F.IsSmoothAt f x := (contMDiffAt_const (c := F.turn k x p)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (F.turn k y).apply_symm_apply _)
  have hfx : f x = p := (F.turn k x).symm_apply_apply p
  rw [← hfx, ← MetricBundle.extDeriv_gradient hf, ← MetricBundle.extDeriv_gradient hf]
  exact (neg_sub _ _).symm

namespace SpincBundle

variable {T : MetricFrame I M 4} (S : SpincBundle T) {a : M → PiLp 2 fun _ : Fin 4 => ℝ}

theorem curvature_swap (i j : Fin 4) (x : M) : S.curvature a i j x = -S.curvature a j i x := by
  have h : S.plus.curvatureMap i j x = -S.plus.curvatureMap j i x := by
    ext p : 1
    exact curvatureMap_swap S.plus i j x p
  rw [curvature, curvature, lineCurvature, lineCurvature, h, MetricBundle.extDeriv,
    MetricBundle.extDeriv]
  simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_comp, map_neg]
  ring

omit [BoundarylessManifold I M] in
theorem abs_lineCurvature_le {C : ℝ} {i j : Fin 4} {x : M}
    (hC : ∀ p, ‖S.plus.curvatureMap i j x p‖ ≤ C * ‖p‖) : |S.lineCurvature i j x| ≤ C := by
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (m) : |⟪b m, S.plus.curvatureMap i j x (phase Complex.I (b m))⟫| ≤ C := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one, one_mul]
    refine (hC _).trans_eq ?_
    rw [norm_phase, b.norm_eq_one, Complex.norm_I, one_mul, mul_one]
  rw [lineCurvature, LinearMap.trace_eq_sum_inner _ b, abs_div, abs_neg, div_le_iff₀ (by norm_num)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ C fun m _ => h1 m).trans_eq ?_)
  simp [Quaternion.finrank_eq_four, mul_comm]

/-- The curvature term in the formula of Weitzenböck for a pair. -/
theorem sum_inner_curvatureMap_le {u : M → PairSpace}
    (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth fun y => (u y).fst) {x : M} {B C : ℝ}
    (hB : ‖(S.equation u x).fst‖ ≤ B) (hC : ∀ i j p, ‖S.plus.curvatureMap i j x p‖ ≤ C * ‖p‖) :
    ∑ i, ∑ j, ⟪cliffordSymbol j ((S.twist ha).plus.curvatureMap i j x (u x).snd),
        cliffordSymbol i (u x).snd⟫ ≤
      (32 * C + 2 * B) * ‖(u x).snd‖ ^ 2 - ‖(u x).snd‖ ^ 4 := by
  set p := (u x).snd
  set w : Fin 4 → Fin 4 → ℝ := fun i j => S.curvature (fun y => (u y).fst) i j x
  set R : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j =>
    S.plus.curvatureMap i j x p - S.lineCurvature i j x • phase Complex.I p
  have h4 (i j : Fin 4) : (S.twist ha).plus.curvatureMap i j x p =
      R i j + w i j • phase Complex.I p := by
    rw [plus_curvatureMap_twist]
    simp only [R, w, curvature, add_smul]
    abel
  simp only [h4, map_add, map_smul, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib]
  rw [sum_mul_inner_cliffordSymbol (w := w) fun i j => S.curvature_swap i j x]
  have h6 (i j : Fin 4) : ‖R i j‖ ≤ 2 * C * ‖p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_phase, Complex.norm_I, mul_one]
    have := mul_le_mul_of_nonneg_right (S.abs_lineCurvature_le (hC i j)) (norm_nonneg p)
    rw [Real.norm_eq_abs]
    linarith [hC i j p]
  have h7 : ∑ i, ∑ j, ⟪cliffordSymbol j (R i j), cliffordSymbol i p⟫ ≤ 32 * C * ‖p‖ ^ 2 := by
    have h (i j : Fin 4) : ⟪cliffordSymbol j (R i j), cliffordSymbol i p⟫ ≤ 2 * C * ‖p‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [isDiracSymbol_cliffordSymbol.norm_map, isDiracSymbol_cliffordSymbol.norm_map, sq,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h6 i j) (norm_nonneg p)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
    simp
    ring
  have h8 : ∑ k, PropertyP.selfDual w k * spinorSquare p k ≤ B * ‖p‖ ^ 2 / 2 - ‖p‖ ^ 4 / 4 := by
    set f := (S.equation u x).fst
    have h9 (k : Fin 3) : f k.succ = PropertyP.selfDual w k + spinorSquare p k := rfl
    have h10 : ∑ k : Fin 3, f k.succ ^ 2 ≤ B ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hB 2)
      have h : ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ∑ k : Fin 3, ‖f k.succ‖ ^ 2 :=
        (PiLp.norm_sq_eq_of_L2 _ f).trans (Fin.sum_univ_succ _)
      simp only [h, Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_left, sq_nonneg]
    have h11 := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin 3 => f k.succ)
      (spinorSquare p)).trans (mul_le_mul_of_nonneg_right h10 (Finset.sum_nonneg fun k _ =>
        sq_nonneg _))
    rw [sum_spinorSquare_sq] at h11
    have h12 : ∑ k : Fin 3, f k.succ * spinorSquare p k ≤ B * ‖p‖ ^ 2 / 2 :=
      le_of_sq_le_sq (h11.trans_eq (by ring))
        (by have := (norm_nonneg _).trans hB; positivity)
    simp only [h9, add_mul, Finset.sum_add_distrib, ← sq, sum_spinorSquare_sq] at h12
    linarith
  linarith

/-- **The inequality for the spinor of a solution.** -/
theorem norm_pow_four_le {u : M → PairSpace} (hu : S.pairs.IsSmooth u)
    (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth fun y => (u y).fst) {x : M} {B C : ℝ}
    (h0 : ∀ᶠ y in 𝓝 x, (S.equation u y).snd = 0) (hB : ‖(S.equation u x).fst‖ ≤ B)
    (hC : ∀ i j p, ‖S.plus.curvatureMap i j x p‖ ≤ C * ‖p‖) :
    ‖(u x).snd‖ ^ 4 ≤ 2 * ⟪laplacian (S.twist ha).plus (fun y => (u y).snd) x, (u x).snd⟫ +
      (32 * C + 2 * B) * ‖(u x).snd‖ ^ 2 := by
  set φ : M → ℍ[ℝ] := fun y => (u y).snd with hφd
  set S' := S.twist ha with hS'
  have hφ : S'.plus.IsSmoothAt φ x := (MetricBundle.isSmooth_prod.1 hu).2.isSmoothAt x
  have h1 := sum_adjoint_deriv S'.isParallelSymbol_cliffordSymbol isDiracSymbol_cliffordSymbol hφ
  have h2 : (fun y => ∑ j, cliffordSymbol j (S'.plus.deriv j φ y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h0] with y hy
    simp only [hS', plus_deriv_twist]
    exact hy
  have h3 (i : Fin 4) :
      S'.minus.deriv i (fun y => ∑ j, cliffordSymbol j (S'.plus.deriv j φ y)) x = 0 :=
    MetricBundle.deriv_eq_zero_of_notMem_tsupport i (notMem_tsupport_iff_eventuallyEq.2 h2)
  simp only [h3, map_zero, Finset.sum_const_zero] at h1
  have h4 := congrArg (fun q => ⟪q, φ x⟫) h1
  simp only [inner_zero_left, inner_add_left, real_inner_smul_left, sum_inner,
    ContinuousLinearMap.adjoint_inner_left] at h4
  have h5 := S.sum_inner_curvatureMap_le ha hB hC
  linarith

end SpincBundle

/-- **The a priori bound of spinors.**  It holds for all solutions near the larger set. -/
theorem exists_norm_spinor_le {T : MetricFrame I M 4} (S : SpincBundle T) {K L : Set M}
    (hL : IsCompact L) (h : L ⊆ interior K) (B : ℝ) : ∃ C, ∀ u : M → PairSpace,
      ((MetricBundle.trivial T ℝ).forms.prod S.plus).IsSmooth u →
      (∀ x ∈ K, (S.equation u x).snd = 0 ∧ ‖(S.equation u x).fst‖ ≤ B) →
      ∀ x ∈ L, ‖(u x).snd‖ ≤ C := by
  refine hL.induction_on (p := fun s => ∃ C, ∀ u : M → PairSpace, S.pairs.IsSmooth u →
      (∀ x ∈ K, (S.equation u x).snd = 0 ∧ ‖(S.equation u x).fst‖ ≤ B) →
      ∀ x ∈ s, ‖(u x).snd‖ ≤ C) ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun u hu hK x hx =>
        hC u hu hK x (hst hx)⟩) (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun u hu hK x hx =>
          hx.elim (fun hx => (hC u hu hK x hx).trans (le_max_left _ _))
            fun hx => (hC' u hu hK x hx).trans (le_max_right _ _)⟩) fun x hx => ?_
  obtain ⟨N, hN⟩ := exists_norm_curvatureMap_le S.plus x
  obtain ⟨C, hC⟩ := exists_norm_sq_le (V := ℍ[ℝ]) T (hN.and (isOpen_interior.mem_nhds (h hx)))
    (32 * N + 2 * B)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, √C, fun u hu hK y hy => Real.le_sqrt_of_sq_le ?_⟩
  have ha := (MetricBundle.isSmooth_prod.1 hu).1
  refine hy (S.twist ha).plus (fun y => (u y).snd) fun z hz => ⟨?_, ?_⟩
  · exact (MetricBundle.isSmooth_prod.1 hu).2.isSmoothAt z
  · exact S.norm_pow_four_le hu ha (eventually_of_mem (isOpen_interior.mem_nhds hz.2) fun y hy =>
      (hK y (interior_subset hy)).1) (hK z (interior_subset hz.2)).2 hz.1

end FurtherProofs.MonopoleKnot
