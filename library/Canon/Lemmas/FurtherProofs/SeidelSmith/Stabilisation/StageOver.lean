import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Stage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedPath

/-!
# Potentials near the double loci over potentials

The potentials on the fibres of the larger slice can be prescribed near the double locus as the sum
of potentials on the fibres of the smaller slice and the square of the norm of a matrix.

## Main results

* `SeidelSmith.exists_isCorePotential`
* `SeidelSmith.IsCoreChart.exists_isPotentialFamily_over`
-/

open Filter Function Matrix Metric Polynomial FurtherProofs.SeidelSmith Set SymplecticKhovanov
open Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

open Transport

section General

variable {P V U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The entries of a matrix as a vector. -/
noncomputable def entries : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => WithLp.toLp 2 fun q => m q.1 q.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem norm_entries_sq (m : Matrix (Fin 2) (Fin 2) ℂ) : ‖entries m‖ ^ 2 = (m * mᴴ).trace.re := by
  have h : ∀ z : ℂ, (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj']
    exact_mod_cast Complex.ofReal_re _
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum, h]
  rfl

theorem entries_eq_zero {m : Matrix (Fin 2) (Fin 2) ℂ} (h : entries m = 0) : m = 0 :=
  Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (i, j)) h

/-- The Levi form of the square of the norm of a holomorphic map. -/
theorem levi_norm_sq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e : E → U}
    (he : ContDiff ℝ 2 e) (hed : Differentiable ℂ e) (y v : E) :
    levi (fun x => ‖e x‖ ^ 2) y v = 4 * ‖fderiv ℂ e y v‖ ^ 2 :=
  (levi_comp (Φ := fun x => ‖x‖ ^ 2) (contDiff_norm_sq ℂ) he hed).trans levi_norm_sq

/-- The Levi form of a sum of functions of the two variables. -/
theorem levi_prod {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] {u : A → ℝ} {w : B → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (z v : A × B) :
    levi (fun x : A × B => u x.1 + w x.2) z v = levi u z.1 v.1 + levi w z.2 v.2 := by
  have hu' : ContDiff ℝ 2 fun x : A × B => u x.1 := hu.comp contDiff_fst
  have hw' : ContDiff ℝ 2 fun x : A × B => w x.2 := hw.comp contDiff_snd
  rw [levi_add hu' hw', levi_comp hu contDiff_fst differentiable_fst,
    levi_comp hw contDiff_snd differentiable_snd, fderiv_fst, fderiv_snd]
  rfl

/-- The Levi form of the sum. -/
theorem levi_sum {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ) {e : V → U} (he : ContDiff ℝ 2 e)
    (hed : Differentiable ℂ e) (N : ℝ) (z w : V × Matrix (Fin 2) (Fin 2) ℂ) :
    levi (fun z : V × Matrix (Fin 2) (Fin 2) ℂ =>
      ψ z.1 + N * ‖e z.1‖ ^ 2 + (z.2 * z.2ᴴ).trace.re) z w =
      levi ψ z.1 w.1 + 4 * ‖entries w.2‖ ^ 2 + N * (4 * ‖fderiv ℂ e z.1 w.1‖ ^ 2) := by
  have h1 : ContDiff ℝ 2 entries := (entries.restrictScalars ℝ).contDiff
  have h2 := levi_prod (u := fun y => ψ y + N * ‖e y‖ ^ 2) (w := fun m => ‖entries m‖ ^ 2)
    (hψ.add (contDiff_const.mul (he.norm_sq ℂ))) (h1.norm_sq ℂ) z w
  have h3 : levi (fun m => ‖entries m‖ ^ 2) z.2 w.2 = 4 * ‖entries w.2‖ ^ 2 :=
    (levi_norm_sq_comp h1 entries.differentiable z.2 w.2).trans
      (congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) =>
        4 * ‖L w.2‖ ^ 2) entries.fderiv)
  rw [h3, levi_add hψ (contDiff_const.mul (he.norm_sq ℂ)), levi_const_mul (he.norm_sq ℂ),
    levi_norm_sq_comp he hed] at h2
  simp only [norm_entries_sq] at h2 ⊢
  rw [h2]
  ring

/-- **Sums of potentials.**  The function `ψ` is strictly plurisubharmonic along the kernel of the
derivative of `e`. -/
theorem exists_isCorePotential [FiniteDimensional ℂ V] {ψ : P → V → ℝ}
    (hψ : ContDiff ℝ ∞ (uncurry ψ)) {e : P × V → U} (he : ContDiff ℝ ∞ e)
    (hed : ∀ p, Differentiable ℂ fun y => e (p, y)) {C : Set (P × V)} (hC : IsCompact C)
    (hpos : ∀ x ∈ C, ∀ v ≠ 0, fderiv ℂ (fun y => e (x.1, y)) x.2 v = 0 →
      0 < levi (ψ x.1) x.2 v) :
    ∃ N > 0, IsCorePotential C fun x =>
      ψ x.1 x.2.1 + N * ‖e (x.1, x.2.1)‖ ^ 2 + (x.2.2 * x.2.2ᴴ).trace.re := by
  have hS : IsCompact (sphere (0 : V × Matrix (Fin 2) (Fin 2) ℂ) 1) := by
    have := FiniteDimensional.proper ℂ (V × Matrix (Fin 2) (Fin 2) ℂ)
    exact isCompact_sphere 0 1
  have hD : Continuous (fderiv ℝ (fderiv ℝ (uncurry ψ))) :=
    ((hψ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  have hsl : ∀ (x : P × V) (v : V), levi (ψ x.1) x.2 v = _ := fun x v =>
    levi_slice (φ := uncurry ψ) (contDiff_infty.1 hψ 2).contDiffAt v
  have hde : ∀ (x : P × V) (v : V), fderiv ℂ (fun y => e (x.1, y)) x.2 v = fderiv ℝ e x (0, v) :=
    fun x v => by
      have h1 := ((hed x.1 x.2).hasFDerivAt.restrictScalars ℝ).unique
        ((he.differentiable (by simp) x).hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2))
      exact DFunLike.congr_fun h1 v
  obtain ⟨N, hN, H⟩ := exists_forall_pos_add_mul (hC.prod hS)
    (f := fun q => levi (ψ q.1.1) q.1.2 q.2.1 + 4 * ‖entries q.2.2‖ ^ 2)
    (q := fun q => 4 * ‖fderiv ℂ (fun y => e (q.1.1, y)) q.1.2 q.2.1‖ ^ 2) (by
      simp only [hsl]
      refine Continuous.continuousOn (.add (.add ?_ ?_) ?_)
      · exact ((hD.comp continuous_fst).clm_apply (by fun_prop)).clm_apply (by fun_prop)
      · exact ((hD.comp continuous_fst).clm_apply (by fun_prop)).clm_apply (by fun_prop)
      · have h1 := entries.continuous
        fun_prop) (by
      simp only [hde]
      refine Continuous.continuousOn (continuous_const.mul (.pow (.norm ?_) 2))
      exact ((he.continuous_fderiv (by simp)).comp continuous_fst).clm_apply (by fun_prop))
    (fun q _ => by positivity) fun q hq h0 => by
      have h1 : fderiv ℂ (fun y => e (q.1.1, y)) q.1.2 q.2.1 = 0 := by simpa using h0
      by_cases h2 : q.2.1 = 0
      · have h3 : entries q.2.2 ≠ 0 := fun h3 => by
          have h4 : q.2 = 0 := Prod.ext h2 (entries_eq_zero h3)
          simpa [h4] using hq.2
        have h4 : levi (ψ q.1.1) q.1.2 q.2.1 = 0 := by simp [levi, h2]
        rw [h4, zero_add]
        positivity
      · have := hpos q.1 hq.1 q.2.1 h2 h1
        positivity
  refine ⟨N, hN, ?_, fun x hx w hw => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : P × (V × Matrix (Fin 2) (Fin 2) ℂ) => (x.1, x.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun x : P × (V × Matrix (Fin 2) (Fin 2) ℂ) => entries x.2.2 :=
      (entries.restrictScalars ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
    simp only [← norm_entries_sq]
    exact ((hψ.comp h1).add (contDiff_const.mul ((he.comp h1).norm_sq ℂ))).add (h2.norm_sq ℂ)
  · have h2 := norm_pos_iff.2 hw
    have h3 := H (x, ‖w‖⁻¹ • w) ⟨hx, by simp [norm_smul, h2.ne']⟩
    simp only [Prod.smul_fst, Prod.smul_snd, levi_smul, norm_smul, norm_inv,
      ContinuousLinearMap.map_smul_of_tower, norm_norm, mul_pow] at h3
    refine (pos_of_mul_pos_right (a := ‖w‖⁻¹ ^ 2) (h3.trans_eq ?_) (by positivity)).trans_eq
      (levi_sum (ψ := ψ x.1) (e := fun y => e (x.1, y))
        (contDiff_infty.1 (hψ.comp (contDiff_prodMk_right x.1)) 2)
        (contDiff_infty.1 (he.comp (contDiff_prodMk_right x.1)) 2) (hed x.1) N (x.2, 0) w).symm
    ring

/-- The square of the norm of a function does not matter at its zeros. -/
theorem potentialForm_add_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → ℝ}
    {e : E → U} {y : E} (hτ : DifferentiableAt ℝ τ y) (he : DifferentiableAt ℝ e y) (h0 : e y = 0)
    (N : ℝ) (v : E) : potentialForm (fun z => τ z + N * ‖e z‖ ^ 2) y v = potentialForm τ y v := by
  have h1 : fderiv ℝ (fun z => ‖e z‖ ^ 2) y = 0 := IsLocalMin.fderiv_eq_zero
    (Eventually.of_forall fun z => by simp [h0])
  rw [potentialForm, potentialForm, fderiv_fun_add hτ ((he.norm_sq ℂ).const_mul N),
    fderiv_const_mul (he.norm_sq ℂ), h1, smul_zero, add_zero]

end General

variable {n : ℕ} {c : ℝ → Fin (2 * n) → ℂ}
  {Ψ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Slice (n + 1)}

/-- **Potentials near the double loci** over potentials on the fibres of the smaller slice.  The
points of the smaller configurations may collide. -/
theorem IsCoreChart.exists_isPotentialFamily_over (h : IsCoreChart c Ψ) (hn : 1 ≤ n)
    (hc : ContDiff ℝ ∞ c) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : Continuous c')
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∏ k, (X - C (c' (s, 0) k)) = X ^ 2 * ∏ k, (X - C (c s k)))
    {ψ : ℝ → Slice n → ℝ} (hψ : IsPotentialFamily (fibreEquation n) c (Icc 0 1) 1 ψ) (R : ℝ) :
    ∃ δ > 0, IsChartOn (Icc 0 1) (coreTube c R δ) Ψ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ Φ : ℝ → Slice (n + 1) → ℝ,
        IsPotentialFamily (fibreEquation (n + 1)) (fun s => c' (s, η)) (Icc 0 1) 1 Φ ∧
        IsMultipleOn (Icc 0 1) (coreTube c R δ) Ψ (fun s => fibre (n + 1) (c' (s, η))) Φ
          fun s z => ψ s z.1 + (z.2 * z.2ᴴ).trace.re := by
  refine h.exists_isPotentialFamily_of_levi hn hc hc' hcc (fun M => ?_) R
  let e : ℝ × Slice n → EuclideanSpace ℂ (Fin (2 * n - 1)) := fun x =>
    WithLp.toLp 2 (fibreEquation n (c x.1, x.2))
  let T : (Fin (2 * n - 1) → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin (2 * n - 1)) :=
    (EuclideanSpace.equiv _ ℂ).symm
  have he : ContDiff ℝ ∞ e := (T.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
    (((contDiff_fibreEquation n).restrict_scalars ℝ |>.of_le le_top).comp
      ((hc.comp contDiff_fst).prodMk contDiff_snd))
  have hG : ∀ s, Differentiable ℂ fun y => fibreEquation n (c s, y) := fun s =>
    ((contDiff_fibreEquation n).comp (contDiff_prodMk_right (c s))).differentiable (by simp)
  have hed : ∀ s, Differentiable ℂ fun y => e (s, y) := fun s =>
    T.toContinuousLinearMap.differentiable.comp (hG s)
  obtain ⟨N, hN, H⟩ := exists_isCorePotential hψ.contDiff he hed
    (isCompact_fibre hn isCompact_Icc hc.continuous M) fun x hx v hv h0 =>
      hψ.levi_pos x.1 hx.1 x.2 ((mem_fibre_iff_fibreEquation hn _ _).1 hx.2.1) v (by
        have h1 := (T.toContinuousLinearMap.hasFDerivAt.comp x.2 (hG x.1 x.2).hasFDerivAt).fderiv
        exact T.injective ((DFunLike.congr_fun h1 v).symm.trans (h0.trans (map_zero T).symm))) hv
  refine ⟨_, H, fun s hs z hz w => ?_⟩
  have h1 : e (s, z.1) = 0 := by
    simp only [e, (mem_fibre_iff_fibreEquation hn _ _).1 hz]
    rfl
  have h2 := potentialForm_add_norm_sq (τ := fun z : Slice n × Matrix (Fin 2) (Fin 2) ℂ =>
    ψ s z.1 + (z.2 * z.2ᴴ).trace.re) (e := fun z => e (s, z.1)) (y := z) ?_ ?_ h1 N w
  · refine Eq.trans ?_ h2
    congr 1
    funext z
    ring
  · have h3 : Differentiable ℝ (ψ s) :=
      (hψ.contDiff.comp (contDiff_prodMk_right s)).differentiable (by simp)
    have h4 : Differentiable ℝ fun m : Matrix (Fin 2) (Fin 2) ℂ => ‖entries m‖ ^ 2 :=
      ((entries.restrictScalars ℝ).differentiable).norm_sq ℂ
    simp only [norm_entries_sq] at h4
    exact ((h3 z.1).comp z differentiableAt_fst).add ((h4 z.2).comp z differentiableAt_snd)
  · exact ((he.comp (contDiff_prodMk_right s)).differentiable (by simp) z.1).comp z
      differentiableAt_fst

end SeidelSmith
