/-
Monopoles on a closed three-manifold with a parallel unit field.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ParallelUnit
import Canon.Lemmas.SeibergWitten.Cylinder.SmoothDensity
import Canon.MonopoleFloer.CriticalPoint
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ScalarCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.TopDegree.Basic

/-!
# Monopoles and a parallel unit field

Let `N` be a parallel unit field on a closed three-manifold with a frame, for instance the
direction of the circle on the product of a circle and a surface, and let the equations be
perturbed by the one-form `(c + s / 2) N`, with a constant `c ≥ 0` and the scalar curvature `s`.
If the flux of the curvature along `N` is at least minus half the integral of `s`, the top value
of the adjunction inequality, then the spinor of a solution has norm `√c`, is parallel and is
an eigenvector of `N`, and the flux has the top value.

## Main results

* `FurtherProofs.MonopoleKnot.integral_weitzenbock`: the Weitzenböck formula.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.eq_of_solution`: solutions of top degree.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The function whose integral vanishes by the Weitzenböck formula, for a connection `A₀ + i a`
and a spinor field `ψ`. -/
def weitzenbock (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (a : Y → Fin 3 → ℝ) (ψ : Y → ℍ[ℝ]) (x : Y) : ℝ :=
  ‖diracOperator he u a ψ x‖ ^ 2 - ∑ i, ‖nabla he u a ψ i x‖ ^ 2
    + (1 / 2) * ∑ k, starCurvature he u a x k *
        cliffordCLM k (ψ x) (ψ x * imQ (direction he u x))
    - quarterScalar he x * ‖ψ x‖ ^ 2

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {a : Y → Fin 3 → ℝ} {ψ : Y → ℍ[ℝ]} {N : Y → ℍ[ℝ]}

/-- The Dirac operator as a sum over the frame. -/
theorem diracOperator_eq (x : Y) :
    diracOperator he u a ψ x = -∑ i, imQ (Pi.single i 1) * nabla he u a ψ i x := rfl

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)

include hdir ha hψ in
/-- The covariant derivatives of a smooth spinor field are continuous. -/
theorem continuous_nabla (i : Fin 3) : Continuous (nabla he u a ψ i) := by
  have h := continuous_spinorDeriv_of_contMDiff hdir (hψ.prodMk_space ha) i
  refine h.congr fun x => ?_
  simp only [nabla, frameDeriv_pair (hψ.mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp))]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

variable [T2Space Y]

include hdir hn ha hψ in
/-- **The Weitzenböck formula** on a closed three-manifold with a frame. -/
theorem integral_weitzenbock :
    Continuous (weitzenbock he u a ψ) ∧ ∫ x, weitzenbock he u a ψ x ∂frameVolume e = 0 := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  constructor
  · have h1 := fun i => continuous_nabla hdir ha hψ i
    have h2 := fun k => continuous_starCurvature hdir ha k
    have h3 := (contMDiff_quarterScalar he).continuous
    have h4 : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hdir.continuous
    have h5 := hψ.continuous
    unfold weitzenbock
    simp only [diracOperator_eq]
    fun_prop
  · rw [← integral_weitzenbockDensity_of_contMDiff hdir hn (hψ.prodMk_space ha)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [weitzenbock, weitzenbockDensity, frameDeriv_pair (hψ.mdifferentiableAt h0)
      (ha.mdifferentiableAt h0), sum_inner_spinorRemainder hdir hn, starCurvature_eq ha,
      diracOperator, norm_neg]
    rfl

include hdir hn ha hψ in
/-- **Solutions of top degree.** -/
theorem IsParallelUnit.eq_of_solution (hN : IsParallelUnit he N) {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ x, diracOperator he u a ψ x = 0)
    (hF : ∀ x k, starCurvature he u a x k + cliffordCLM k (ψ x) (ψ x * imQ (direction he u x))
      + (c + 2 * quarterScalar he x) * imCoord k (N x) = 0)
    (hflux : 0 ≤ ∫ x, (∑ k, starCurvature he u a x k * imCoord k (N x) + 2 * quarterScalar he x)
      ∂frameVolume e) :
    (∀ x, ‖ψ x‖ ^ 2 = c ∧ ψ x * imQ (direction he u x) = N x * ψ x ∧
        ∀ i, nabla he u a ψ i x = 0) ∧
      ∫ x, (∑ k, starCurvature he u a x k * imCoord k (N x) + 2 * quarterScalar he x)
        ∂frameVolume e = 0 := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have := isLocallyFiniteMeasure_frameVolume he
  have hI : ∀ {f : Y → ℝ}, Continuous f → Integrable f (frameVolume e) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set n : Y → ℍ[ℝ] := fun x => imQ (direction he u x) with hndef
  have hns : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n := imQCLM.contMDiff.comp hdir
  have hn1 : ∀ x, n x * n x = -1 := fun x => (direction_relations hdir hn x).1
  have hN1 := hN.mul_self
  have hN0 : ∀ x, (N x).re = 0 := fun x => (re_eq_zero_and_norm_eq_one (hN1 x)).1
  have hmul : ∀ {p q : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x * q x :=
    fun hp hq => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq
  -- the spinor reflected
  set φ : Y → ℍ[ℝ] := fun x => N x * ψ x * n x with hφdef
  have hNψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => N x * ψ x := hmul hN.contMDiff hψ
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hmul hNψ hns
  set b : Y → ℝ := fun x => ⟪ψ x, φ x⟫ with hbdef
  have hbc : Continuous b := hψ.continuous.inner hφ.continuous
  have hφn : ∀ x, ‖φ x‖ = ‖ψ x‖ := fun x => by
    simp only [hφdef, norm_mul, (re_eq_zero_and_norm_eq_one (hN1 x)).2,
      (re_eq_zero_and_norm_eq_one (hn1 x)).2, one_mul, mul_one]
  have hb : ∀ x, |b x| ≤ ‖ψ x‖ ^ 2 := fun x =>
    (abs_real_inner_le_norm _ _).trans (by rw [hφn, sq])
  have hnφ : ∀ x i, nabla he u a φ i x = N x * nabla he u a ψ i x * n x := fun x i => by
    rw [hφdef, nabla_mul_direction hdir hn (hNψ.mdifferentiableAt h0),
      hN.nabla_mul (hψ.mdifferentiableAt h0)]
  -- the pairings with the curvature
  set m : Y → ℝ := fun x => c + 2 * quarterScalar he x with hmdef
  have hF' : ∀ x k, starCurvature he u a x k =
      -cliffordCLM k (ψ x) (ψ x * n x) - m x * imCoord k (N x) := fun x k => by
    linear_combination hF x k
  have hNβ : ∀ x, ∑ k, imCoord k (N x) * cliffordCLM k (ψ x) (ψ x * n x) = b x := fun x => by
    rw [sum_imCoord_mul_cliffordCLM (hN0 x), ← mul_assoc]
  have hβ2 : ∀ x, ∑ k, cliffordCLM k (ψ x) (ψ x * n x) ^ 2 = ‖ψ x‖ ^ 4 := fun x =>
    sum_cliffordCLM_sq (hn x) _
  have hN2 : ∀ x, ∑ k, imCoord k (N x) ^ 2 = 1 := fun x => sum_imCoord_sq (hN1 x)
  have hFN : ∀ x, ∑ k, starCurvature he u a x k * imCoord k (N x) + 2 * quarterScalar he x =
      -b x - c := fun x => by
    have h1 := hNβ x
    have h2 := hN2 x
    simp only [hF', Fin.sum_univ_three] at h1 h2 ⊢
    simp only [hmdef]
    linear_combination -h1 - (c + 2 * quarterScalar he x) * h2
  -- the first comparison
  have h1 : ∀ x, weitzenbock he u a φ x - weitzenbock he u a ψ x =
      ‖diracOperator he u a φ x‖ ^ 2 + (‖ψ x‖ ^ 4 - b x ^ 2) := fun x => by
    have h1 := hNβ x
    have h2 := hN2 x
    have h3 := hβ2 x
    have h4 : ∀ k, cliffordCLM k (φ x) (φ x * n x) =
        -cliffordCLM k (ψ x) (ψ x * n x) + 2 * imCoord k (N x) * b x := fun k =>
      cliffordCLM_reflect (hN1 x) (hn1 x) (ψ x) k
    have h5 : ∀ i, ‖nabla he u a φ i x‖ = ‖nabla he u a ψ i x‖ := fun i => by
      rw [hnφ, norm_mul, norm_mul, (re_eq_zero_and_norm_eq_one (hN1 x)).2,
        (re_eq_zero_and_norm_eq_one (hn1 x)).2, one_mul, mul_one]
    simp only [weitzenbock, hD, norm_zero, h4, h5, hφn, hF', ← show ∀ y, n y =
      imQ (direction he u y) from fun y => rfl, Fin.sum_univ_three] at h1 h2 h3 ⊢
    linear_combination h3 + (m x - b x) * h1 - m x * b x * h2
  have hψ4 : ∀ x, b x ^ 2 ≤ ‖ψ x‖ ^ 4 := fun x => by
    have := sq_le_sq' (neg_le_of_abs_le (hb x)) (le_of_abs_le (hb x))
    rwa [← pow_mul] at this
  have h2 : ∀ x, ‖diracOperator he u a φ x‖ ^ 2 + (‖ψ x‖ ^ 4 - b x ^ 2) = 0 := by
    obtain ⟨c1, i1⟩ := integral_weitzenbock hdir hn ha hφ
    obtain ⟨c2, i2⟩ := integral_weitzenbock hdir hn ha hψ
    refine eq_zero_of_integral_le_zero he ((c1.sub c2).congr h1) (fun x => ?_) (le_of_eq ?_)
    · exact add_nonneg (sq_nonneg _) (sub_nonneg.2 (hψ4 x))
    · rw [← integral_congr_ae (ae_of_all _ h1), integral_sub (hI c1) (hI c2), i1, i2, sub_zero]
  have hDφ : ∀ x, diracOperator he u a φ x = 0 := fun x => by
    have h := h2 x
    have := hψ4 x
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖diracOperator he u a φ x‖]
  have hb2 : ∀ x, b x ^ 2 = ‖ψ x‖ ^ 4 := fun x => by
    have h := h2 x
    have := hψ4 x
    nlinarith [sq_nonneg ‖diracOperator he u a φ x‖]
  -- the eigenvector
  set α : Y → ℍ[ℝ] := fun x => (1 / 2 : ℝ) • ψ x + (-1 / 2 : ℝ) • φ x with hαdef
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α :=
    (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ).add
      (((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ)
  have hαn : ∀ x, α x * n x = N x * α x := fun x => by
    have e1 : φ x * n x = -(N x * ψ x) := by
      rw [hφdef]
      simp only [mul_assoc, hn1, mul_neg, mul_one]
    have e2 : N x * φ x = -(ψ x * n x) := by
      rw [hφdef]
      simp only [← mul_assoc, hN1, neg_mul, one_mul]
    simp only [hαdef, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e1, e2]
    module
  set P : Y → ℝ := fun x => ‖α x‖ ^ 2 with hPdef
  have hP : ∀ x, P x = (‖ψ x‖ ^ 2 - b x) / 2 := fun x => by
    have : α x = (1 / 2 : ℝ) • (ψ x - φ x) := by
      simp only [hαdef]
      module
    simp only [hPdef, this, norm_smul, mul_pow, norm_sub_sq_real, hφn, hbdef]
    norm_num
    ring
  have hDα : ∀ x, diracOperator he u a α x = 0 := fun x => by
    have e1 := hD x
    have e2 := hDφ x
    rw [diracOperator_eq] at e1 e2 ⊢
    simp only [hαdef, nabla_comb (hψ.mdifferentiableAt h0) (hφ.mdifferentiableAt h0), mul_add,
      mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [neg_eq_zero] at e1 e2 ⊢
    rw [e1, e2, smul_zero, smul_zero, add_zero]
  have h3 : ∀ x, weitzenbock he u a α x =
      -((∑ i, ‖nabla he u a α i x‖ ^ 2) + (P x ^ 2 - c * P x) / 2) := fun x => by
    have e1 : ∀ k, cliffordCLM k (α x) (α x * n x) = -(imCoord k (N x) * P x) := fun k => by
      rw [hαn, cliffordCLM_apply, ← mul_assoc, inner_mul_self_left, imCoord_apply, ← neg_mul]
      congr 1
      fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have e2 := hFN x
    have e3 := hb2 x
    have e4 := hP x
    have e5 : b x * P x = -P x ^ 2 := by
      rw [e4]
      linear_combination (-1 / 4 : ℝ) * e3
    simp only [weitzenbock, hDα, norm_zero, e1, ← show ∀ y, n y =
      imQ (direction he u y) from fun y => rfl, ← show ∀ y, P y = ‖α y‖ ^ 2 from fun y => rfl,
      Fin.sum_univ_three] at e2 ⊢
    linear_combination (-1 / 2 : ℝ) * P x * e2 + (1 / 2 : ℝ) * e5
  -- the second comparison
  have hPc : Continuous P := hα.continuous.norm.pow 2
  have hPb : ∀ x, 0 ≤ b x + P x := fun x => by
    rw [hP]
    linarith [neg_le_of_abs_le (hb x)]
  simp only [hFN] at hflux ⊢
  have hG : Continuous fun x => (∑ i, ‖nabla he u a α i x‖ ^ 2) + (P x - c) ^ 2 / 2 := by
    have := fun i => continuous_nabla hdir ha hα i
    fun_prop
  have h4 : ∀ x, (∑ i, ‖nabla he u a α i x‖ ^ 2) + (P x - c) ^ 2 / 2 = 0 := by
    refine eq_zero_of_integral_le_zero he hG (fun x => by positivity) ?_
    obtain ⟨c3, i3⟩ := integral_weitzenbock hdir hn ha hα
    have e1 : ∀ x, (∑ i, ‖nabla he u a α i x‖ ^ 2) + (P x - c) ^ 2 / 2 =
        -weitzenbock he u a α x - c / 2 * (P x - c) := fun x => by
      rw [h3]
      ring
    have e2 : 0 ≤ ∫ x, (P x - c) ∂frameVolume e :=
      hflux.trans (integral_mono (hI (hbc.neg.sub continuous_const))
        (hI (hPc.sub continuous_const)) fun x => by linarith [hPb x])
    have i4 : Integrable (fun x => -weitzenbock he u a α x) (frameVolume e) := hI c3.neg
    have i5 : Integrable (fun x => c / 2 * (P x - c)) (frameVolume e) := hI (by fun_prop)
    rw [integral_congr_ae (ae_of_all _ e1), integral_sub i4 i5, integral_neg, i3,
      integral_const_mul]
    nlinarith
  have hPeq : ∀ x, P x = c := fun x => by
    have e1 := h4 x
    have e2 : 0 ≤ ∑ i, ‖nabla he u a α i x‖ ^ 2 := by positivity
    nlinarith [sq_nonneg (P x - c)]
  have h5 : ∀ x, b x + c = 0 := by
    refine eq_zero_of_integral_le_zero he (hbc.add continuous_const) (fun x => ?_) ?_
    · rw [← hPeq x]
      exact hPb x
    · have e1 : ∀ x, b x + c = -(-b x - c) := fun x => by ring
      rw [integral_congr_ae (ae_of_all _ e1), integral_neg]
      linarith
  have hψc : ∀ x, ‖ψ x‖ ^ 2 = c := fun x => by linarith [h5 x, hP x, hPeq x]
  have hαψ : α = ψ := funext fun x => by
    have e1 : ‖ψ x + φ x‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hφn]
      linarith [hψc x, h5 x, show b x = ⟪ψ x, φ x⟫ from rfl]
    have e2 : ψ x + φ x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 e1)
    simp only [hαdef, eq_neg_of_add_eq_zero_right e2]
    module
  refine ⟨fun x => ⟨hψc x, by rw [← hαψ, hαn], fun i => ?_⟩, ?_⟩
  · have e1 := h4 x
    have e2 : ‖nabla he u a α i x‖ ^ 2 ≤ ∑ i, ‖nabla he u a α i x‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖nabla he u a α i x‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ i)
    rw [← hαψ, ← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg (P x - c), sq_nonneg ‖nabla he u a α i x‖]
  · simp [← neg_add', h5]

end FurtherProofs.MonopoleKnot

end
