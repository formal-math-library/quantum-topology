/-
A generic perturbation of a curve in the Siegel domain.
-/
import Canon.Lemmas.Knot.Filling.Cayley
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic perturbations

Adding `a₀ + a₁ η + a₂ η² + a₃ ζ` to a function `F` that grows quadratically in `η` keeps the
zeros in `h ≥ -1/2` bounded; for small coefficients off a null set the critical points of the
projection to `ζ` are finitely many simple folds (`Knot.IsHalfspaceCLink.exists_perturbation`).
-/

open scoped Manifold ContDiff Topology
open Metric Filter

noncomputable section

namespace Knot

/-- `F` with `a₀ + a₁ η + a₂ η² + a₃ ζ` added. -/
def perturbCurve (F : ℂ × ℂ → ℂ) (a : Fin 4 → ℂ) (x : ℂ × ℂ) : ℂ :=
  F x + (a 0 + a 1 * x.2 + a 2 * x.2 ^ 2 + a 3 * x.1)

variable {F : ℂ × ℂ → ℂ}

/-- The perturbed function is smooth. -/
theorem contDiff_perturbCurve (hF : ContDiff ℂ ∞ F) (a : Fin 4 → ℂ) :
    ContDiff ℂ ∞ (perturbCurve F a) := by
  unfold perturbCurve
  fun_prop

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_fderiv_apply_const (hF : ContDiff ℂ ∞ F) (v : ℂ × ℂ) :
    ContDiff ℂ ∞ fun y => fderiv ℂ F y v :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivative of the perturbed function. -/
theorem hasFDerivAt_perturbCurve (hF : ContDiff ℂ ∞ F) (a : Fin 4 → ℂ) (x : ℂ × ℂ) :
    HasFDerivAt (perturbCurve F a) (fderiv ℂ F x +
      (a 3 • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (a 1 + 2 * a 2 * x.2) • ContinuousLinearMap.snd ℂ ℂ ℂ)) x := by
  have hs := (hasFDerivAt_snd (𝕜 := ℂ) (p := x))
  have h := ((hF.differentiable (by simp)) x).hasFDerivAt.add
    ((((hs.const_mul (a 1)).const_add (a 0)).add ((hs.pow 2).const_mul (a 2))).add
      ((hasFDerivAt_fst (𝕜 := ℂ) (p := x)).const_mul (a 3)))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- The values of the derivative of the perturbed function. -/
theorem fderiv_perturbCurve (hF : ContDiff ℂ ∞ F) (a : Fin 4 → ℂ) (x : ℂ × ℂ) :
    fderiv ℂ (perturbCurve F a) x (0, 1) = fderiv ℂ F x (0, 1) + (a 1 + 2 * a 2 * x.2) ∧
      fderiv ℂ (perturbCurve F a) x (1, 0) = fderiv ℂ F x (1, 0) + a 3 := by
  rw [(hasFDerivAt_perturbCurve hF a x).fderiv]
  simp

/-- The second derivative in `η` of the perturbed function. -/
theorem fderiv_fderiv_perturbCurve (hF : ContDiff ℂ ∞ F) (a : Fin 4 → ℂ) (x : ℂ × ℂ) :
    fderiv ℂ (fun y => fderiv ℂ (perturbCurve F a) y (0, 1)) x (0, 1) =
      fderiv ℂ (fun y => fderiv ℂ F y (0, 1)) x (0, 1) + 2 * a 2 := by
  simp only [(fderiv_perturbCurve hF a _).1]
  rw [((((contDiff_fderiv_apply_const hF (0, 1)).differentiable (by simp)) x).hasFDerivAt.fun_add
    (((hasFDerivAt_snd (𝕜 := ℂ) (p := x)).const_mul (2 * a 2)).const_add (a 1))).fderiv]
  simp

/-- The coefficients with a singular zero, as an image of three complex parameters. -/
def singularCoeff (F : ℂ × ℂ → ℂ) (q : (ℂ × ℂ) × ℂ) : Fin 4 → ℂ :=
  ![-(F q.1 + (-fderiv ℂ F q.1 (0, 1) - 2 * q.2 * q.1.2) * q.1.2 + q.2 * q.1.2 ^ 2 -
      fderiv ℂ F q.1 (1, 0) * q.1.1),
    -fderiv ℂ F q.1 (0, 1) - 2 * q.2 * q.1.2, q.2, -fderiv ℂ F q.1 (1, 0)]

/-- The coefficients with a degenerate fold, as an image of three complex parameters. -/
def degenerateCoeff (F : ℂ × ℂ → ℂ) (q : (ℂ × ℂ) × ℂ) : Fin 4 → ℂ :=
  let b := -fderiv ℂ (fun y => fderiv ℂ F y (0, 1)) q.1 (0, 1) / 2
  ![-(F q.1 + (-fderiv ℂ F q.1 (0, 1) - 2 * b * q.1.2) * q.1.2 + b * q.1.2 ^ 2 + q.2 * q.1.1),
    -fderiv ℂ F q.1 (0, 1) - 2 * b * q.1.2, b, q.2]

/-- For coefficients off both images the critical points are simple folds. -/
theorem perturbCurve_fold (hF : ContDiff ℂ ∞ F) {a : Fin 4 → ℂ}
    (h1 : a ∉ Set.range (singularCoeff F)) (h2 : a ∉ Set.range (degenerateCoeff F)) {x : ℂ × ℂ}
    (h0 : perturbCurve F a x = 0) (hη : fderiv ℂ (perturbCurve F a) x (0, 1) = 0) :
    fderiv ℂ (perturbCurve F a) x (1, 0) ≠ 0 ∧
      fderiv ℂ (fun y => fderiv ℂ (perturbCurve F a) y (0, 1)) x (0, 1) ≠ 0 := by
  rw [(fderiv_perturbCurve hF a x).1] at hη
  unfold perturbCurve at h0
  refine ⟨fun h => h1 ⟨(x, a 2), ?_⟩, fun h => h2 ⟨(x, a 3), ?_⟩⟩
  · rw [(fderiv_perturbCurve hF a x).2] at h
    funext j
    fin_cases j <;> simp [singularCoeff]
    · linear_combination -h0 + x.2 * hη + x.1 * h
    · linear_combination -hη
    · linear_combination -h
  · rw [fderiv_fderiv_perturbCurve hF a x] at h
    funext j
    fin_cases j <;> simp [degenerateCoeff]
    · linear_combination -h0 + x.2 * hη - x.2 ^ 2 / 2 * h
    · linear_combination -hη + x.2 * h
    · linear_combination (-1 / 2 : ℂ) * h

/-- Small coefficients off both images are dense. -/
theorem exists_generic_coeff (hF : ContDiff ℂ ∞ F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Fin 4 → ℂ, ‖a‖ < δ ∧ a ∉ Set.range (singularCoeff F) ∧
      a ∉ Set.range (degenerateCoeff F) := by
  have hF0 : ContDiff ℂ ∞ fun q : (ℂ × ℂ) × ℂ => F q.1 := hF.comp contDiff_fst
  have hd : ∀ v, ContDiff ℂ ∞ fun q : (ℂ × ℂ) × ℂ => fderiv ℂ F q.1 v := fun v =>
    (contDiff_fderiv_apply_const hF v).comp contDiff_fst
  have hdd : ContDiff ℂ ∞
      fun q : (ℂ × ℂ) × ℂ => fderiv ℂ (fun y => fderiv ℂ F y (0, 1)) q.1 (0, 1) :=
    (contDiff_fderiv_apply_const (contDiff_fderiv_apply_const hF (0, 1)) (0, 1)).comp contDiff_fst
  have hd1 := hd (0, 1)
  have hd2 := hd (1, 0)
  have h1 : ContDiff ℂ ∞ (singularCoeff F) := by
    unfold singularCoeff
    exact contDiff_pi.2 fun j => by fin_cases j <;> simp <;> fun_prop
  have h2 : ContDiff ℂ ∞ (degenerateCoeff F) := by
    unfold degenerateCoeff
    exact contDiff_pi.2 fun j => by fin_cases j <;> simp <;> fun_prop
  have hsmall : dimH (Set.range (singularCoeff F) ∪ Set.range (degenerateCoeff F)) <
      Module.finrank ℝ (Fin 4 → ℂ) := by
    have h6 : Module.finrank ℝ ((ℂ × ℂ) × ℂ) < Module.finrank ℝ (Fin 4 → ℂ) := by
      simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    rw [dimH_union]
    exact max_lt (((h1.restrict_scalars ℝ).of_le (by simp)).dimH_range_le.trans_lt
      (Nat.cast_lt.2 h6)) (((h2.restrict_scalars ℝ).of_le (by simp)).dimH_range_le.trans_lt
      (Nat.cast_lt.2 h6))
  obtain ⟨a, ha, hab⟩ :=
    mem_closure_iff_nhds.1 (dense_compl_of_dimH_lt_finrank hsmall 0) _ (ball_mem_nhds 0 hδ)
  exact ⟨a, mem_ball_zero_iff.1 ha, fun h => hab (.inl h), fun h => hab (.inr h)⟩

/-- Simple folds are isolated. -/
theorem finite_folds {G : ℂ × ℂ → ℂ} (hG : ContDiff ℂ ∞ G) (R : ℝ)
    (hfold : ∀ x, G x = 0 → fderiv ℂ G x (0, 1) = 0 → fderiv ℂ G x (1, 0) ≠ 0 ∧
      fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0) :
    {x | ‖x‖ ≤ R ∧ G x = 0 ∧ fderiv ℂ G x (0, 1) = 0}.Finite := by
  set S := {x | ‖x‖ ≤ R ∧ G x = 0 ∧ fderiv ℂ G x (0, 1) = 0}
  have hG' := contDiff_fderiv_apply_const hG (0, 1)
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) R).of_isClosed_subset ?_
      fun x hx => mem_closedBall_zero_iff.2 hx.1
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq hG.continuous continuous_const).inter
        (isClosed_eq hG'.continuous continuous_const))
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hS subset_rfl
  obtain ⟨-, hG0, hGη⟩ := hx
  obtain ⟨hζ, hηη⟩ := hfold x hG0 hGη
  let T := (fderiv ℂ G x).prod (fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x)
  have hT : HasFDerivAt (fun y => (G y, fderiv ℂ G y (0, 1))) T x :=
    ((hG.differentiable (by simp)) x).hasFDerivAt.prodMk
      ((hG'.differentiable (by simp)) x).hasFDerivAt
  have hker : LinearMap.ker T.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    have hsplit : v = v.1 • ((1, 0) : ℂ × ℂ) + v.2 • (0, 1) := by ext <;> simp
    have e1 : fderiv ℂ G x v = 0 := congrArg Prod.fst hv
    have e2 : fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x v = 0 := congrArg Prod.snd hv
    rw [hsplit, map_add, map_smul, map_smul, hGη, smul_zero, add_zero, smul_eq_mul] at e1
    have hv1 := (mul_eq_zero.1 e1).resolve_right hζ
    rw [hsplit, hv1, zero_smul, zero_add, map_smul, smul_eq_mul] at e2
    exact Prod.ext hv1 ((mul_eq_zero.1 e2).resolve_right hηη)
  obtain ⟨C, -, hC⟩ := T.toLinearMap.exists_antilipschitzWith hker
  obtain ⟨y, hy, hyne⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually
    (hT.eventually_ne (c := ((0 : ℂ), (0 : ℂ))) ⟨C, hC⟩)).exists
  exact hyne (Prod.ext hy.2.1 hy.2.2)

variable {m : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **A generic perturbation.**  A small perturbation has, as the function itself, zeros in a
fixed ball only and finitely many critical points of the projection to `ζ` there, all simple
folds. -/
theorem IsHalfspaceCLink.exists_perturbation (h : IsHalfspaceCLink F K) :
    ∃ R₀ : ℝ, (∀ x, -1 / 2 ≤ halfspaceHeight x → F x = 0 → ‖x‖ ≤ R₀) ∧
      ∀ ε > 0, ∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ∞ G ∧
      (∀ x, -1 / 2 ≤ halfspaceHeight x → G x = 0 → ‖x‖ ≤ R₀) ∧
      (∀ x, ‖x‖ ≤ R₀ + 1 → ‖G x - F x‖ ≤ ε ∧ ‖fderiv ℂ G x - fderiv ℂ F x‖ ≤ ε) ∧
      (∀ x, G x = 0 → fderiv ℂ G x (0, 1) = 0 → fderiv ℂ G x (1, 0) ≠ 0 ∧
        fderiv ℂ (fun y => fderiv ℂ G y (0, 1)) x (0, 1) ≠ 0) ∧
      {x | ‖x‖ ≤ R₀ ∧ G x = 0 ∧ fderiv ℂ G x (0, 1) = 0}.Finite := by
  obtain ⟨c, hc, R, hR⟩ := h.lower_bound
  refine ⟨max R 0, fun x hx h0 => le_of_not_gt fun hbig => ?_, fun ε hε => ?_⟩
  · have h1 := hR x hx ((le_max_left _ _).trans hbig.le)
    rw [h0, norm_zero] at h1
    exact h1.not_gt (by positivity)
  set M := max R 0 + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (le_max_right _ _)
  obtain ⟨a, ha, h1, h2⟩ := exists_generic_coeff h.contDiff
    (δ := min (c / 10) (ε / (4 * M ^ 2))) (lt_min (by positivity) (by positivity))
  have ha' : ∀ j, ‖a j‖ ≤ ‖a‖ := fun j => norm_le_pi_norm a j
  have hac : ‖a‖ < c / 10 := ha.trans_le (min_le_left _ _)
  have haε : ‖a‖ * (4 * M ^ 2) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (ha.le.trans (min_le_right _ _))
  refine ⟨perturbCurve F a, contDiff_perturbCurve h.contDiff a, fun x hx h0 => ?_,
    fun x hx => ⟨?_, ?_⟩, fun x h0 hη => perturbCurve_fold h.contDiff h1 h2 h0 hη,
    finite_folds (contDiff_perturbCurve h.contDiff a) _
      fun x h0 hη => perturbCurve_fold h.contDiff h1 h2 h0 hη⟩
  · by_contra hbig
    rw [not_le, max_lt_iff] at hbig
    have hF : c * (1 + ‖x.2‖) ^ 2 ≤ ‖F x‖ := hR x hx hbig.1.le
    have hζ : ‖x.1‖ ≤ (1 + ‖x.2‖) ^ 2 := by
      rw [halfspaceHeight] at hx
      nlinarith [(le_abs_self x.2.im).trans (Complex.abs_im_le_norm x.2), norm_nonneg x.2,
        sq_nonneg (‖x.1‖ - 1)]
    rw [perturbCurve, add_eq_zero_iff_eq_neg] at h0
    rw [h0, norm_neg] at hF
    have e : ‖a 0 + a 1 * x.2 + a 2 * x.2 ^ 2 + a 3 * x.1‖ ≤ ‖a‖ * 1 + ‖a‖ * ‖x.2‖ +
        ‖a‖ * ‖x.2‖ ^ 2 + ‖a‖ * (1 + ‖x.2‖) ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add₃_le).trans ?_) ?_)
      · rw [norm_mul, norm_mul, norm_pow, mul_one]
        gcongr <;> exact ha' _
      · rw [norm_mul]
        exact mul_le_mul (ha' 3) hζ (norm_nonneg _) (norm_nonneg a)
    have hpos : 0 < (1 + ‖x.2‖) ^ 2 := by positivity
    nlinarith [norm_nonneg a, norm_nonneg x.2]
  · have hx1 : ‖x.1‖ ≤ M := (norm_fst_le x).trans hx
    have hx2 : ‖x.2‖ ≤ M := (norm_snd_le x).trans hx
    rw [perturbCurve, add_sub_cancel_left]
    refine ((norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    refine le_trans (b := ‖a‖ * M ^ 2 + ‖a‖ * M ^ 2 + ‖a‖ * M ^ 2 + ‖a‖ * M ^ 2) ?_ (by linarith)
    have hM2 : M ≤ M ^ 2 := by nlinarith
    gcongr
    · nlinarith [ha' 0, norm_nonneg a]
    · exact ha' 1
    · exact hx2.trans hM2
    · exact ha' 2
    · exact ha' 3
    · exact hx1.trans hM2
  · rw [(hasFDerivAt_perturbCurve h.contDiff a x).fderiv, add_sub_cancel_left]
    have hx2 : ‖x.2‖ ≤ M := (norm_snd_le x).trans hx
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    calc ‖a 3 * v.1 + (a 1 + 2 * a 2 * x.2) * v.2‖
        ≤ ‖a 3‖ * ‖v.1‖ + (‖a 1‖ + 2 * ‖a 2‖ * ‖x.2‖) * ‖v.2‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          gcongr
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ ‖a‖ * ‖v‖ + (‖a‖ + 2 * ‖a‖ * M) * ‖v‖ := by
          gcongr <;> first | exact ha' _ | exact norm_fst_le v | exact norm_snd_le v
      _ ≤ ε * ‖v‖ := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ haε) (norm_nonneg v)
          nlinarith [mul_nonneg (norm_nonneg a)
            (show 0 ≤ 4 * M ^ 2 - (2 + 2 * M) by nlinarith)]

end Knot

end
