import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Functions of self-adjoint operators: intertwiners, continuity and compactness

Continuous functions of self-adjoint operators on Hilbert spaces are carried along by real-linear
maps that intertwine the operators, such as antiunitary ones, and depend continuously on the
operator. A function of an operator is compact if it vanishes where a compact function of the
operator does.

## Main results

* `FurtherNotions.map_cfc_of_intertwine`: functions of intertwined operators are intertwined.
* `FurtherNotions.continuous_cfc_operator`: functions of operators are continuous in the operator.
* `FurtherNotions.isCompactOperator_cfc`: the compactness of functions of an operator.
-/

open Polynomial

noncomputable section

namespace FurtherNotions

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The spectral values of an operator are bounded by its norm. -/
theorem abs_le_norm_of_mem_spectrum {A : H →L[ℂ] H} {t : ℝ} (ht : t ∈ spectrum ℝ A) :
    |t| ≤ ‖A‖ :=
  (spectrum.norm_le_norm_mul_of_mem ht).trans
    (mul_le_of_le_one_right (norm_nonneg A) ContinuousLinearMap.norm_id_le)

/-- A function of a self-adjoint operator is close to a polynomial of it if the function is close
to the polynomial on a large interval. -/
theorem norm_cfc_sub_aeval_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : Continuous f) {M ε : ℝ} (hM : ‖A‖ ≤ M) (hε : 0 ≤ ε) {p : ℝ[X]}
    (hp : ∀ t ∈ Set.Icc (-M) M, |p.eval t - f t| ≤ ε) : ‖cfc f A - aeval A p‖ ≤ ε := by
  rw [← cfc_polynomial p A hA, ← cfc_sub f p.eval A hf.continuousOn p.continuous.continuousOn]
  refine norm_cfc_le hε fun t ht => ?_
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hp t (abs_le.1 ((abs_le_norm_of_mem_spectrum ht).trans hM))

/-- **Functions of intertwined operators are intertwined**, also by maps that are only linear over
the real numbers. -/
theorem map_cfc_of_intertwine {A : H →L[ℂ] H} {A' : H' →L[ℂ] H'} (hA : IsSelfAdjoint A)
    (hA' : IsSelfAdjoint A') {W : H →L[ℝ] H'} (h : ∀ v, W (A v) = A' (W v)) {f : ℝ → ℝ}
    (hf : Continuous f) (v : H) : W (cfc f A v) = cfc f A' (W v) := by
  have hpow : ∀ (n : ℕ) v, W ((A ^ n) v) = (A' ^ n) (W v) := fun n => by
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ, pow_succ, mul_apply_eq_comp, ih, h]; rfl
  have hpoly : ∀ (p : ℝ[X]) v, W (aeval A p v) = aeval A' p (W v) := fun p v => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_apply, hp, hq]
    | monomial n a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (map_smul W a _).trans (congrArg (a • ·) (hpow n v))
  refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  set M := max ‖A‖ ‖A'‖
  set δ := ε / ((‖W‖ + 1) * (‖v‖ + 1) * 2) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn δ hδ0
  have h₁ := norm_cfc_sub_aeval_le hA hf (le_max_left ‖A‖ ‖A'‖) hδ0.le fun t ht => (hp t ht).le
  have h₂ := norm_cfc_sub_aeval_le hA' hf (le_max_right ‖A‖ ‖A'‖) hδ0.le fun t ht => (hp t ht).le
  have e : W (cfc f A v) - cfc f A' (W v) =
      W ((cfc f A - aeval A p) v) - (cfc f A' - aeval A' p) (W v) := by
    simp only [sub_apply, map_sub, hpoly]
    abel
  have h₃ : ‖W ((cfc f A - aeval A p) v)‖ ≤ ‖W‖ * (δ * ‖v‖) :=
    (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((cfc f A - aeval A p).le_opNorm v).trans (by gcongr)) (norm_nonneg W))
  have h₄ : ‖(cfc f A' - aeval A' p) (W v)‖ ≤ δ * (‖W‖ * ‖v‖) :=
    ((cfc f A' - aeval A' p).le_opNorm _).trans (mul_le_mul h₂ (W.le_opNorm v) (norm_nonneg _)
      hδ0.le)
  rw [e, zero_add]
  refine (norm_sub_le _ _).trans ((add_le_add h₃ h₄).trans ?_)
  have h₅ : ‖W‖ * ‖v‖ ≤ (‖W‖ + 1) * (‖v‖ + 1) := by
    gcongr <;> linarith
  calc ‖W‖ * (δ * ‖v‖) + δ * (‖W‖ * ‖v‖) = 2 * δ * (‖W‖ * ‖v‖) := by ring
    _ ≤ 2 * δ * ((‖W‖ + 1) * (‖v‖ + 1)) := by gcongr
    _ = ε := by rw [hδ]; field_simp

/-- Functions of a self-adjoint operator are continuous in the operator. -/
theorem continuous_cfc_operator {X : Type*} [TopologicalSpace X] {A : X → H →L[ℂ] H}
    (hc : Continuous A) (hA : ∀ x, IsSelfAdjoint (A x)) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x => cfc f (A x) :=
  Continuous.cfc_of_mem_nhdsSet (s := Set.univ) f Filter.univ_mem hc hA hf.continuousOn

/-- **A function of an operator is compact if it vanishes where a compact function of the operator
vanishes.** -/
theorem isCompactOperator_cfc {A : H →L[ℂ] H} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : IsCompactOperator (cfc g A : H →L[ℂ] H))
    (hfg : ∀ t, g t = 0 → f t = 0) : IsCompactOperator (cfc f A : H →L[ℂ] H) := by
  have hcl : IsClosed {B : H →L[ℂ] H | IsCompactOperator B} := isClosed_setOfPred_isCompactOperator
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  obtain ⟨m, hm, hmf⟩ : ∃ m > 0, ∀ t ∈ spectrum ℝ A, |g t| < m → |f t| < δ / 2 := by
    have hK : IsCompact (spectrum ℝ A ∩ {t | δ / 2 ≤ |f t|}) :=
      (spectrum.isCompact A).inter_right (isClosed_le continuous_const hf.abs)
    rcases Set.eq_empty_or_nonempty (spectrum ℝ A ∩ {t | δ / 2 ≤ |f t|}) with he | hne
    · exact ⟨1, one_pos, fun t ht _ => not_le.1 fun hl => he.subset ⟨ht, hl⟩⟩
    · obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hne hg.abs.continuousOn
      refine ⟨|g s|, abs_pos.2 fun h0 => ?_, fun t ht hlt => not_le.1 fun hl =>
        not_le.2 hlt (hmin ⟨ht, hl⟩)⟩
      have := hs.2
      simp only [Set.mem_ofPred_eq, hfg s h0, abs_zero] at this
      linarith
  have hd : ∀ t, max (g t ^ 2) (m ^ 2) ≠ 0 := fun t => (lt_max_of_lt_right (by positivity)).ne'
  have hq : Continuous fun t => f t * g t / max (g t ^ 2) (m ^ 2) :=
    (hf.mul hg).div ((hg.pow 2).max continuous_const) hd
  have hgq : Continuous fun t => g t * (f t * g t / max (g t ^ 2) (m ^ 2)) := hg.mul hq
  refine ⟨cfc g A * cfc (fun t => f t * g t / max (g t ^ 2) (m ^ 2)) A, h.comp_clm _, ?_⟩
  rw [← cfc_mul g _ A hg.continuousOn hq.continuousOn, dist_eq_norm,
    ← cfc_sub f _ A hf.continuousOn hgq.continuousOn]
  refine (norm_cfc_le (half_pos hδ).le fun t ht => ?_).trans_lt (half_lt_self hδ)
  rw [Real.norm_eq_abs]
  rcases lt_or_ge |g t| m with hl | hl
  · have h₀ : 0 ≤ max (g t ^ 2) (m ^ 2) := le_max_of_le_left (sq_nonneg _)
    have h₁ : 0 ≤ g t ^ 2 / max (g t ^ 2) (m ^ 2) := div_nonneg (sq_nonneg _) h₀
    have h₂ : g t ^ 2 / max (g t ^ 2) (m ^ 2) ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) h₀
    calc |f t - g t * (f t * g t / max (g t ^ 2) (m ^ 2))| =
          |f t| * |1 - g t ^ 2 / max (g t ^ 2) (m ^ 2)| := by rw [← abs_mul]; ring_nf
      _ ≤ |f t| * 1 := by
          gcongr
          rw [abs_le]
          constructor <;> linarith
      _ ≤ δ / 2 := by rw [mul_one]; exact (hmf t ht hl).le
  · have h₁ : m ^ 2 ≤ g t ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hm])
    have h₂ : g t ≠ 0 := fun h0 => by rw [h0, abs_zero] at hl; linarith
    rw [max_eq_left h₁, show f t - g t * (f t * g t / g t ^ 2) = 0 by field_simp; ring, abs_zero]
    exact (half_pos hδ).le

end FurtherNotions

end
