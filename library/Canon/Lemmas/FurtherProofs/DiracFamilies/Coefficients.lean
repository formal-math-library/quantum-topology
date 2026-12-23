/-
Families of smooth coefficients with bounded derivatives preserve local Sobolev bounds.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Linearisation
import Canon.Lemmas.Analysis.DiracSystem.Smooth

/-!
# Families of coefficients

A family of coefficients whose derivatives are bounded on compact sets, uniformly along the
family, carries families bounded in a local Sobolev norm to such families.  The error of
linearising a smooth coefficient in a parameter is such a family once it is divided by the square
of the increment.

## Main results

* `DiracSystem.IsBddSobolev.clm_apply_family`: multiplication with a family of coefficients.
* `DiracSystem.exists_norm_derivList_linearisation_le`: the error of linearisation.
* `DiracSystem.IsBddSobolev.linearisation_clm_apply`: multiplication with that error.
-/

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {α : Type*} {ι : Type*} {v : ι → E} {U : Set E}

/-- Functions that agree on an open set have the same derivatives there. -/
theorem eqOn_derivList (hU : IsOpen U) {f g : E → F} (h : EqOn f g U) (L : List ι) :
    EqOn (derivList v L f) (derivList v L g) U := by
  induction L generalizing f g with
  | nil => exact h
  | cons i L ih =>
    exact ih fun x hx => congrArg (fun A : E →L[ℝ] F => A (v i))
      (Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h))

/-- **A bounded family of coefficients preserves boundedness.** -/
theorem IsBddSobolev.clm_apply_family [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (hU : IsOpen U) {k : ℕ} {u : α → E → F}
    (hu : IsBddSobolev μ v U k u) {a : α → E → F →L[ℝ] F'} (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U)
    (hb : ∀ L : List ι, ∀ K, IsCompact K → K ⊆ U →
      ∃ M, ∀ n, ∀ x ∈ K, ‖derivList v L (a n) x‖ ≤ M) :
    IsBddSobolev μ v U k fun n x => a n x (u n x) := by
  have base : ∀ {u : α → E → F} {a : α → E → F →L[ℝ] F'}, (∀ n, ContDiffOn ℝ ∞ (u n) U) →
      IsLocBdd μ 2 U u → (∀ n, ContDiffOn ℝ ∞ (a n) U) →
      (∀ K, IsCompact K → K ⊆ U → ∃ M, ∀ n, ∀ x ∈ K, ‖a n x‖ ≤ M) →
      (∀ n, ContDiffOn ℝ ∞ (fun x => a n x (u n x)) U) ∧
        IsLocBdd μ 2 U fun n x => a n x (u n x) := fun hu hub ha hab =>
    ⟨fun n => (ha n).clm_apply (hu n), hub.of_norm_le
      (fun n => ((ha n).clm_apply (hu n)).continuousOn) fun K hK hKU =>
        (hab K hK hKU).imp fun M hM n x hx => ((_ : F →L[ℝ] F').le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM n x hx) (norm_nonneg _))⟩
  induction k generalizing u a with
  | zero => exact base hu.1 hu.2 ha (hb [])
  | succ k ih =>
    refine ⟨base hu.1.1 hu.1.2 ha (hb []), fun i => ?_⟩
    exact ((ih hu.of_succ (fun n => contDiffOn_fderiv_apply hU (ha n) (v i))
      fun L => hb (i :: L)).add hU (ih (hu.2 i) ha hb)).congr hU
      fun n x hx => (fderiv_clm_apply_on hU (ha n) (hu.1.1 n) hx (v i)).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {V B : Set P}

/-- **The error of linearising in the parameter is quadratic with all derivatives.** -/
theorem exists_norm_derivList_linearisation_le (hV : IsOpen V) (hU : IsOpen U) {g : P × E → F}
    (hg : ContDiffOn ℝ ∞ g (V ×ˢ U)) (hB : IsCompact B) (hBc : Convex ℝ B) (hBV : B ⊆ V)
    {p q : α → P} (hp : ∀ n, p n ∈ B) (hq : ∀ n, q n ∈ B) {s : α → ℝ} {M : ℝ}
    (hs : ∀ n, |s n| * ‖q n - p n‖ ^ 2 ≤ M) (L : List ι) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ C, ∀ n, ∀ x ∈ K, ‖derivList v L
      (fun x => s n • (g (q n, x) - g (p n, x) - fderiv ℝ g (p n, x) (q n - p n, 0))) x‖ ≤ C := by
  have hVU := hV.prod hU
  induction L generalizing g with
  | nil =>
    obtain ⟨C, hC0, hC⟩ := exists_norm_linearisation_le hV hU hg hB hBc hBV hK hKU
    refine ⟨C * M, fun n x hx => ?_⟩
    rw [derivList, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hC _ (hp n) _ (hq n) x hx) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs n) hC0
  | cons i L ih =>
    refine (ih (contDiffOn_fderiv_apply hVU hg (0, v i))).imp fun C hC n x hx => ?_
    refine (congrArg norm (eqOn_derivList hU (fun x hx => ?_) L (hKU hx))).trans_le (hC n x hx)
    have key : ∀ {f : P × E → F}, ContDiffOn ℝ ∞ f (V ×ˢ U) → ∀ r ∈ B,
        HasFDerivAt (fun y => f (r, y))
          ((fderiv ℝ f (r, x)).comp (ContinuousLinearMap.inr ℝ P E)) x := fun hf r hr =>
      ((hf.differentiableOn (by simp)).differentiableAt
        (hVU.mem_nhds ⟨hBV hr, hx⟩)).hasFDerivAt.comp x
        ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
    have h3 := (((key hg _ (hq n)).sub (key hg _ (hp n))).sub
      (key (contDiffOn_fderiv_apply hVU hg (q n - p n, 0)) _ (hp n))).const_smul (s n)
    refine (congrArg (fun A : E →L[ℝ] F => A (v i)) h3.fderiv).trans ?_
    simp [fderiv_fderiv_apply_comm hVU hg (show (p n, x) ∈ V ×ˢ U from ⟨hBV (hp n), hx⟩)
      (q n - p n, 0) (0, v i)]

/-- **The error of linearising a coefficient preserves boundedness**, divided by the square of the
increment. -/
theorem IsBddSobolev.linearisation_clm_apply [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (hV : IsOpen V) (hU : IsOpen U) {g : P × E → F →L[ℝ] F'}
    (hg : ContDiffOn ℝ ∞ g (V ×ˢ U)) (hB : IsCompact B) (hBc : Convex ℝ B) (hBV : B ⊆ V) {p : P}
    (hp : p ∈ B) {q : α → P} (hq : ∀ n, q n ∈ B) {k : ℕ} {u : α → E → F}
    (hu : IsBddSobolev μ v U k u) : IsBddSobolev μ v U k fun n x =>
      ((‖q n - p‖ ^ 2)⁻¹ • (g (q n, x) - g (p, x) - fderiv ℝ g (p, x) (q n - p, 0))) (u n x) := by
  have hline : ∀ {f : P × E → F →L[ℝ] F'}, ContDiffOn ℝ ∞ f (V ×ˢ U) → ∀ r ∈ B,
      ContDiffOn ℝ ∞ (fun x => f (r, x)) U :=
    fun hf r hr => hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hBV hr, hx⟩
  refine hu.clm_apply_family hU (a := fun n x =>
    (‖q n - p‖ ^ 2)⁻¹ • (g (q n, x) - g (p, x) - fderiv ℝ g (p, x) (q n - p, 0)))
    (fun n => (((hline hg _ (hq n)).sub (hline hg _ hp)).sub
      (hline (contDiffOn_fderiv_apply (hV.prod hU) hg _) _ hp)).const_smul _) fun L K hK hKU =>
    exists_norm_derivList_linearisation_le hV hU hg hB hBc hBV (p := fun _ => p) (q := q) (M := 1)
      (fun _ => hp) hq (fun n => ?_) L hK hKU
  rw [abs_of_nonneg (by positivity)]
  exact inv_mul_le_one

end DiracSystem
