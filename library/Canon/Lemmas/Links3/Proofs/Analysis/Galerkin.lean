/-
Galerkin approximations of quasilinear systems on the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Approximation
import Canon.Published3.Analysis.Galerkin
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Galerkin approximations on the torus

The proofs on quasilinear systems on the torus write the Galerkin method for the components of the
unknown function one by one, for a time interval that begins at any `a`.

## Main results

* `Published3.Links.Galerkin.galerkinField_eq`: the vector field of the method.
* `Published3.Links.Galerkin.isApproximation_iff`: the approximate solutions.
-/

open MeasureTheory Set Parabolic
open scoped ContDiff

noncomputable section

namespace Published3.Links.Galerkin

section Span

variable {X κ : Type*} [Fintype κ] {e : κ → X → ℝ}

/-- The coefficient of a linear combination of independent functions is a linear combination of its
values. -/
theorem exists_evaluation [DecidableEq κ] (he : LinearIndependent ℝ e) (k : κ) :
    ∃ A : X →₀ ℝ, ∀ l, (A.sum fun x r => r * e l x) = if l = k then 1 else 0 := by
  have hs : Submodule.span ℝ (range fun x l => e l x) = ⊤ := by
    by_contra h
    obtain ⟨f, hf, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hc := Fintype.linearIndependent_iff.1 he (fun l => f fun j => if l = j then 1 else 0)
      (funext fun x => by
        have := LinearMap.mem_ker.1 (hl (Submodule.subset_span ⟨x, rfl⟩))
        rw [LinearMap.pi_apply_eq_sum_univ f] at this
        simpa [mul_comm] using this)
    exact hf (LinearMap.ext fun x => by simp [LinearMap.pi_apply_eq_sum_univ f x, hc])
  obtain ⟨A, hA⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hs ▸ Submodule.mem_top : (Pi.single k 1 : κ → ℝ) ∈ Submodule.span ℝ (range fun x l => e l x))
  refine ⟨A, fun l => ?_⟩
  simpa [Finsupp.sum, Pi.single_apply] using congrFun hA l

/-- A curve of functions that starts in the span of independent functions and has its velocity there
stays in the span, and its coefficients have the coefficients of the velocity as derivatives. -/
theorem exists_coefficients (he : LinearIndependent ℝ e) {a b : ℝ} {V : ℝ → X → ℝ} {c₀ : κ → ℝ}
    {q : ℝ → κ → ℝ} (h₀ : ∀ x, V a x = ∑ k, c₀ k * e k x)
    (h : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => V s x) (∑ k, q t k * e k x) (Icc a b) t) :
    ∃ c : ℝ → κ → ℝ, c a = c₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt c (q t) (Icc a b) t ∧
      ∀ x, V t x = ∑ k, c t k * e k x := by
  classical
  choose A hA using exists_evaluation he
  let c : ℝ → κ → ℝ := fun t k => c₀ k + (A k).sum fun x r => r * (V t x - V a x)
  have hc : ∀ t ∈ Icc a b, HasDerivWithinAt c (q t) (Icc a b) t := fun t ht =>
    hasDerivWithinAt_pi.2 fun k => by
      have h1 : HasDerivWithinAt (fun s => c s k)
          ((A k).sum fun x r => r * ∑ l, q t l * e l x) (Icc a b) t :=
        (HasDerivWithinAt.fun_sum fun x _ =>
          ((h t ht x).sub_const (V a x)).const_mul (A k x)).const_add (c₀ k)
      refine h1.congr_deriv ?_
      have h2 : ∀ l, q t l * (A k).sum (fun x r => r * e l x) = if l = k then q t l else 0 :=
        fun l => by rw [hA, mul_ite, mul_one, mul_zero]
      simp only [Finsupp.sum, Finset.mul_sum] at h2 ⊢
      rw [Finset.sum_comm]
      calc _ = ∑ l, if l = k then q t l else 0 := Finset.sum_congr rfl fun l _ =>
            (Finset.sum_congr rfl fun x _ => by ring).trans (h2 l)
        _ = q t k := by simp
  have hca : c a = c₀ := funext fun k => by simp [c]
  refine ⟨c, hca, fun t ht => ⟨hc t ht, fun x => ?_⟩⟩
  have h1 : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => V s x - ∑ k, c s k * e k x) 0 (Icc a b) s :=
    fun s hs => ((h s hs x).sub (HasDerivWithinAt.fun_sum fun k _ =>
      (hasDerivWithinAt_pi.1 (hc s hs) k).mul_const (e k x))).congr_deriv (sub_self _)
  have h2 := constant_of_derivWithin_zero (fun s hs => (h1 s hs).differentiableWithinAt)
    (fun s hs => (h1 s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc (hs.1.trans_lt hs.2) s (Ico_subset_Icc_self hs))) t ht
  rw [hca, h₀, sub_self] at h2
  exact sub_eq_zero.1 h2

end Span

variable {d m L : ℕ} (S : QuasilinearSystem d m L)

/-- The right-hand side of a quasilinear system, for functions with values in `ℝᵐ`. -/
def rightSide (t : ℝ) (u : (Fin d → ℝ) → Fin m → ℝ) (x : Fin d → ℝ) (i : Fin m) : ℝ :=
  S.rhs t (fun j y => u y j) i x

variable {S}

/-- **The vector field** of the Galerkin method. -/
theorem galerkinField_eq (hS : S.IsAdmissible) {ι : Type*} [Fintype ι] {e : ι → (Fin d → ℝ) → ℝ}
    (he : ∀ k, ContDiff ℝ ∞ (e k)) (t : ℝ) (c : Fin m → ι → ℝ) (i : Fin m) (k : ι) :
    S.galerkinField e t c i k = Published3.galerkinField (volume.restrict (cube d)) e (rightSide S)
      t (fun k j => c j k) k i := by
  have hU : (fun j y => (∑ l, e l y • fun j => c j l) j) = fun j => synth e (c j) := by
    funext j y
    simp [synth, mul_comm]
  rw [Published3.galerkinField, eval_integral]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.smul_apply, rightSide, hU, smul_eq_mul, mul_comm]
  · intro j
    simp only [Pi.smul_apply, rightSide, hU, smul_eq_mul]
    exact ((he k).continuous.mul (S.contDiff_rhs hS t (fun j => contDiff_synth he _)
      j).continuous).continuousOn.integrableOn_compact isCompact_cube

/-- The waves up to a level are independent. -/
theorem linearIndependent_waves (d n : ℕ) : LinearIndependent ℝ (waves d n) :=
  Fintype.linearIndependent_iff.2 fun g hg q => by
    have h := sob_zero_synth_trigFun n g
    rw [synth_eq_sum, hg] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg (g q)).1
      (h.symm.trans (by simp [sob])) q (Finset.mem_univ q)
    exact (pow_eq_zero_iff two_ne_zero).1 h'

/-- The waves up to a level are orthonormal on the cube. -/
theorem orthonormal_waves (d n : ℕ) :
    ∃ h : ∀ q, MemLp (waves d n q) 2 (volume.restrict (cube d)),
      Orthonormal ℝ fun q => (h q).toLp (waves d n q) := by
  have h : ∀ q, MemLp (waves d n q) 2 (volume.restrict (cube d)) := fun q =>
    (memLp_two_iff_integrable_sq (contDiff_waves q).continuous.aestronglyMeasurable).2
      (((contDiff_waves q).continuous.pow 2).continuousOn.integrableOn_compact isCompact_cube)
  refine ⟨h, orthonormal_iff_ite.2 fun p q => ?_⟩
  have e : inner ℝ ((h p).toLp (waves d n p)) ((h q).toLp (waves d n q)) =
      ∫ x in cube d, trigFun p.1 x * trigFun q.1 x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h p).coeFn_toLp, (h q).coeFn_toLp] with x hp hq
    rw [hp, hq, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  simp only [e, integral_trigFun_mul_trigFun, Subtype.ext_iff]

/-- A derivative within an interval, for a time that begins at zero. -/
theorem hasDerivWithinAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b t : ℝ}
    {c : ℝ → F} {c' : F} : HasDerivWithinAt (fun s => c (a + s)) c' (Icc 0 (b - a)) t ↔
      HasDerivWithinAt c c' (Icc a b) (a + t) := by
  constructor <;> intro h
  · have h1 := HasDerivWithinAt.scomp_of_eq (a + t) (h := fun s => s - a) (s := Icc a b) h
      ((hasDerivWithinAt_id _ _).sub_const a) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by ring)
    simpa [Function.comp_def] using h1
  · have h1 := HasDerivWithinAt.scomp t (h := fun s => a + s) (s := Icc 0 (b - a)) h
      ((hasDerivWithinAt_id _ _).const_add a) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    simpa [Function.comp_def] using h1

/-- **Approximate solutions.**  For smooth periodic functions, the approximations of the proofs on
the interval from `a` to `b` are the Galerkin approximations for the trigonometric functions up to a
level, after the time has been shifted by `a`. -/
theorem isApproximation_iff (hS : S.IsAdmissible) {a b : ℝ} (hab : a ≤ b)
    {U₀ : Fin m → (Fin d → ℝ) → ℝ} (hU₀ : ∀ i, Continuous (U₀ i)) (n : ℕ)
    {V : ℝ → Fin m → (Fin d → ℝ) → ℝ} (hV : ∀ t i, IsPeriodic (V t i) ∧ ContDiff ℝ ∞ (V t i)) :
    S.IsApproximation a b U₀ n V ↔ IsGalerkinApproximation (volume.restrict (cube d)) (waves d n)
      (fun t => rightSide S (a + t)) (Icc 0 (b - a)) (fun x i => U₀ i x)
      (fun t x i => V (a + t) i x) := by
  have hinit (k) (i : Fin m) : (∫ x in cube d, waves d n k x • fun i => U₀ i x) i =
      coef (waves d n) (U₀ i) k := by
    rw [eval_integral]
    · exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
    · exact fun j => ((contDiff_waves k).continuous.mul
        (hU₀ j)).continuousOn.integrableOn_compact isCompact_cube
  have hint {f : (Fin d → ℝ) → Fin m → ℝ} (hf : Continuous f) (k) :
      Integrable (fun x => waves d n k x • f x) (volume.restrict (cube d)) :=
    ((contDiff_waves k).continuous.smul hf).continuousOn.integrableOn_compact isCompact_cube
  constructor
  · intro h
    choose c hca hc using fun i => exists_coefficients (linearIndependent_waves d n)
      (V := fun t => V t i) (c₀ := coef (waves d n) (U₀ i))
      (q := fun t => coef (waves d n) (S.rhs t (V t) i)) (a := a) (b := b)
      (fun x => by rw [h.initial, ← synth_coef_trigFun]; rfl)
      (fun t ht x => by
        have := h.equation i [] t ht x
        rwa [← synth_coef_trigFun] at this)
    refine ⟨⟨ordConnected_Icc, isLeast_Icc (sub_nonneg.2 hab)⟩, orthonormal_waves d n,
      hint (continuous_pi hU₀), fun t _ => hint (continuous_pi fun i =>
        (S.contDiff_rhs hS (a + t) (fun j => (hV (a + t) j).2) i).continuous),
      fun t k i => c i (a + t) k, fun k => funext fun i => ?_, fun t ht => ?_⟩
    · simp only [hinit, add_zero, hca]
    · have ht' : a + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hVt : V (a + t) = fun j => synth (waves d n) (c j (a + t)) :=
        funext fun j => funext fun x => (hc j _ ht').2 x
      refine ⟨hasDerivWithinAt_pi.2 fun k => hasDerivWithinAt_pi.2 fun i => ?_,
        funext fun x => funext fun i => ?_⟩
      · have h1 := hasDerivWithinAt_shift.2 (hasDerivWithinAt_pi.1 (hc i _ ht').1 k)
        refine h1.congr_deriv ?_
        rw [hVt]
        exact galerkinField_eq hS contDiff_waves (a + t) (fun j => c j (a + t)) i k
      · simpa [mul_comm] using (hc i _ ht').2 x
  · rintro ⟨-, -, -, -, C, hC0, hC⟩
    have h := QuasilinearSystem.isApproximation_of_galerkin hS n (a := a) (b := b) (U₀ := U₀)
      (c := fun t i k => C (t - a) k i)
      (funext fun i => funext fun k => by rw [sub_self, hC0, hinit])
      fun t ht => by
        have h1 := (hC (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
        refine hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun k => ?_
        have h2 := hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 h1 k) i
        have h3 := (hasDerivWithinAt_shift (a := a) (b := b) (t := t - a)
          (c := fun s => C (s - a) k i)).1 (by simpa only [add_sub_cancel_left] using h2)
        rw [add_sub_cancel] at h3
        rw [galerkinField_eq hS contDiff_waves]
        simpa only [Published3.galerkinField, add_sub_cancel] using h3
    have hVt : ∀ t ∈ Icc a b, V t = fun i => synth (waves d n) fun k => C (t - a) k i :=
      fun t ht => by
        have h1 := (hC (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
        funext i x
        simpa [synth, mul_comm] using congrFun (congrFun h1 x) i
    exact
      { smooth := hV
        initial := fun i => by rw [hVt a (left_mem_Icc.2 hab)]; exact h.initial i
        continuous := fun i l => (h.continuous i l).congr fun q hq => by
          simp only [hVt q.1 hq.1]
        continuous_deriv := fun i l x => (h.continuous_deriv i l x).congr fun t ht => by
          simp only [hVt t ht]
        equation := fun i l t ht x => by
          have h1 := (h.equation i l t ht x).congr (f₁ := fun s => pdl l (V s i) x)
            (fun s hs => by simp only [hVt s hs]) (by simp only [hVt t ht])
          simpa only [hVt t ht] using h1 }

end Published3.Links.Galerkin
