/-
Families of holomorphic functions whose Taylor coefficients vanish.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Word
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The Taylor coefficients of a family

The Taylor coefficients of a smooth family of holomorphic functions have derivatives in the
parameter, the Taylor coefficients of the derivative.  If the derivatives in some of the parameters
are all the polynomials of degree less than `M`, then these parameters can be chosen, as smooth
functions of the others, so that the functions vanish at zero to the order `M`.

## Main results

* `LaszloRoute.fderiv_taylorRemainder`: the derivatives of the Taylor coefficients;
* `LaszloRoute.exists_eq_pow_smul`: the choice of the parameters.
-/

noncomputable section

open Filter Set Topology FurtherTheory.Faithful
open scoped ContDiff

namespace LaszloRoute

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {x₀ y : E} {f : E → ℂ → V} {F : E × ℂ → V} {δ : ℝ} {M : ℕ}

/-- The derivative of a smooth function in a parameter is continuous in the point. -/
theorem continuousAt_fderiv_param (hF : ContDiffAt ℝ ∞ F (x₀, 0)) :
    (∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℝ (fun x => F (x, s)) x₀) ∧
      ContinuousAt (fun s => fderiv ℝ (fun x => F (x, s)) x₀ y) 0 := by
  have hc : ContinuousAt (fun s : ℂ => (x₀, s)) 0 := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℝ F (x₀, s) :=
    hc.eventually (((hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun q hq => hq.differentiableAt one_ne_zero)
  have h2 : ∀ s, DifferentiableAt ℝ F (x₀, s) →
      HasFDerivAt (fun x => F (x, s)) ((fderiv ℝ F (x₀, s)).comp (.inl ℝ E ℂ)) x₀ := fun s hs =>
    hs.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left x₀ s)
  refine ⟨h1.mono fun s hs => (h2 s hs).differentiableAt, ?_⟩
  have h3 : ContinuousAt (fun s : ℂ => fderiv ℝ F (x₀, s)) 0 :=
    (hF.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun s : ℂ => (x₀, s)) hc
  exact (h3.clm_apply continuousAt_const).congr (h1.mono fun s hs =>
    (congrArg (· y) (h2 s hs).fderiv).symm)

/-- The remainders of a function that vanishes near zero. -/
theorem taylorRemainder_eventuallyEq_zero {f : ℂ → V} (hf : ∀ᶠ s in 𝓝 0, f s = 0) (m : ℕ) :
    ∀ᶠ s in 𝓝 0, taylorRemainder f m s = 0 := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    filter_upwards [ih] with s hs
    rw [taylorRemainder, Function.iterate_succ_apply', ← taylorRemainder]
    rcases eq_or_ne s 0 with rfl | h0
    · rw [dslope_same]
      exact (EventuallyEq.deriv_eq (f := fun _ => (0 : V)) ih).trans (deriv_const 0 0)
    · rw [dslope_of_ne _ h0, slope_def_module, hs, ih.self_of_nhds, sub_self]
      exact smul_zero _

variable [CompleteSpace V]

/-- The remainders of a smooth family of holomorphic functions are smooth. -/
theorem contDiffAt_taylorRemainder (hf : ContDiffAt ℝ ∞ (fun q : E × ℂ => f q.1 q.2) (x₀, 0))
    (hδ : 0 < δ) (hd : ∀ᶠ x in 𝓝 x₀, DifferentiableOn ℂ (f x) (Metric.ball 0 δ)) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × ℂ => taylorRemainder (f q.1) m q.2) (x₀, 0) :=
  (isSmoothWithin_taylorRemainder (R := univ) hf.isSmoothWithin hδ (by rwa [nhdsWithin_univ])
    m).1.contDiffAt (by simp)

/-- **The derivatives of the Taylor coefficients** in a parameter, if the derivative of the family
is a polynomial. -/
theorem fderiv_taylorRemainder (hf : ContDiffAt ℝ ∞ (fun q : E × ℂ => f q.1 q.2) (x₀, 0))
    (hδ : 0 < δ) (hd : ∀ᶠ x in 𝓝 x₀, DifferentiableOn ℂ (f x) (Metric.ball 0 δ)) {c : ℕ → V}
    (hv : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      fderiv ℝ (fun x => f x s) x₀ y = ∑ k ∈ Finset.range M, s ^ k • c k) (m : ℕ) :
    ∀ᶠ s in 𝓝 (0 : ℂ), fderiv ℝ (fun x => taylorRemainder (f x) m s) x₀ y =
      ∑ k ∈ Finset.range (M - m), s ^ k • c (m + k) := by
  have key : ∀ m, (∀ᶠ s in 𝓝[≠] (0 : ℂ), fderiv ℝ (fun x => taylorRemainder (f x) m s) x₀ y =
      ∑ k ∈ Finset.range (M - m), s ^ k • c (m + k)) →
        ∀ᶠ s in 𝓝 (0 : ℂ), fderiv ℝ (fun x => taylorRemainder (f x) m s) x₀ y =
          ∑ k ∈ Finset.range (M - m), s ^ k • c (m + k) := fun m hm => by
    have h1 := (continuousAt_fderiv_param (y := y) (contDiffAt_taylorRemainder hf hδ hd m)).2
    have h2 : ContinuousAt (fun s : ℂ => ∑ k ∈ Finset.range (M - m), s ^ k • c (m + k)) 0 := by
      fun_prop
    refine (eventually_nhdsWithin_iff.1 hm).mono fun s hs => ?_
    rcases eq_or_ne s 0 with rfl | h0
    · exact tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.mono_left nhdsWithin_le_nhds)
        (h2.tendsto.mono_left nhdsWithin_le_nhds) hm
    · exact hs h0
  induction m with
  | zero => exact key 0 (by simpa [taylorRemainder] using hv)
  | succ m ih =>
    refine key (m + 1) ?_
    have h1 := (continuousAt_fderiv_param (y := y) (contDiffAt_taylorRemainder hf hδ hd m)).1
    filter_upwards [nhdsWithin_le_nhds ih, nhdsWithin_le_nhds h1, self_mem_nhdsWithin]
      with s h2 h3 h0
    have h4 : (fun x => taylorRemainder (f x) (m + 1) s) = fun x =>
        s⁻¹ • (taylorRemainder (f x) m s - taylorRemainder (f x) m 0) := funext fun x => by
      rw [taylorRemainder, Function.iterate_succ_apply', dslope_of_ne _ h0, slope_def_module,
        sub_zero]
      rfl
    have h5 : fderiv ℝ (fun x => s⁻¹ • (taylorRemainder (f x) m s - taylorRemainder (f x) m 0)) x₀
        y = s⁻¹ • (fderiv ℝ (fun x => taylorRemainder (f x) m s) x₀ y -
          fderiv ℝ (fun x => taylorRemainder (f x) m 0) x₀ y) :=
      congrArg (· y) ((h3.hasFDerivAt.sub h1.self_of_nhds.hasFDerivAt).const_smul s⁻¹).fderiv
    rw [h4, h5, h2, ih.self_of_nhds]
    rcases le_or_gt M m with hm | hm
    · simp [Nat.sub_eq_zero_of_le hm, Nat.sub_eq_zero_of_le (hm.trans m.le_succ)]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
      have h7 : ∑ k ∈ Finset.range n, (0 : ℂ) ^ (k + 1) • c (m + (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [zero_pow k.succ_ne_zero, zero_smul]
      rw [show m + n + 1 - m = n + 1 by omega, show m + n + 1 - (m + 1) = n by omega,
        Finset.sum_range_succ', Finset.sum_range_succ', h7, pow_zero, pow_zero, zero_add,
        add_sub_cancel_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', mul_smul, inv_smul_smul₀ h0, add_assoc m 1 k, add_comm 1 k]

variable {T E₂ : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] {t₀ : T} {H : T × E₂ → ℂ → V}

/-- **Parameters for which a family vanishes at zero to a given order.** -/
theorem exists_eq_pow_smul
    (hH : ContDiffAt ℝ ∞ (fun q : (T × E₂) × ℂ => H q.1 q.2) ((t₀, 0), 0)) (hδ : 0 < δ)
    (hd : ∀ᶠ x in 𝓝 (t₀, 0), DifferentiableOn ℂ (H x) (Metric.ball 0 δ))
    (h0 : ∀ᶠ s in 𝓝 0, H (t₀, 0) s = 0) (e : E₂ ≃L[ℝ] (Fin M → V))
    (hv : ∀ v, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      fderiv ℝ (fun x => H x s) (t₀, 0) (0, v) = ∑ k : Fin M, s ^ (k : ℕ) • e v k) :
    ∃ v : T → E₂, v t₀ = 0 ∧ ContDiffAt ℝ ∞ v t₀ ∧ ∀ᶠ t in 𝓝 t₀, ∀ s,
      H (t, v t) s = s ^ M • taylorRemainder (H (t, v t)) M s := by
  let Φ : T × E₂ → Fin M → V := fun p k => taylorRemainder (H p) k 0
  have hΦ : ContDiffAt ℝ ∞ Φ (t₀, 0) := contDiffAt_pi.2 fun k =>
    (contDiffAt_taylorRemainder hH hδ hd k).comp (t₀, 0) (f := fun p => (p, 0)) (by fun_prop)
  have hΦ' : fderiv ℝ Φ (t₀, 0) ∘L .inr ℝ T E₂ = e :=
    ContinuousLinearMap.ext fun v => funext fun k => by
      have h1 : fderiv ℝ Φ (t₀, 0) (0, v) k =
          fderiv ℝ (fun p => taylorRemainder (H p) k 0) (t₀, 0) (0, v) := congrArg (· (0, v))
        (hasFDerivAt_pi'.1 (hΦ.differentiableAt (by simp)).hasFDerivAt k).fderiv.symm
      have h2 := (fderiv_taylorRemainder hH hδ hd (M := M)
        (c := fun k => if h : k < M then e v ⟨k, h⟩ else 0) ((hv v).mono fun s hs => by
          rw [hs, Finset.sum_range]
          exact Finset.sum_congr rfl fun k _ => by simp) k).self_of_nhds
      refine h1.trans ?_
      rw [h2, Finset.sum_eq_single 0 (fun j _ hj => by rw [zero_pow hj, zero_smul])
        fun hn => (hn (Finset.mem_range.2 (Nat.sub_pos_of_lt k.2))).elim]
      simp
  have hi : (fderiv ℝ Φ (t₀, 0) ∘L .inr ℝ T E₂).IsInvertible := ⟨e, hΦ'.symm⟩
  refine ⟨hΦ.implicitFunction (by simp) hi, hΦ.implicitFunction_apply_self (by simp) hi,
    hΦ.contDiffAt_implicitFunction (by simp) hi, ?_⟩
  filter_upwards [hΦ.eventually_apply_implicitFunction (by simp) hi] with t ht s
  refine (eq_sum_taylorRemainder _ M s).trans ?_
  rw [Finset.sum_range, Finset.sum_eq_zero fun k _ => ?_, zero_add]
  exact smul_eq_zero_of_right _
    ((congrFun ht k).trans (taylorRemainder_eventuallyEq_zero h0 k).self_of_nhds)

end LaszloRoute

end
