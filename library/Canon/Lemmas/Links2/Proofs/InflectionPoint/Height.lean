/-
The inflections of the height along a set are its inflection points along the curves in the set.
-/
import Canon.Published2.InflectionPoint
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inflections of the height

The proofs about tangles measure the slope of a curve by its rise over the horizontal length, the
tangent of the angle of elevation.  In an official inflection point the rise is taken over the
length of the curve, which gives the sine of this angle.  The derivatives of the two vanish at the
same points, also at those with a vertical tangent.

## Main results

* `Published2.Links.InflectionPoint.deriv_pathSlope_eq_zero_iff`: the two slopes of a curve.
* `Published2.Links.InflectionPoint.isInflectionAt_iff`: the inflections along a set.
-/

open Filter TangleGeneral.Generation
open scoped ContDiff Topology Matrix

namespace Published2.Links.InflectionPoint

/-- The tangent and the sine of the angle of elevation are stationary at the same points. -/
theorem deriv_div_sqrt_eq_zero_iff {v q : ℝ → ℝ} {a : ℝ} (hv : DifferentiableAt ℝ v a)
    (hq : DifferentiableAt ℝ q a) (hq0 : ∀ t, 0 ≤ q t) (hne : q a + v a ^ 2 ≠ 0) :
    deriv (fun t => v t / √(q t)) a = 0 ↔ HasDerivAt (fun t => v t / √(q t + v t ^ 2)) 0 a := by
  rcases (hq0 a).eq_or_lt with h0 | hpos
  · -- a vertical tangent: the sine is extremal and the tangent jumps
    have hva : v a ≠ 0 := fun h => hne (by simp [← h0, h])
    have hS : DifferentiableAt ℝ (fun t => v t / √(q t + v t ^ 2)) a :=
      hv.div ((hq.add (hv.pow 2)).sqrt hne) (Real.sqrt_ne_zero'.2
        (lt_of_le_of_ne (add_nonneg (hq0 a) (sq_nonneg _)) hne.symm))
    have hle : ∀ t, |v t / √(q t + v t ^ 2)| ≤ 1 := fun t => by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_one_of_le₀ (Real.abs_le_sqrt (le_add_of_nonneg_left (hq0 t))) (Real.sqrt_nonneg _)
    have hSa : |v a / √(q a + v a ^ 2)| = 1 := by
      rw [← h0, zero_add, Real.sqrt_sq_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.2 hva)]
    refine iff_of_true ?_ ?_
    · by_contra hd
      have hT := (differentiableAt_of_deriv_ne_zero hd).continuousAt
      refine hd ((EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const a 0))
      have h1 : ∀ᶠ t in 𝓝 a, |v t / √(q t)| < 1 := by
        refine hT.abs.eventually_lt continuousAt_const ?_
        simp [← h0]
      have h2 : ∀ᶠ t in 𝓝 a, √(q t) < |v t| :=
        hq.continuousAt.sqrt.eventually_lt hv.continuousAt.abs (by simpa [← h0])
      filter_upwards [h1, h2] with t ht ht'
      rcases (Real.sqrt_nonneg (q t)).eq_or_lt with hz | hz
      · simp [← hz]
      · rw [abs_div, abs_of_pos hz, div_lt_one hz] at ht
        exact absurd ht ht'.not_gt
    · rcases eq_or_eq_neg_of_abs_eq hSa with h | h
      · have hm : IsLocalMax (fun t => v t / √(q t + v t ^ 2)) a :=
          Eventually.of_forall fun t => (abs_le.1 (hle t)).2.trans h.ge
        exact hm.deriv_eq_zero ▸ hS.hasDerivAt
      · have hm : IsLocalMin (fun t => v t / √(q t + v t ^ 2)) a :=
          Eventually.of_forall fun t => h.le.trans (abs_le.1 (hle t)).1
        exact hm.deriv_eq_zero ▸ hS.hasDerivAt
  · -- elsewhere each of the two is a smooth function of the other
    have hT : DifferentiableAt ℝ (fun t => v t / √(q t)) a :=
      hv.div (hq.sqrt hpos.ne') (Real.sqrt_ne_zero'.2 hpos)
    have hev : ∀ᶠ t in 𝓝 a, 0 < q t := hq.continuousAt.eventually_const_lt hpos
    constructor
    · intro h
      have hφ : DifferentiableAt ℝ (fun x : ℝ => x / √(1 + x ^ 2)) (v a / √(q a)) := by
        have : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
        exact differentiableAt_id.div (((differentiableAt_const 1).add
          (differentiableAt_id.pow 2)).sqrt (this _).ne') (Real.sqrt_ne_zero'.2 (this _))
      have := hφ.hasDerivAt.comp a (h ▸ hT.hasDerivAt)
      rw [mul_zero] at this
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      have e : 1 + (v t / √(q t)) ^ 2 = (q t + v t ^ 2) / q t := by
        rw [div_pow, Real.sq_sqrt ht.le]
        field_simp
      rw [Function.comp_apply, e, Real.sqrt_div' _ ht.le,
        div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.2 ht)]
    · intro h
      have e : ∀ t, 0 < q t → 1 - (v t / √(q t + v t ^ 2)) ^ 2 = q t / (q t + v t ^ 2) :=
        fun t ht => by
          have : 0 < q t + v t ^ 2 := by positivity
          rw [div_pow, Real.sq_sqrt this.le]
          field_simp
          ring
      have hψ : DifferentiableAt ℝ (fun x : ℝ => x / √(1 - x ^ 2)) (v a / √(q a + v a ^ 2)) := by
        have : 0 < 1 - (v a / √(q a + v a ^ 2)) ^ 2 := by
          rw [e a hpos]
          positivity
        exact differentiableAt_id.div (((differentiableAt_const 1).sub
          (differentiableAt_id.pow 2)).sqrt this.ne') (Real.sqrt_ne_zero'.2 this)
      have := hψ.hasDerivAt.comp a h
      rw [mul_zero] at this
      refine (this.congr_of_eventuallyEq ?_).deriv
      filter_upwards [hev] with t ht
      have : 0 < q t + v t ^ 2 := by positivity
      rw [Function.comp_apply, e t ht, Real.sqrt_div' _ this.le,
        div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.2 this)]

variable {k : ℕ}

/-- The velocity of a curve does not depend on the norm. -/
theorem deriv_ofLp {c : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {t : ℝ} (h : DifferentiableAt ℝ c t) :
    deriv (fun t => (c t).ofLp) t = (deriv c t).ofLp :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).hasFDerivAt.comp_hasDerivAt t
    h.hasDerivAt).deriv

/-- **The two slopes of a curve** are stationary at the same points: those where the height has an
inflection point. -/
theorem deriv_pathSlope_eq_zero_iff {c : ℝ → EuclideanSpace ℝ (Fin (k + 1))}
    (hc : ContDiffAt ℝ ∞ c 0) (h0 : deriv c 0 ≠ 0) :
    deriv (pathSlope fun t => (c t).ofLp) 0 = 0 ↔
      IsInflectionPoint (fun x => x (Fin.last k)) c 0 := by
  have hu : DifferentiableAt ℝ (deriv c) 0 :=
    (hc.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)
  have hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ c t :=
    ((hc.of_le (m := 1) (mod_cast le_top)).eventually (by simp)).mono fun t h =>
      h.differentiableAt (by simp)
  have hcoord : ∀ i, DifferentiableAt ℝ (fun t => deriv c t i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp 0 hu
  set v : ℝ → ℝ := fun t => deriv c t (Fin.last k)
  set q : ℝ → ℝ := fun t => ∑ i : Fin k, deriv c t i.castSucc * deriv c t i.castSucc
  have hq : ∀ t, 0 ≤ q t := fun t => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hnorm : ∀ t, ‖deriv c t‖ = √(q t + v t ^ 2) := fun t => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [q, v, sq]
  have hpath : pathSlope (fun t => (c t).ofLp) =ᶠ[𝓝 0] fun t => v t / √(q t) := by
    filter_upwards [hd] with t ht
    rw [pathSlope, deriv_ofLp ht]
    rfl
  have hslope : (fun s => deriv ((fun x : EuclideanSpace ℝ (Fin (k + 1)) => x (Fin.last k)) ∘ c) s /
      ‖deriv c s‖) =ᶠ[𝓝 0] fun t => v t / √(q t + v t ^ 2) := by
    filter_upwards [hd] with t ht
    have e : deriv ((fun x : EuclideanSpace ℝ (Fin (k + 1)) => x (Fin.last k)) ∘ c) t = v t :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).hasFDerivAt.comp_hasDerivAt t
        ht.hasDerivAt).deriv
    rw [hnorm, e]
  have hne : q 0 + v 0 ^ 2 ≠ 0 := fun h => h0 (norm_eq_zero.1 (by rw [hnorm, h, Real.sqrt_zero]))
  have hqd : DifferentiableAt ℝ q 0 :=
    DifferentiableAt.fun_sum fun i _ => (hcoord _).mul (hcoord _)
  rw [hpath.deriv_eq, deriv_div_sqrt_eq_zero_iff (hcoord _) hqd hq hne, IsInflectionPoint,
    hslope.hasDerivAt_iff]
  exact (and_iff_right h0).symm

/-- **The inflections of the height along a set** are the points at which the height has an
inflection point along every smooth regular curve in the set. -/
theorem isInflectionAt_iff {A : Set (Fin (k + 1) → ℝ)} {y : Fin (k + 1) → ℝ} :
    IsInflectionAt A y ↔ ∀ c : ℝ → EuclideanSpace ℝ (Fin (k + 1)), ContDiffAt ℝ ∞ c 0 →
      c 0 = WithLp.toLp 2 y → deriv c 0 ≠ 0 → (∀ᶠ t in 𝓝 0, (c t).ofLp ∈ A) →
        IsInflectionPoint (fun x => x (Fin.last k)) c 0 := by
  constructor
  · intro h c hc hcy h0 hA
    refine (deriv_pathSlope_eq_zero_iff hc h0).1 (h (fun t => (c t).ofLp)
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).contDiff.contDiffAt.comp 0 hc)
      (congrArg WithLp.ofLp hcy) (fun h' => h0 ?_) hA)
    rw [deriv_ofLp (hc.differentiableAt (by simp))] at h'
    exact WithLp.ofLp_injective 2 h'
  · intro h c hc hcy h0 hA
    have hc' : ContDiffAt ℝ ∞ (fun t => WithLp.toLp 2 (c t)) 0 :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).symm.contDiff.contDiffAt.comp 0 hc
    have h0' : deriv (fun t => WithLp.toLp 2 (c t)) 0 ≠ 0 := fun h' => h0 <| by
      have e := deriv_ofLp (hc'.differentiableAt (by simp))
      rw [h'] at e
      exact e
    exact (deriv_pathSlope_eq_zero_iff hc' h0').2
      (h _ hc' (congrArg (WithLp.toLp 2) hcy) h0' hA)

end Published2.Links.InflectionPoint
