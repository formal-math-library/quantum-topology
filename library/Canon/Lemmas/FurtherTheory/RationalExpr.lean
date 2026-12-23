/-
Functions that are rational over `ℚ` almost everywhere, and their normal forms.
-/
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Rational functions in normal form

A function on the plane given by a formula in the field operations agrees with a rational function
at all but finitely many points: the formula has default values where a denominator vanishes, even
if the singularity is removable.  The normal form of the function is the rational function itself.

## Main results

* `FurtherTheory.IsRationalExpr`: functions that agree with a rational function over `ℚ` at all but
  finitely many points; they are closed under the field operations.
* `FurtherTheory.ratFunc_eq_of_eval_eq`: a rational function is determined by its values.
* `FurtherTheory.toMeromorphicNFOn_eq_eval`: the normal form of such a function.
* `FurtherTheory.toMeromorphicNFOn_eq_div`: the normal form of a reduced quotient.
* `FurtherTheory.IsRationalExpr.toMeromorphicNFOn_eq_of_tendsto`: its values are limits.
-/

noncomputable section

open Filter Polynomial Topology

namespace FurtherTheory

/-- A function that agrees at all but finitely many points with a rational function over `ℚ`. -/
def IsRationalExpr (f : ℂ → ℂ) : Prop :=
  ∃ J : RatFunc ℚ, f =ᶠ[cofinite] fun t => J.eval (algebraMap ℚ ℂ) t

/-- A polynomial other than `0` has a value other than `0` at all but finitely many points. -/
theorem eventually_eval₂_ne_zero {Q : ℚ[X]} (hQ : Q ≠ 0) :
    ∀ᶠ t : ℂ in cofinite, Q.eval₂ (algebraMap ℚ ℂ) t ≠ 0 := by
  refine (Polynomial.finite_setOfPred_isRoot (p := Q.map (algebraMap ℚ ℂ))
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hQ)).subset fun t ht => ?_
  simpa [Polynomial.eval_map] using ht

/-- A rational function is determined by its values. -/
theorem ratFunc_eq_of_eval_eq {J K : RatFunc ℚ}
    (h : ∀ t : ℂ, K.eval (algebraMap ℚ ℂ) t = J.eval (algebraMap ℚ ℂ) t) : K = J := by
  by_contra hne
  obtain ⟨t, h1, h2, h3, h4⟩ :=
    ((eventually_eval₂_ne_zero (RatFunc.num_ne_zero (sub_ne_zero.2 hne))).and
      ((eventually_eval₂_ne_zero (K - J).denom_ne_zero).and
        ((eventually_eval₂_ne_zero J.denom_ne_zero).and
          (eventually_eval₂_ne_zero K.denom_ne_zero)))).exists
  have e := RatFunc.eval_add (algebraMap ℚ ℂ) t h2 h3
  rw [sub_add_cancel, h t, right_eq_add, RatFunc.eval] at e
  exact div_ne_zero h1 h2 e

namespace IsRationalExpr

theorem congr {f g : ℂ → ℂ} (h : f =ᶠ[cofinite] g) : IsRationalExpr g → IsRationalExpr f :=
  fun ⟨J, hJ⟩ => ⟨J, h.trans hJ⟩

theorem const (a : ℚ) : IsRationalExpr fun _ => (a : ℂ) :=
  ⟨RatFunc.C a, .of_forall fun t => (RatFunc.eval_C (algebraMap ℚ ℂ) t).symm⟩

theorem id : IsRationalExpr fun t => t := ⟨RatFunc.X, .of_forall fun t => by simp⟩

theorem mul {f g : ℂ → ℂ} :
    IsRationalExpr f → IsRationalExpr g → IsRationalExpr fun t => f t * g t :=
  fun ⟨J, hf⟩ ⟨K, hg⟩ => ⟨J * K, by
    filter_upwards [hf, hg, eventually_eval₂_ne_zero J.denom_ne_zero,
      eventually_eval₂_ne_zero K.denom_ne_zero] with t a b c d
    rw [a, b, RatFunc.eval_mul _ _ c d]⟩

theorem add {f g : ℂ → ℂ} :
    IsRationalExpr f → IsRationalExpr g → IsRationalExpr fun t => f t + g t :=
  fun ⟨J, hf⟩ ⟨K, hg⟩ => ⟨J + K, by
    filter_upwards [hf, hg, eventually_eval₂_ne_zero J.denom_ne_zero,
      eventually_eval₂_ne_zero K.denom_ne_zero] with t a b c d
    rw [a, b, RatFunc.eval_add _ _ c d]⟩

theorem inv {f : ℂ → ℂ} : IsRationalExpr f → IsRationalExpr fun t => (f t)⁻¹ := fun ⟨J, hf⟩ => by
  rcases eq_or_ne J 0 with rfl | hJ
  · exact ⟨0, by filter_upwards [hf] with t a; simp [a]⟩
  refine ⟨J⁻¹, ?_⟩
  filter_upwards [hf, eventually_eval₂_ne_zero J.denom_ne_zero,
    eventually_eval₂_ne_zero (J⁻¹).denom_ne_zero] with t a b c
  have h := RatFunc.eval_mul (algebraMap ℚ ℂ) t b c
  rw [mul_inv_cancel₀ hJ, RatFunc.eval_one] at h
  rw [a]
  exact inv_eq_of_mul_eq_one_right h.symm

theorem div {f g : ℂ → ℂ} (hf : IsRationalExpr f) (hg : IsRationalExpr g) :
    IsRationalExpr fun t => f t / g t := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem sub {f g : ℂ → ℂ} (hf : IsRationalExpr f) (hg : IsRationalExpr g) :
    IsRationalExpr fun t => f t - g t := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsRationalExpr (f i)) :
    IsRationalExpr fun t => ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsRationalExpr (f i)) :
    IsRationalExpr fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow {f : ℂ → ℂ} (hf : IsRationalExpr f) (n : ℕ) : IsRationalExpr fun t => f t ^ n := by
  simpa using prod (Finset.range n) (f := fun _ => f) fun _ _ => hf

theorem zpow {f : ℂ → ℂ} (hf : IsRationalExpr f) : ∀ n : ℤ, IsRationalExpr fun t => f t ^ n
  | .ofNat n => by simpa using hf.pow n
  | .negSucc n => by simpa only [zpow_negSucc] using (hf.pow (n + 1)).inv

end IsRationalExpr

/-- A rational function is in normal form at each point, as its fraction is reduced. -/
theorem meromorphicNFAt_eval (J : RatFunc ℚ) (z : ℂ) :
    MeromorphicNFAt (fun t => J.eval (algebraMap ℚ ℂ) t) z := by
  have han : ∀ P : ℚ[X], AnalyticAt ℂ (fun t : ℂ => P.eval₂ (algebraMap ℚ ℂ) t) z := fun P =>
    (analyticAt_id (z := z)).aeval_polynomial P
  refine MeromorphicNFOn.div (han J.num) (han J.denom).meromorphicNFAt ?_
  obtain ⟨a, b, h⟩ := J.isCoprime_num_denom
  by_contra! h0
  have := congrArg (fun P => P.eval₂ (algebraMap ℚ ℂ) z) h
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, h0.1, h0.2] at this

/-- The normal form of a function that agrees with a rational function almost everywhere. -/
theorem toMeromorphicNFOn_eq_eval {f : ℂ → ℂ} {J : RatFunc ℚ}
    (h : f =ᶠ[cofinite] fun t => J.eval (algebraMap ℚ ℂ) t) :
    toMeromorphicNFOn f Set.univ = fun t => J.eval (algebraMap ℚ ℂ) t := by
  have hz : ∀ z, f =ᶠ[𝓝[≠] z] fun t => J.eval (algebraMap ℚ ℂ) t := fun z =>
    h.filter_mono (nhdsNE_le_cofinite z)
  have hf : MeromorphicOn f Set.univ := fun z _ =>
    (meromorphicNFAt_eval J z).meromorphicAt.congr (hz z).symm
  funext z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ z),
    (toMeromorphicNFAt_eventuallyEq_nhds_congr (hz z)).eq_of_nhds,
    toMeromorphicNFAt_eq_self.2 (meromorphicNFAt_eval J z)]

/-- The normal form of a quotient of entire functions without common zeros, given up to finitely
many points. -/
theorem toMeromorphicNFOn_eq_div {f P Q : ℂ → ℂ} (hP : ∀ z, AnalyticAt ℂ P z)
    (hQ : ∀ z, AnalyticAt ℂ Q z) (h0 : ∀ z, Q z = 0 → P z ≠ 0)
    (h : f =ᶠ[cofinite] fun t => P t / Q t) :
    toMeromorphicNFOn f Set.univ = fun t => P t / Q t := by
  have hnf : ∀ z, MeromorphicNFAt (fun t => P t / Q t) z := fun z =>
    MeromorphicNFOn.div (hP z) (hQ z).meromorphicNFAt
      (or_iff_not_imp_left.2 fun hz => h0 z (not_not.1 hz))
  have hz : ∀ z, f =ᶠ[𝓝[≠] z] fun t => P t / Q t := fun z => h.filter_mono (nhdsNE_le_cofinite z)
  have hf : MeromorphicOn f Set.univ := fun z _ => (hnf z).meromorphicAt.congr (hz z).symm
  funext z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ z),
    (toMeromorphicNFAt_eventuallyEq_nhds_congr (hz z)).eq_of_nhds,
    toMeromorphicNFAt_eq_self.2 (hnf z)]

namespace IsRationalExpr

variable {f : ℂ → ℂ} (hf : IsRationalExpr f)

include hf

/-- Near each point, but for the point itself, the normal form is the function. -/
theorem toMeromorphicNFOn_eventuallyEq (z : ℂ) : toMeromorphicNFOn f Set.univ =ᶠ[𝓝[≠] z] f := by
  obtain ⟨J, hJ⟩ := hf
  rw [toMeromorphicNFOn_eq_eval hJ]
  exact (hJ.filter_mono (nhdsNE_le_cofinite z)).symm

/-- The value of the normal form at a point is the limit of the function, if there is one. -/
theorem toMeromorphicNFOn_eq_of_tendsto {z w : ℂ} (h : Tendsto f (𝓝[≠] z) (𝓝 w)) :
    toMeromorphicNFOn f Set.univ z = w := by
  have hnf : MeromorphicNFAt (toMeromorphicNFOn f Set.univ) z :=
    meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
  have h' : Tendsto (toMeromorphicNFOn f Set.univ) (𝓝[≠] z) (𝓝 w) :=
    h.congr' (hf.toMeromorphicNFOn_eventuallyEq z).symm
  have hord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hnf.meromorphicAt).1 ⟨w, h'⟩
  have hcont := (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hord).continuousAt
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) h'

end IsRationalExpr

end FurtherTheory
