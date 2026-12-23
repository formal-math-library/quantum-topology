/-
Bounds on all derivatives from bounds on covariant derivatives, in a radial gauge.
-/
import Canon.Lemmas.Analysis.PrimitiveDerivBound
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Bounds on all derivatives in a radial gauge

Let `T i` be a family of functions, each with a level, whose derivatives along the vectors of a
basis are the members of the next level plus `β (c, T i)`: the iterated covariant derivatives of
the curvature of a connection, with `β` minus the bracket, or a single gauge transformation with
`T = 0` on the higher levels.  Bounds on the values of the `T i`, level by level, and on the
derivatives of `c` bound the derivatives of the `T i`, one order further.  In a radial gauge the
connection form is the integral `∫₀¹ t F (tx) x` of the curvature, so that bounds on the values of
all covariant derivatives of the curvature bound all derivatives of the connection form.

## Main results

* `Gauge.RadialGauge.exists_bound_of_fderiv_eq`: the bootstrap.
* `Gauge.RadialGauge.exists_bound_radialIntegral`: derivatives of the radial integral.
* `Gauge.RadialGauge.exists_bound_of_radial`: all derivatives in a radial gauge.
-/

open Set Metric Filter Topology Module MeasureTheory
open scoped ContDiff

noncomputable section

universe u

namespace Gauge.RadialGauge

variable {E V W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {κ : Type*} [Fintype κ] (b : Basis κ ℝ E)

/-- The coordinate along a basis vector, as a continuous linear form. -/
def coordL (e : κ) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (b.coord e)

/-- The derivatives along the basis vectors bound the derivative of the next order. -/
theorem exists_norm_iteratedFDeriv_succ_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (g : E → V) (G : κ → E → V) (x : E), ContDiff ℝ ∞ g →
      (∀ e, ContDiff ℝ ∞ (G e)) → (∀ e, ∀ᶠ y in 𝓝 x, fderiv ℝ g y (b e) = G e y) →
        ‖iteratedFDeriv ℝ (k + 1) g x‖ ≤ C * ∑ e, ‖iteratedFDeriv ℝ k (G e) x‖ := by
  let L : κ → V →L[ℝ] E →L[ℝ] V := fun e => ContinuousLinearMap.smulRightL ℝ E V (coordL b e)
  refine ⟨∑ e, ‖L e‖, by positivity, fun k g G x hg hG hd => ?_⟩
  have hev : fderiv ℝ g =ᶠ[𝓝 x] fun y => ∑ e, L e (G e y) := by
    filter_upwards [eventually_all.2 hd] with y hy
    ext v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp [L, coordL, ← hy]
  rw [← norm_iteratedFDeriv_fderiv, (hev.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_sum (f := fun e y => L e (G e y))
      fun e _ => ((L e).contDiff.comp (hG e)).of_le (by exact_mod_cast le_top),
    Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine ((L e).norm_iteratedFDeriv_comp_left ((hG e).contDiffAt) (N := ∞)
    (by exact_mod_cast le_top)).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun e => ‖L e‖)
    (fun e _ => (L e).opNorm_nonneg) (Finset.mem_univ e)) (norm_nonneg _)

/-- **The bootstrap.**  Bounds on the values level by level and on the derivatives of order less
than `k` of the coefficient bound the derivatives up to order `k`. -/
theorem exists_bound_of_fderiv_eq (β : W →L[ℝ] V →L[ℝ] V) (M : ℕ → ℝ) (A : ℝ) (ι : Type*)
    (k : ℕ) : ∀ m : ℕ, ∃ C : ℝ, ∀ (U : Set E) (T : ι → E → V) (c : κ → E → W) (lev : ι → ℕ)
      (succ : ι → κ → ι), IsOpen U → (∀ i, ContDiff ℝ ∞ (T i)) → (∀ e, ContDiff ℝ ∞ (c e)) →
      (∀ i e, lev (succ i e) = lev i + 1) →
      (∀ i e, ∀ x ∈ U, fderiv ℝ (T i) x (b e) = T (succ i e) x + β (c e x) (T i x)) →
      (∀ i, ∀ x ∈ U, ‖T i x‖ ≤ M (lev i)) →
      (∀ e, ∀ l < k, ∀ x ∈ U, ‖iteratedFDeriv ℝ l (c e) x‖ ≤ A) →
      ∀ i, lev i = m → ∀ l ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ l (T i) x‖ ≤ C := by
  induction k with
  | zero =>
    refine fun m => ⟨M m, fun U T c lev succ _ _ _ _ _ hM _ i hi l hl x hx => ?_⟩
    rw [Nat.le_zero.1 hl, norm_iteratedFDeriv_zero, ← hi]
    exact hM i x hx
  | succ k ih =>
    obtain ⟨Cb, hCb, hsucc⟩ := exists_norm_iteratedFDeriv_succ_le (V := V) b
    intro m
    obtain ⟨C₀, h₀⟩ := ih m
    obtain ⟨C₁, h₁⟩ := ih (m + 1)
    refine ⟨max C₀ (Cb * ∑ _e : κ, (|C₁| + ‖β‖ * ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (|A| * |C₀|))), fun U T c lev succ hU hT hc hlev heq hM hA i hi l hl x hx => ?_⟩
    have hA' : ∀ e, ∀ l < k, ∀ x ∈ U, ‖iteratedFDeriv ℝ l (c e) x‖ ≤ A :=
      fun e l hl => hA e l (Nat.lt_succ_of_lt hl)
    rcases Nat.lt_or_ge l (k + 1) with h | h
    · exact (h₀ U T c lev succ hU hT hc hlev heq hM hA' i hi l (by omega) x hx).trans
        (le_max_left _ _)
    obtain rfl : l = k + 1 := le_antisymm hl h
    have hG : ∀ e, ContDiff ℝ ∞ fun y => T (succ i e) y + β (c e y) (T i y) := fun e =>
      (hT _).add ((β.contDiff.comp (hc e)).clm_apply (hT i))
    refine ((hsucc k (T i) (fun e y => T (succ i e) y + β (c e y) (T i y)) x (hT i) hG
      fun e => eventually_of_mem (hU.mem_nhds hx) (heq i e)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hCb)).trans (le_max_right _ _)
    have h₂ : ContDiff ℝ k fun y => β (c e y) (T i y) :=
      ((β.contDiff.comp (hc e)).clm_apply (hT i)).of_le (by exact_mod_cast le_top)
    rw [show (fun y => T (succ i e) y + β (c e y) (T i y)) =
      T (succ i e) + fun y => β (c e y) (T i y) from rfl,
      iteratedFDeriv_add_apply ((hT _).of_le (by exact_mod_cast le_top)).contDiffAt h₂.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (h₁ U T c lev succ hU hT hc hlev heq hM hA' _ (by rw [hlev, hi]) k le_rfl x hx).trans
        (le_abs_self _)
    refine (β.norm_iteratedFDeriv_le_of_bilinear (hc e) (hT i) x (N := ∞)
      (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left ?_ β.opNorm_nonneg)
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (abs_nonneg _))
      (Nat.cast_nonneg _)
    · exact (hA e j (Finset.mem_range.1 hj) x hx).trans (le_abs_self _)
    · exact (h₀ U T c lev succ hU hT hc hlev heq hM hA' i hi _ (Nat.sub_le _ _) x hx).trans
        (le_abs_self _)

omit [FiniteDimensional ℝ E] in
/-- The derivatives of the identity. -/
theorem norm_iteratedFDeriv_id_le (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (id : E → E) x‖ ≤ ‖x‖ + 1 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from funext fun y =>
        fderiv_id]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_left (norm_nonneg x))
    | succ i => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity

/-- The integral `∫₀¹ t ∑ p, x_p • F p (tx)`, by which a form in a radial gauge is recovered from
its curvature. -/
def radialIntegral (F : κ → E → V) (x : E) : V :=
  ∫ t in (0 : ℝ)..1, t • ∑ p, coordL b p x • F p (t • x)

/-- The derivatives of the radial integral are bounded by those of the integrand on the segment
to the origin. -/
theorem exists_bound_radialIntegral (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (F : κ → E → V) (B : ℝ) (x : E), (∀ p, ContDiff ℝ ∞ (F p)) → ‖x‖ ≤ R →
      (∀ p, ∀ l ≤ k, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ l (F p) (t • x)‖ ≤ B) →
      ‖iteratedFDeriv ℝ k (radialIntegral b F) x‖ ≤ C * B := by
  refine ⟨∑ p : κ, ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (‖coordL b p‖ * (R + 1)),
    fun F B x hF hx hB => ?_⟩
  have hf : ContDiff ℝ ∞ fun q : E × ℝ => q.2 • ∑ p, coordL b p q.1 • F p (q.2 • q.1) :=
    contDiff_snd.smul (ContDiff.sum fun p _ => ((coordL b p).contDiff.comp contDiff_fst).smul
      ((hF p).comp (contDiff_snd.smul contDiff_fst)))
  refine (PrimitiveDerivBound.norm_iteratedFDeriv_integral_le k hf
    (M := fun _ => (∑ p : κ, ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (‖coordL b p‖ * (R + 1))) * B) continuous_const fun t ht => ?_).trans_eq
        (by simp)
  have hp : ∀ p, ContDiff ℝ ∞ fun y => coordL b p y • F p (t • y) := fun p =>
    (coordL b p).contDiff.smul ((hF p).comp (contDiff_id.const_smul t))
  rw [iteratedFDeriv_const_smul_apply'
    ((ContDiff.sum fun p _ => hp p).of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht.1,
    iteratedFDeriv_sum fun p _ => (hp p).of_le (by exact_mod_cast le_top), Finset.sum_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (norm_iteratedFDeriv_smul_le (coordL b p).contDiff
    ((hF p).comp (contDiff_id.const_smul t)) x (N := ∞) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) ?_) (Nat.cast_nonneg _)
  · exact ((coordL b p).norm_iteratedFDeriv_comp_left (f := (id : E → E)) contDiffAt_id (N := ∞)
      (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left
        ((norm_iteratedFDeriv_id_le i x).trans (by linarith)) (norm_nonneg _))
  · have := congrFun (iteratedFDeriv_comp_const_smul t
      (i := k - i) ((hF p).of_le (WithTop.coe_le_coe.2 le_top))) x
    refine (le_of_eq (congrArg norm this)).trans ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (hB p _ (Nat.sub_le _ _) t ht)
  · have := (norm_nonneg x).trans hx
    positivity

/-- **All derivatives in a radial gauge.**  The components `a e` are the radial integrals of the
members `root p e` of level zero, and the derivatives along the basis of every member are the
next members plus `β (a e, ·)`.  On a ball about the origin, bounds on the values level by level
bound all derivatives. -/
theorem exists_bound_of_radial (β : V →L[ℝ] V →L[ℝ] V) (M : ℕ → ℝ) (R : ℝ) (ι : Type*) (k : ℕ) :
    ∃ C : ℝ, ∀ (r : ℝ) (T : ι → E → V) (a : κ → E → V) (lev : ι → ℕ) (succ : ι → κ → ι)
      (root : κ → κ → ι), r ≤ R → (∀ i, ContDiff ℝ ∞ (T i)) → (∀ e, ContDiff ℝ ∞ (a e)) →
      (∀ i e, lev (succ i e) = lev i + 1) → (∀ p e, lev (root p e) = 0) →
      (∀ i e, ∀ x ∈ ball (0 : E) r, fderiv ℝ (T i) x (b e) = T (succ i e) x + β (a e x) (T i x)) →
      (∀ e, ∀ x ∈ ball (0 : E) r, a e x = radialIntegral b (fun p => T (root p e)) x) →
      (∀ i, ∀ x ∈ ball (0 : E) r, ‖T i x‖ ≤ M (lev i)) →
      ∀ e, ∀ l ≤ k, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ l (a e) x‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := exists_bound_radialIntegral (V := V) b 0 R
    refine ⟨C * M 0, fun r T a lev succ root hr hT ha hlev hroot heq hrad hM e l hl x hx => ?_⟩
    have hev : a e =ᶠ[𝓝 x] radialIntegral b fun p => T (root p e) :=
      eventually_of_mem (isOpen_ball.mem_nhds hx) (hrad e)
    rw [Nat.le_zero.1 hl, (hev.iteratedFDeriv ℝ 0).eq_of_nhds]
    refine hC _ _ x (fun p => hT _) ((mem_ball_zero_iff.1 hx).le.trans hr) fun p l hl t ht => ?_
    rw [Nat.le_zero.1 hl, norm_iteratedFDeriv_zero, ← hroot p e]
    exact hM _ _ (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hx))
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨C, hC⟩ := exists_bound_radialIntegral (V := V) b (k + 1) R
    obtain ⟨D, hD⟩ := exists_bound_of_fderiv_eq b β M A ι (k + 1) 0
    refine ⟨max A (C * D), fun r T a lev succ root hr hT ha hlev hroot heq hrad hM e l hl x hx => ?_⟩
    rcases Nat.lt_or_ge l (k + 1) with h | h
    · exact (hA r T a lev succ root hr hT ha hlev hroot heq hrad hM e l (by omega) x hx).trans
        (le_max_left _ _)
    obtain rfl : l = k + 1 := le_antisymm hl h
    refine le_trans ?_ (le_max_right _ _)
    have hev : a e =ᶠ[𝓝 x] radialIntegral b fun p => T (root p e) :=
      eventually_of_mem (isOpen_ball.mem_nhds hx) (hrad e)
    rw [(hev.iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
    refine hC _ _ x (fun p => hT _) ((mem_ball_zero_iff.1 hx).le.trans hr) fun p l hl t ht => ?_
    exact hD (ball 0 r) T a lev succ isOpen_ball hT ha hlev heq hM
      (fun e l hl => hA r T a lev succ root hr hT ha hlev hroot heq hrad hM e l (by omega))
      _ (hroot p e) l hl _ (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hx))

end Gauge.RadialGauge
