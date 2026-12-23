/-
Plane wave solutions of the model system.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.HalfSpaceModel
import Canon.Lemmas.FurtherTheorems.NahmPole.ProductCutoff
import Mathlib.Algebra.Order.Chebyshev

/-!
# Plane wave solutions of the model system

An eigenvector `q` of the pole for `1` gives a solution that oscillates along the boundary, decays
exponentially inside and is of the order of `t⁻¹` at the boundary.  With cutoffs it refutes the a
priori inequality for the weights `λ ≤ -1`.

## Main definitions

* `FurtherTheorems.NahmPole.wave t ξ q r`: `t` times the solution.

## Main results

* `FurtherTheorems.NahmPole.lt_of_norm_testJet_le`: the inequality holds for `λ > -1` only.
-/

open MeasureTheory Set Real NahmPole
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace FurtherTheorems.NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The wave `(1 + t) exp (-t) sin ξ • q + t exp (-t) cos ξ • r`. -/
def wave (t ξ : E →L[ℝ] ℝ) (q r : F) (x : E) : F :=
  ((1 + t x) * exp (-t x) * sin (ξ x)) • q + (t x * exp (-t x) * cos (ξ x)) • r

variable (t ξ : E →L[ℝ] ℝ) (q r : F)

theorem contDiff_wave : ContDiff ℝ ∞ (wave t ξ q r) := by
  unfold wave
  fun_prop

/-- The derivative of the wave. -/
theorem fderiv_wave (x w : E) : fderiv ℝ (wave t ξ q r) x w =
    exp (-t x) • ((-(t x * sin (ξ x) * t w) + (1 + t x) * cos (ξ x) * ξ w) • q +
      ((1 - t x) * cos (ξ x) * t w - t x * sin (ξ x) * ξ w) • r) := by
  have ht : HasFDerivAt (fun x => t x) t x := t.hasFDerivAt
  have hξ : HasFDerivAt (fun x => ξ x) ξ x := ξ.hasFDerivAt
  have h := ((((ht.const_add 1).mul ht.neg.exp).mul hξ.sin).smul_const q).add
    (((ht.mul ht.neg.exp).mul hξ.cos).smul_const r)
  rw [show fderiv ℝ (wave t ξ q r) x = _ from h.fderiv]
  simp
  module

variable {t ξ q} {ι : Type*} [Fintype ι] [DecidableEq ι] {e : E} {v : ι → E} {A : F →L[ℝ] F}
  {a : ι → F →L[ℝ] F} {i₀ : ι}

/-- A cutoff of the solution: the system differentiates the cutoff only. -/
theorem poleSystem_wave (ht : t e = 1 ∧ ∀ i, t (v i) = 0)
    (hξ : ξ e = 0 ∧ ∀ i, ξ (v i) = if i = i₀ then 1 else 0) (hq : A q = q)
    (hr : A (a i₀ q) = -a i₀ q) (ha : a i₀ (a i₀ q) = -q) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {x : E}
    (hx : 0 < t x) :
    poleSystem t e v A (fun i _ => a i) (fun y => t y ^ (-1 : ℝ) • θ y • wave t ξ q (a i₀ q) y) x =
      (t x)⁻¹ • (fderiv ℝ θ x e • wave t ξ q (a i₀ q) x +
        ∑ i, fderiv ℝ θ x (v i) • a i (wave t ξ q (a i₀ q) x)) := by
  set w := wave t ξ q (a i₀ q)
  have hw : ContDiff ℝ ∞ w := contDiff_wave t ξ q _
  have hd : ∀ y, fderiv ℝ (fun y => θ y • w y) x y = fderiv ℝ θ x y • w x + θ x • fderiv ℝ w x y :=
    fun y => by
      rw [fderiv_fun_smul (hθ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
      simp [add_comm]
  have h0 : fderiv ℝ w x e + (t x)⁻¹ • (A (w x) - w x) + ∑ i, a i (fderiv ℝ w x (v i)) = 0 := by
    have h1 : ∑ i, a i (fderiv ℝ w x (v i)) = a i₀ (fderiv ℝ w x (v i₀)) :=
      Fintype.sum_eq_single i₀ fun i hi => by simp [w, fderiv_wave, ht, hξ, hi]
    rw [h1, fderiv_wave, fderiv_wave]
    simp only [w, wave, map_add, map_smul, hq, hr, ht, hξ, if_true, ha]
    match_scalars <;> field_simp <;> ring
  have h1 : ∀ y, fderiv ℝ (fun y => t y ^ (-1 : ℝ) • θ y • w y) x y = (t x)⁻¹ •
      (fderiv ℝ θ x y • w x + θ x • (fderiv ℝ w x y - ((t x)⁻¹ * t y) • w x)) := fun y => by
    have h2 := fderiv_weight_smul (u := fun y => θ y • w y) (t := t)
      ((hθ.smul hw).of_le (m := 1) (by simp)) (-1) hx y
    rw [h2, hd, rpow_sub_one hx.ne', rpow_neg_one]
    module
  simp only [poleSystem, h1]
  simp only [ht, rpow_neg_one, mul_zero, zero_smul, sub_zero, map_smul, map_add,
    ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [eq_neg_of_add_eq_zero_right h0]
  module

/-- Bounds for the wave. -/
theorem norm_wave_sq_mem {r : F} (h : ⟪q, r⟫ = 0) (hr : ‖r‖ = ‖q‖) {x : E} (hx : 0 < t x) :
    ‖wave t ξ q r x‖ ^ 2 ∈ Icc (t x ^ 2 * exp (-2 * t x) * ‖q‖ ^ 2)
      ((1 + t x) ^ 2 * exp (-2 * t x) * ‖q‖ ^ 2) := by
  have h1 : ‖wave t ξ q r x‖ ^ 2 =
      ((1 + t x) ^ 2 * sin (ξ x) ^ 2 + t x ^ 2 * cos (ξ x) ^ 2) * exp (-2 * t x) * ‖q‖ ^ 2 := by
    rw [wave, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul,
      norm_smul, hr, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      show -2 * t x = -t x + -t x by ring, exp_add]
    ring
  have h2 := sin_sq_add_cos_sq (ξ x)
  rw [h1]
  constructor <;> gcongr <;> nlinarith [sq_nonneg (sin (ξ x)), sq_nonneg (cos (ξ x))]

variable {bas : Module.Basis (Option (Fin 3)) ℝ (Fin 4 → ℝ)} {S : Fin 3 → F →L[ℝ] F} {m lam C : ℝ}

/-- A bound for the derivatives of a cutoff in the system by its partial derivatives. -/
theorem norm_sq_derivative_le (hS : ∀ i p, ‖S i p‖ = ‖p‖) (L : (Fin 4 → ℝ) →L[ℝ] ℝ) (p : F) :
    ‖L (bas none) • p + ∑ i, L (bas (some i)) • S i p‖ ^ 2 ≤
      (∑ μ, ‖bas μ‖) ^ 2 * 4 * ‖p‖ ^ 2 * ∑ i, L (Pi.single i 1) ^ 2 := by
  have h1 : ∀ y, ‖L y‖ ≤ ‖y‖ * ∑ i, |L (Pi.single i 1)| := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [← mul_one (y i), ← smul_eq_mul, Pi.single_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (norm_nonneg _)
  have h2 : ‖L (bas none) • p + ∑ i, L (bas (some i)) • S i p‖ ≤
      (∑ μ, ‖bas μ‖) * (∑ i, |L (Pi.single i 1)|) * ‖p‖ := by
    rw [Fintype.sum_option, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine norm_add_le_of_le ?_ (norm_sum_le_of_le _ fun i _ => ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)
    · rw [norm_smul, hS]
      exact mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |L (Pi.single i 1)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h3
  calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (∑ μ, ‖bas μ‖) ^ 2 * ‖p‖ ^ 2 * (∑ i, |L (Pi.single i 1)|) ^ 2 := by ring
    _ ≤ (∑ μ, ‖bas μ‖) ^ 2 * ‖p‖ ^ 2 * ((4 : ℕ) * ∑ i, L (Pi.single i 1) ^ 2) := by gcongr
    _ = _ := by push_cast; ring

/-- **The a priori inequality holds for the weights above `-1` only**, where the pole has the
eigenvalue one. -/
theorem lt_of_norm_testJet_le (h : PoleData normalCoord (bas none) (fun i => bas (some i)) A
      (fun i _ => S i) (fun i j _ => (1 : Matrix _ _ ℝ) i j) m) (hq0 : q ≠ 0) (hq : A q = q)
    (hC : ∀ ψ : 𝓓(halfSpace normalCoord, F), ‖testJet volume normalCoord bas lam ψ none‖ ≤
      C * ‖modelMap volume normalCoord A S (testJet volume normalCoord bas lam ψ)‖) :
    -1 < lam := by
  by_contra! hlam
  have hS2 : ∀ i p, S i (S i p) = -p := fun i p => by
    have h1 := h.clifford i i 0 p
    rw [Matrix.one_apply_eq, mul_one, ← two_smul ℝ, neg_smul, ← smul_neg] at h1
    exact smul_right_injective F two_ne_zero h1
  have hSn : ∀ i p, ‖S i p‖ = ‖p‖ := fun i p => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h.skew i 0, hS2, inner_neg_right, neg_neg]
  have horth : ⟪q, S 0 q⟫ = 0 := by
    have h1 := h.skew 0 0 q q
    rw [real_inner_comm] at h1
    linarith
  set ξ : (Fin 4 → ℝ) →L[ℝ] ℝ := (bas.coord (some 0)).toContinuousLinearMap
  have hξ : ξ (bas none) = 0 ∧ ∀ i : Fin 3, ξ (bas (some i)) = if i = 0 then 1 else 0 := by
    simp [ξ, Finsupp.single_apply]
  set t : (Fin 4 → ℝ) →L[ℝ] ℝ := normalCoord
  set w := wave t ξ q (S 0 q)
  have hw : ∀ x, 0 < t x → _ := fun x => norm_wave_sq_mem (t := t) (ξ := ξ) horth (hSn 0 q)
  refine not_forall_integral_halfSpace_le (p := -2 * lam - 2) (by linarith)
    (C ^ 2 * ((∑ μ, ‖bas μ‖) ^ 2 * 4)) fun θ hθ hθs hθS => ?_
  have hwt : ContDiff ℝ ∞ fun x => θ x • w x := hθ.smul (contDiff_wave t ξ q (S 0 q))
  have hwS : ∀ x ∈ tsupport fun x => θ x • w x, 0 < t x := fun x hx =>
    hθS (tsupport_smul_subset_left θ w hx)
  let ψ : 𝓓(halfSpace t, F) := ⟨fun x => t x ^ (-1 : ℝ) • θ x • w x, contDiff_weight_smul hwt hwS _,
    hθs.smul_right.smul_left, fun x hx => hwS x (tsupport_smul_subset_right _ _ hx)⟩
  have hψ0 : ∀ x, ¬0 < t x → x ∉ tsupport ψ := fun x hx hxs => hx (ψ.tsupport_subset hxs)
  have hθ0 : ∀ x, ¬0 < t x → x ∉ tsupport θ := fun x hx hxs => hx (hθS hxs)
  have hm : MeasurableSet {x | 0 < t x} := (isOpen_lt continuous_const t.continuous).measurableSet
  have hn : ∀ (f : HalfLp volume t F) (g : (Fin 4 → ℝ) → F), (∀ x, ¬0 < t x → g x = 0) →
      f =ᵐ[volume.restrict {x | 0 < t x}] g → ‖f‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := fun f g hg hf => by
    simpa using norm_sq_eq_integral (p := 0) hm (by simpa using hf) hg
  have e1 := hn _ _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (hψ0 x hx)])
    (coeFn_weightClass volume t (-lam - 1 / 2) ψ)
  have e2 := hn _ _ (fun x hx => by rw [poleSystem_eq_zero (hψ0 x hx), smul_zero])
    (modelMap_testJet (μ := volume) (t := t) (bas := bas) (lam := lam) (A := A) (a := S) ψ)
  have hp : ∀ x, 0 < t x → t x ^ (-2 * lam - 2 + 1) = (t x ^ (-lam - 1 / 2)) ^ 2 := fun x hx => by
    rw [← rpow_natCast, ← rpow_mul hx.le]
    norm_num
    ring_nf
  have hlow : ‖q‖ ^ 2 * ∫ x, x 3 ^ (-2 * lam - 2 + 1) * exp (-2 * x 3) * θ x ^ 2 ≤
      ∫ x, ‖t x ^ (-lam - 1 / 2) • ψ x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ?_ (ae_of_all _ fun x => ?_)
    · by_cases hx : 0 < t x
      · have : 0 < x 3 := hx
        simp only [Pi.zero_apply]
        positivity
      · simp [image_eq_zero_of_notMem_tsupport (hθ0 x hx)]
    · have hψ := contDiff_weight_smul (n := ⊤) ψ.contDiff (fun _ hx => ψ.tsupport_subset hx)
        (-lam - 1 / 2)
      exact (hψ.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.mono fun x hx h0 => hx (by simp [h0]))
    · by_cases hx : 0 < t x
      · have h1 : ψ x = (t x)⁻¹ • θ x • w x := by rw [← rpow_neg_one]; rfl
        simp only [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hp x hx]
        calc _ = t x ^ (-2 * lam - 2 + 1) * ((t x)⁻¹ ^ 2 *
              (θ x ^ 2 * (t x ^ 2 * exp (-2 * t x) * ‖q‖ ^ 2))) := by
              rw [show x 3 = t x from rfl]
              field_simp
          _ ≤ _ := by
              gcongr
              exact (hw x hx).1
      · simp [image_eq_zero_of_notMem_tsupport (hθ0 x hx)]
  have hup : ∫ x, ‖t x ^ (1 / 2 - lam) • poleSystem t (bas none) (fun i => bas (some i)) A
      (fun i _ => S i) ψ x‖ ^ 2 ≤ (∑ μ, ‖bas μ‖) ^ 2 * 4 * ‖q‖ ^ 2 * ∑ i, ∫ x,
        x 3 ^ (-2 * lam - 2 + 1) * (1 + x 3) ^ 2 * exp (-2 * x 3) *
          fderiv ℝ θ x (Pi.single i 1) ^ 2 := by
    have hi : ∀ i, Integrable fun x : Fin 4 → ℝ => x 3 ^ (-2 * lam - 2 + 1) * (1 + x 3) ^ 2 *
        exp (-2 * x 3) * fderiv ℝ θ x (Pi.single i 1) ^ 2 := fun i => by
      refine Continuous.integrable_of_hasCompactSupport ?_ (hθs.fderiv ℝ |>.mono fun x hx h0 =>
        hx (by simp [h0]))
      have hc : Continuous fun x : Fin 4 → ℝ => x 3 ^ (-2 * lam - 2 + 1) :=
        (continuous_apply 3).rpow_const fun _ => Or.inr (by linarith)
      have hd := hθ.continuous_fderiv (by simp)
      fun_prop
    rw [← integral_finsetSum _ fun i _ => hi i, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      ((integrable_finsetSum _ fun i _ => hi i).const_mul _) (ae_of_all _ fun x => ?_)
    by_cases hx : 0 < t x
    · have h1 : poleSystem t (bas none) (fun i => bas (some i)) A (fun i _ => S i) ψ x = _ :=
        poleSystem_wave ⟨h.normal, h.tangential⟩ hξ hq (by rw [h.anticomm 0 0, hq]) (hS2 0 q) hθ hx
      have h2 : (t x ^ (1 / 2 - lam)) ^ 2 * (t x)⁻¹ ^ 2 = t x ^ (-2 * lam - 2 + 1) := by
        rw [hp x hx, ← mul_pow, ← rpow_neg_one, ← rpow_add hx]
        ring_nf
      simp only [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, h2]
      calc _ ≤ t x ^ (-2 * lam - 2 + 1) * ((∑ μ, ‖bas μ‖) ^ 2 * 4 *
              ((1 + t x) ^ 2 * exp (-2 * t x) * ‖q‖ ^ 2) *
              ∑ i, fderiv ℝ θ x (Pi.single i 1) ^ 2) := by
            gcongr
            refine (norm_sq_derivative_le hSn _ _).trans ?_
            gcongr
            exact (hw x hx).2
        _ = _ := by
            rw [show x 3 = t x from rfl, ← Finset.mul_sum]
            ring
    · simp only [poleSystem_eq_zero (hψ0 x hx), smul_zero, norm_zero,
        fderiv_of_notMem_tsupport ℝ (hθ0 x hx)]
      simp
  refine le_of_mul_le_mul_left (a := ‖q‖ ^ 2) ?_ (by positivity)
  calc _ ≤ _ := hlow
    _ = _ := e1.symm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (hC ψ) 2
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (e2.trans_le hup) (sq_nonneg C)
    _ = _ := by ring

end FurtherTheorems.NahmPole
